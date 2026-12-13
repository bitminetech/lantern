import LanternProofs.ARM64.lantern_is_merge_transition_complete.Restore

/-! Invert the empty-header flag, write eight bytes, and set the zero status. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def finishTrace (e : Env) (a : Args) : List Event :=
  [row e (atMain a.preset 0xbc), row e (atMain a.preset 0xc0) [⟨false, addr (outSlot e), 8⟩],
   row e (atMain a.preset 0xc4) [⟨true, addr a.out, 8⟩], row e (atMain a.preset 0xc8)]

def invertFlag : Instr := .logicalImm .W64 .EOR (.gpr 0#5) (.gpr 0#5) 1#64
def loadOutput : Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 96#64)
def storeOutput : Instr := .str .X64 (.gpr 0#5) (.Offset (.gpr 1#5) 0)
def statusZero : Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0 0

theorem evalInvert (prog : Program) (s : State) :
    prog.evalInst invertFlag s =
      (s.writeReg64 (.gpr 0#5) (s.readReg64 (.gpr 0#5) ^^^ 1#64)).advancePC := rfl

theorem evalStoreOutput (prog : Program) (s : State) (h : s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true) :
    prog.evalInst storeOutput s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 0#5)))).advancePC := by
  simp [storeOutput, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, h]

theorem outputFrame {e m a} {s : State} (ha : Admit e m a) (hf : InFrame e m a s)
    (he : Entry m a) (value : Lantern.Reference.Address) :
    let mem := s.mem.write64 (addr a.out) value
    FrameMemory e mem.read8 mem := by
  let mem := s.mem.write64 (addr a.out) value
  refine ⟨fun _ _ => rfl, fun q h => readPerm64 _ _ _ _ (hf.readPerm q h), ?_, ?_⟩
  · intro q h
    rw [writePerm64]
    exact hf.writePerm q h
  · have hc := hf.loaded
    rw [Arm64.Program.CodeLoaded] at hc ⊢
    refine ⟨hc.1, hc.2.1, fun i hi => ?_⟩
    let q := e.prog.base + addr i
    have hq : image e q := by
      have hb : e.prog.base = e.base := by obtain ⟨_, hg⟩ := ha.matching.words; rw [hg]; rfl
      have hsz : e.base.toNat + e.prog.code.length ≤ 2^64 := by rw [← ha.codeSize]; exact ha.entry.placed
      have hn : q.toNat = e.base.toNat + i := by
        dsimp only [q]
        rw [hb, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
          Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2^64)]
      unfold image Within
      rw [hn, ha.codeSize]
      omega
    have ho : ¬Within a.out 8 q := fun hw => ha.entry.dataApart _ hw hq
    have h := hc.2.2 i hi
    exact ⟨(read8_write64_outside _ _ he.outFits _ _ ho).trans h.1,
      (perm_write64 ..).trans h.2.1, isLazyFree_write64_false _ _ _ _ h.2.2⟩

open Classical in
theorem writeResult {e m a} {s : State} (he : Entry m a) (ha : Admit e m a)
    (hf : InFrame e m a s) (hs : SavedWords e s 12)
    (hp : s.pc = finishAt e a.preset)
    (hout : s.mem.read64 (addr (outSlot e)) = addr a.out)
    (hv : s.readReg64 (.gpr 0#5) = (if headerZero m a then 1#64 else 0#64)) :
    ∃ f ev, Prefix e s f ev ∧ ev.length = 4 ∧ f.pc = wrapperPC e (atMain a.preset 0xcc) ∧
      f.mem = s.mem.write64 (addr a.out) (addr (flag m a)) ∧ FrameMemory e f.mem.read8 f.mem ∧
      f.sp = addr (frameBase e) ∧ SavedWords e f 12 ∧ f.status = .Running ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧ f.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5) ∧
      lantern_all_zero.floatingState f = lantern_all_zero.floatingState e.state ∧ ev = finishTrace e a := by
  let value := addr (flag m a)
  let u := (s.writeReg64 (.gpr 0#5) value).advancePC
  let v := (u.writeReg64 (.gpr 1#5) (addr a.out)).advancePC
  let t := (v.setMem (s.mem.write64 (addr a.out) value)).advancePC
  let f := (t.writeReg64 (.gpr 0#5) 0).advancePC
  have he₁ : e.prog.evalInst invertFlag s = u := by
    rw [evalInvert, hv]
    have hx : (if headerZero m a then 1#64 else 0#64) ^^^ 1#64 = value := by
      unfold value
      rw [flag_eq he]
      by_cases h : headerZero m a
      · rw [ite_eq_left h, ite_eq_left h]; decide
      · rw [ite_eq_right h, ite_eq_right h]; decide
    rw [hx]
  have ha₁ : u.sp + 96#64 = addr (outSlot e) := by
    change s.sp + 96#64 = _
    rw [hf.sp]
    exact frameAddress e 96
  have hperm₁ : u.mem.canRead (u.sp + 96#64) 8 = true := by
    rw [ha₁]
    exact slotCanRead ha ⟨hf.preserved, hf.readPerm, hf.writePerm, hf.loaded⟩ (k := 96) (by decide)
  have he₂ : e.prog.evalInst loadOutput u = v := by
    rw [loadOutput, evalLoadSp _ _ _ _ (frameSpAligned ha (show u.sp = _ from hf.sp)) hperm₁, ha₁]
    change (u.writeReg64 (.gpr 1#5) (s.mem.read64 (addr (outSlot e)))).advancePC = _
    rw [hout]
  have hregOut : v.readReg64 (.gpr 1#5) = addr a.out := writeReg64_readReg64_same u _ (by decide) _
  have hregFlag : v.readReg64 (.gpr 0#5) = value := by
    change (u.writeReg64 (.gpr 1#5) _).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
    exact writeReg64_readReg64_same s _ (by decide) _
  have hperm₂ : v.mem.canWrite (v.readReg64 (.gpr 1#5)) 8 = true := by
    rw [hregOut]
    apply canWrite8_of_canWrite1
    intro j hj
    rw [show addr a.out + addr j = addr (a.out+j) from (BitVec.ofNat_add _ _).symm]
    exact hf.writePerm _ (ha.entry.writePerm _ (within_addr he.outFits hj)).2
  have he₃ : e.prog.evalInst storeOutput v = t := by
    rw [evalStoreOutput _ _ hperm₂, hregOut, hregFlag]
    rfl
  have he₄ : e.prog.evalInst statusZero t = f := by rw [statusZero, evalMovez]; rfl
  have hpc₁ : u.pc = wrapperPC e (atMain a.preset 0xc0) := by
    change s.pc + 4#64 = _
    rw [hp, finishAt, advancePc]
    cases a.preset <;> rfl
  have hpc₂ : v.pc = wrapperPC e (atMain a.preset 0xc4) := by
    change u.pc + 4#64 = _
    rw [hpc₁, advancePc]
    cases a.preset <;> rfl
  have hpc₃ : t.pc = wrapperPC e (atMain a.preset 0xc8) := by
    change v.pc + 4#64 = _
    rw [hpc₂, advancePc]
    cases a.preset <;> rfl
  have post := outputFrame ha hf he value
  have h₁ := flatOne ha.matching hf.loaded hf.running hp (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl he₁
  have h₂ := flatOne ha.matching (show e.prog.CodeLoaded u.mem from hf.loaded)
    (show u.status = .Running from hf.running) hpc₁ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl he₂
  have h₃ := flatOne ha.matching (show e.prog.CodeLoaded v.mem from hf.loaded)
    (show v.status = .Running from hf.running) hpc₂ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl he₃
  have h₄ := flatOne ha.matching (show e.prog.CodeLoaded t.mem from post.loaded)
    (show t.status = .Running from hf.running) hpc₃ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl he₄
  refine ⟨f, _, (h₁.append h₂).append (h₃.append h₄), rfl, ?_, rfl, post, hf.sp, ?_, hf.running,
    writeReg64_readReg64_same t _ (by decide) _, ?_, hf.floating, ?_⟩
  · change t.pc + 4#64 = _
    rw [hpc₃, advancePc]
    cases a.preset <;> rfl
  · intro k hk
    change (s.mem.write64 (addr a.out) value).read64 (addr (frameBase e + 8*k)) = _
    rw [← hs k hk]
    apply readWordAgree
    intro j hj
    apply read8_write64_outside _ _ he.outFits
    intro h
    have hf' : 8*k+8 ≤ 128 := by omega
    have hst := slotInside ha hf' _ (within_addr (slotFits ha hf') hj)
    have haddr : addr (frameBase e + (8*k) + j) = addr (frameBase e + 8*k + j) := rfl
    exact (ha.entry.stackApart _ (haddr ▸ hst)).2.2 h
  · change (t.writeReg64 (.gpr 0#5) _).readReg64 (.gpr 18#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
    change ((s.writeReg64 (.gpr 0#5) _).writeReg64 (.gpr 1#5) _).readReg64 (.gpr 18#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide), hf.reserved]
  · rw [ha.matching.mkEvent]
    change ([⟨s.pc, s.sp, [], none⟩, ⟨u.pc, u.sp, [⟨false, u.sp+96#64, 8⟩], none⟩,
      ⟨v.pc, v.sp, [⟨true, v.readReg64 (.gpr 1#5) + 0#64, 8⟩], none⟩,
      ⟨t.pc, t.sp, [], none⟩] : List Event) = _
    rw [ha₁, hp, hpc₁, hpc₂, hpc₃, hf.sp, hregOut, BitVec.add_zero,
      show u.sp = addr (frameBase e) from hf.sp, show v.sp = addr (frameBase e) from hf.sp,
      show t.sp = addr (frameBase e) from hf.sp]
    rfl

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
