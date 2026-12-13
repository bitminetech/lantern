import LanternProofs.ARM64.lantern_is_merge_transition_complete.Save

/-! Snapshot the independent output pointer and decode the state-header PartRef. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def spillTrace (e : Env) : List Event :=
  saveTrace e 5 ++ [row e 0x1c [⟨true, addr (outSlot e), 8⟩]]

def offsetTrace (e : Env) (p : Preset) : List Event :=
  match p with
  | .mainnet => [row e 0x20, row e 0x24]
  | .minimal => []

def headerTrace (e : Env) (a : Args) : List Event :=
  [row e (atMain a.preset 0x28) [⟨false, addr (a.state + headerPart a.preset), 8⟩],
   row e (atMain a.preset 0x2c), row e (atMain a.preset 0x30)]

def spillOutput : Instr := .str .X64 (.gpr 1#5) (.Offset .sp 96#64)

structure Snapshot (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) : Prop where
  sp : s.sp = addr (frameBase e)
  running : s.status = .Running
  mem : FrameMemory e m s.mem
  saved : SavedWords e s 12
  out : s.mem.read64 (addr (outSlot e)) = addr a.out
  arg : s.readReg64 (.gpr 0#5) = addr a.state
  reserved : s.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
  floating : lantern_all_zero.floatingState s = lantern_all_zero.floatingState e.state

theorem spill {e m a} (ha : Admit e m a) :
    ∃ f ev, Prefix e e.state f ev ∧ ev.length = 8 ∧ f.pc = wrapperPC e 0x20 ∧ Snapshot e m a f ∧ ev = spillTrace e := by
  obtain ⟨s, ts, ht, hn, hp, hsp, hr, hm, hs, hg, hfp, htr⟩ := saveRegisters ha 5 (by decide)
  have h₁ : e.state.readReg64 (.gpr 1#5) = addr a.out := ha.entry.argRegs 1 (by change 1 < 2; decide)
  have h₀ : e.state.readReg64 (.gpr 0#5) = addr a.state := ha.entry.argRegs 0 (by change 0 < 2; decide)
  let f := ({ s with mem := s.mem.write64 (addr (outSlot e)) (addr a.out) }).advancePC
  have haddr : s.sp + 96#64 = addr (outSlot e) := by rw [hsp]; exact frameAddress e 96
  have hw : s.mem.canWrite (addr (outSlot e)) 8 = true := slotCanWrite ha hm (k := 96) (by decide)
  have hstep : e.prog.evalInst spillOutput s = f := by
    rw [spillOutput, evalStoreSp _ _ _ _ (frameSpAligned ha hsp) (haddr ▸ hw), haddr, hg _ (by decide), h₁]
  have hx : Prefix e s f [e.mkEvent spillOutput s] :=
    flatOne ha.matching hm.loaded hr (off := 0x1c) hp (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl hstep
  refine ⟨f, ts ++ _, ht.append hx, by simp [hn], ?_,
    ⟨hsp, hr, hm.store ha (k := 96) (by decide) _, ?_, ?_, (hg _ (by decide)).trans h₀, hg _ (by decide), hfp⟩, ?_⟩
  · change s.pc + 4#64 = _
    rw [hp, advancePc]
  · intro k hk
    change (s.mem.write64 (addr (frameBase e + 96)) (addr a.out)).read64 (addr (frameBase e + 8*k)) = _
    rw [readBeforeWrite _ _ (slotFits ha (k := 96) (by decide)) (slotFits ha (k := 8*k) (by omega))
      (.inl (by omega)), hs _ hk]
  · exact readStored _ _ _ (slotFits ha (k := 96) (by decide))
  · rw [htr, ha.matching.mkEvent, spillTrace]
    change saveTrace e 5 ++ [⟨s.pc, s.sp, [⟨true, s.sp + 96#64, 8⟩], none⟩] = _
    rw [haddr, hsp, hp]
    rfl

def lowHeader : Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc258#16 0
def highHeader : Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x29#16 16

def headerMode : Preset → AddrMode
  | .mainnet => .RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0
  | .minimal => .Offset (.gpr 0#5) 0x2858#64

def headerLoad (p : Preset) : Instr := .ldr .W64 .X64 false (.gpr 9#5) (headerMode p)
def addHeader : Instr := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 9#5) .LSL 0
def saveHeader : Instr := .logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0

theorem mainOffset {e m a} {s : State} (ha : Admit e m a) (hs : Snapshot e m a s)
    (hp : s.pc = wrapperPC e 0x20) (hm : a.preset = .mainnet) :
    ∃ f ev, Prefix e s f ev ∧ ev.length = 2 ∧ f.pc = wrapperPC e 0x28 ∧ Snapshot e m a f ∧
      f.mem = s.mem ∧ f.readReg64 (.gpr 16#5) = addr (headerPart a.preset) ∧ ev = offsetTrace e a.preset := by
  let s₁ := (s.writeReg64 (.gpr 16#5) 0xc258#64).advancePC
  let f := (s₁.writeReg64 (.gpr 16#5) 0x29c258#64).advancePC
  have h₁ : e.prog.evalInst lowHeader s = s₁ := by
    rw [lowHeader, evalMovez]
    rfl
  have hr₁ : s₁.readReg64 (.gpr 16#5) = 0xc258#64 :=
    writeReg64_readReg64_same _ _ (by decide) _
  have h₂ : e.prog.evalInst highHeader s₁ = f := by
    change (s₁.writeReg64 (.gpr 16#5)
      ((s₁.readReg64 (.gpr 16#5) &&& ~~~(0xffff#64 <<< 16)) ||| (0x29#64 <<< 16))).advancePC = f
    rw [hr₁]
    rfl
  have p₁ : s₁.pc = wrapperPC e 0x24 := by change s.pc + 4#64 = _; rw [hp, advancePc]
  have r₁ := flatOne ha.matching hs.mem.loaded hs.running hp (by decide)
    (by rw [hm]; decide) (by rw [hm]; decide) rfl rfl h₁
  have r₂ := flatOne ha.matching (show e.prog.CodeLoaded s₁.mem from hs.mem.loaded)
    (show s₁.status = .Running from hs.running) p₁ (by decide)
    (by rw [hm]; decide) (by rw [hm]; decide) rfl rfl h₂
  have hreg (k : BitVec 5) (hv : k ≠ 16#5) : f.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
    change ((s.writeReg64 (.gpr 16#5) _).writeReg64 (.gpr 16#5) _).readReg64 (.gpr k) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hv, writeReg64_readReg64_diff _ _ _ _ hv]
  refine ⟨f, _, r₁.append r₂, rfl, ?_, ⟨hs.sp, hs.running, hs.mem, hs.saved, hs.out,
    (hreg _ (by decide)).trans hs.arg, (hreg _ (by decide)).trans hs.reserved, hs.floating⟩, rfl, ?_, ?_⟩
  · change s₁.pc + 4#64 = _
    rw [p₁, advancePc]
  · rw [hm]
    exact writeReg64_readReg64_same _ _ (by decide) _
  · rw [ha.matching.mkEvent, hm]
    change ([⟨s.pc, s.sp, [], none⟩, ⟨s₁.pc, s₁.sp, [], none⟩] : List Event) = _
    rw [hp, p₁, hs.sp, show s₁.sp = addr (frameBase e) from hs.sp]
    rfl

theorem evalHeaderLoad (prog : Program) (p : Preset) (s : State) (b : Lantern.Reference.Address)
    (haddr : (evalAddrMode s (headerMode p)).1 = b)
    (hread : s.mem.canRead b 8 = true) :
    prog.evalInst (headerLoad p) s = (s.writeReg64 (.gpr 9#5) (s.mem.read64 b)).advancePC := by
  dsimp only [headerLoad, Arm64.Program.evalInst, execInstWithSvc, execLdr]
  have hsp : checkAddrSPAligned s (headerMode p) = true := by cases p <;> rfl
  rw [hsp, haddr]
  have hb : (evalAddrMode s (headerMode p)).2 = none := by cases p <;> rfl
  rw [hb]
  change (if !s.mem.canRead b 8 then s.setStatus (.Exception "permission fault") else
    (s.writeReg64 (.gpr 9#5) (s.mem.read64 b)).advancePC) = _
  rw [hread]
  rfl

theorem headerRun {e m a} {s : State} (he : Entry m a) (ha : Admit e m a) (hs : Snapshot e m a s)
    (hp : s.pc = wrapperPC e (atMain a.preset 0x28))
    (ho : a.preset = .mainnet → s.readReg64 (.gpr 16#5) = addr (headerPart a.preset)) :
    ∃ f ev, Prefix e s f ev ∧ ev.length = 3 ∧ f.pc = wrapperPC e (scanOffset a.preset .packed) ∧
      InFrame e m a f ∧ f.mem = s.mem ∧ ev = headerTrace e a := by
  let b := a.state + headerPart a.preset
  let u := addr (headerOffset m a)
  let t := (s.writeReg64 (.gpr 9#5) u).advancePC
  let v := (t.writeReg64 (.gpr 0#5) (addr (headerBase m a))).advancePC
  let f := (v.writeReg64 (.gpr 19#5) (addr (headerBase m a))).advancePC
  have hx : (evalAddrMode s (headerMode a.preset)).1 = addr b := by
    cases h : a.preset
    · simp only [headerMode, evalAddrMode, extendVal, BitVec.shiftLeft_zero]
      rw [hs.arg, ho h]
      exact (BitVec.ofNat_add _ _).symm
    · change s.readReg64 (.gpr 0#5) + 0x2858#64 = addr b
      rw [hs.arg]
      have hp : headerPart a.preset = 0x2858 := by rw [h]; rfl
      change addr a.state + 0x2858#64 = addr (a.state + headerPart a.preset)
      rw [hp]
      exact (BitVec.ofNat_add _ _).symm
  have hread : s.mem.canRead (addr b) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    have haddr : addr b + addr j = addr (b + j) := (BitVec.ofNat_add _ _).symm
    rw [haddr]
    exact hs.mem.readPerm _ (ha.entry.readPerm _ (he.offsetReadable _ (within_addr he.offsetFits hj)))
  have hu : s.mem.read64 (addr b) = u := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl), BitVec.toNat_ofNat]
    have h : headerOffset m a < 2 ^ 64 := by
      have hf := he.stateFits
      have hh := he.headerFits
      unfold Fits at hf
      unfold headerFixed at hh
      omega
    rw [Nat.mod_eq_of_lt h]
    apply AllZero.readLE_agree
    intro j hj
    have hr := he.offsetReadable _ (within_addr he.offsetFits hj)
    exact hs.mem.preserved _ (fun h => (ha.entry.stackApart _ h).2.1 hr)
  have h₁ : e.prog.evalInst (headerLoad a.preset) s = t := by rw [evalHeaderLoad _ _ _ _ hx hread, hu]
  have h₂ : e.prog.evalInst addHeader t = v := by
    simp only [addHeader, Arm64.Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64,
      evalAddSub, Bool.false_eq_true, ite_false, addWithCarry64_false_res,
      State.readReg, State.writeReg]
    have harg : t.readReg64 (.gpr 0#5) = addr a.state :=
      (writeReg64_readReg64_diff s 9#5 0#5 u (by decide)).trans hs.arg
    have hoff : t.readReg64 (.gpr 9#5) = u := writeReg64_readReg64_same _ _ (by decide) _
    rw [harg, hoff, show 0 % 64 = 0 by decide, BitVec.shiftLeft_zero]
    have hb : addr a.state + u = addr (headerBase m a) :=
      (BitVec.ofNat_add a.state (headerOffset m a)).symm
    rw [hb]
  have h₃ : e.prog.evalInst saveHeader v = f := by
    simp only [saveHeader, Arm64.Program.evalInst, execInstWithSvc, execLogicalShift, shiftVal, shift64,
      evalLogical, State.readReg, State.writeReg, show v.readReg64 .xzr = 0#64 from rfl,
      Bool.false_eq_true, ite_false, BitVec.zero_or]
    have hv : v.readReg64 (.gpr 0#5) = addr (headerBase m a) := writeReg64_readReg64_same t 0#5 (by decide) _
    rw [hv, show 0 % 64 = 0 by decide, BitVec.shiftLeft_zero]
  have p₁ : t.pc = wrapperPC e (atMain a.preset 0x2c) := by
    change s.pc + 4#64 = _; rw [hp, advancePc]; cases a.preset <;> rfl
  have p₂ : v.pc = wrapperPC e (atMain a.preset 0x30) := by
    change t.pc + 4#64 = _; rw [p₁, advancePc]; cases a.preset <;> rfl
  have r₁ := flatOne ha.matching hs.mem.loaded hs.running hp (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl h₁
  have r₂ := flatOne ha.matching (show e.prog.CodeLoaded t.mem from hs.mem.loaded)
    (show t.status = .Running from hs.running) p₁ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl h₂
  have r₃ := flatOne ha.matching (show e.prog.CodeLoaded v.mem from hs.mem.loaded)
    (show v.status = .Running from hs.running) p₂ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl h₃
  refine ⟨f, _, r₁.append (r₂.append r₃), rfl, ?_, ⟨hs.sp, ?_, hs.running, hs.mem.preserved,
    hs.mem.readPerm, hs.mem.writePerm, hs.mem.loaded, ?_, hs.floating⟩, rfl, ?_⟩
  · change v.pc + 4#64 = _
    rw [p₂, advancePc]
    cases a.preset <;> rfl
  · exact writeReg64_readReg64_same _ _ (by decide) _
  · change (((s.writeReg64 (.gpr 9#5) _).writeReg64 (.gpr 0#5) _).writeReg64 (.gpr 19#5) _).readReg64
      (.gpr 18#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      writeReg64_readReg64_diff _ _ _ _ (by decide), hs.reserved]
  · rw [ha.matching.mkEvent]
    change ([⟨s.pc, s.sp, [⟨false, (evalAddrMode s (headerMode a.preset)).1, 8⟩], none⟩,
      ⟨t.pc, t.sp, [], none⟩, ⟨v.pc, v.sp, [], none⟩] : List Event) = _
    rw [hx, hp, p₁, p₂, hs.sp, show t.sp = addr (frameBase e) from hs.sp,
      show v.sp = addr (frameBase e) from hs.sp]
    rfl

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
