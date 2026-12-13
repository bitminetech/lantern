import LanternProofs.RISCV64.lantern_committee_cache_size.Machine
import LanternReference.SaturatingSub

namespace Lantern.RISCV64.lantern_committee_cache_size

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

def ok (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  u64At m a.validators ≤ maxValidators a.preset

instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (ok m a) :=
  inferInstanceAs (Decidable (_ ≤ _))

def frameSP (e : Env) : Addr := e.cpu.reg 2#5 - 32#64
def frameSlot (e : Env) : Addr := frameSP e + 16#64
def frameMem (e : Env) : Lantern.Reference.Memory :=
  store64Mem e.cpu.mem (frameSlot e) (e.cpu.reg 1#5)

def resultMem (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Lantern.Reference.Memory :=
  if ok m a then store64Mem (frameMem e) (addr a.size) (addr (byteSize a.preset (u64At m a.validators)))
  else frameMem e

def frameEvents (e : Env) (a : Args) : List Event :=
  [⟨e.base + addr 0, e.cpu.reg 2#5, [], none⟩,
   ⟨e.base + addr 2, frameSP e, [⟨true, frameSlot e, 8⟩], none⟩,
   ⟨e.base + addr 4, frameSP e, [⟨false, addr a.validators, 8⟩], none⟩]

def guardEvents (e : Env) (a : Args) : List Event :=
  let b := branchOffset a.preset
  let sp := frameSP e
  [⟨e.base + addr 8, sp, [], none⟩,
   ⟨e.base + addr (b - 14), sp, [], none⟩,
   ⟨e.base + addr (b - 10), sp, [], none⟩,
   ⟨e.base + addr (b - 6), sp, [], none⟩,
   ⟨e.base + addr (b - 2), sp, [], none⟩,
   ⟨e.base + addr b, sp, [], none⟩]

def prefixEvents (e : Env) (a : Args) : List Event := frameEvents e a ++ guardEvents e a

def successEvents (e : Env) (a : Args) : List Event :=
  let b := branchOffset a.preset
  let sp := frameSP e
  [⟨e.base + addr (b + 4), sp, [], none⟩,
   ⟨e.base + addr (b + 6), sp, [], none⟩,
   ⟨e.base + addr (b + 8), sp, [⟨true, addr a.size, 8⟩], none⟩,
   ⟨e.base + addr (b + 12), sp, [], none⟩]

def suffixEvents (e : Env) (a : Args) : List Event :=
  let b := branchOffset a.preset
  let sp := frameSP e
  [⟨e.base + addr (b + 14), sp, [⟨false, frameSlot e, 8⟩], none⟩,
   ⟨e.base + addr (b + 16), sp, [], none⟩,
   ⟨e.base + addr (b + 18), e.cpu.reg 2#5, [], none⟩]

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  prefixEvents e a ++ (if ok m a then successEvents e a else []) ++ suffixEvents e a

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.sail e.cpu final.sail final.cpu (events e m a)
  returned : Returned e final
  raPreserved : final.cpu.reg 1#5 = e.cpu.reg 1#5
  systemPreserved : SystemRegistersAgree e.sail final.sail
  after : final.cpu.mem = resultMem e m a
  status : final.cpu.reg 10#5 = if ok m a then 0 else 4

theorem frameArithmetic (e : Env) (hb : 32 ≤ (e.cpu.reg 2#5).toNat) :
    (frameSP e).toNat = (e.cpu.reg 2#5).toNat - 32 ∧
    (frameSlot e).toNat = (e.cpu.reg 2#5).toNat - 16 := by
  have ht := (e.cpu.reg 2#5).isLt
  have he : (frameSP e).toNat = (e.cpu.reg 2#5).toNat - 32 := by
    rw [frameSP, BitVec.toNat_sub]
    change (2^64 - 32 + (e.cpu.reg 2#5).toNat) % 2^64 = _
    have hx : 2^64 - 32 + (e.cpu.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 32 + 2^64 := by omega
    rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨he, ?_⟩
  rw [frameSlot, BitVec.toNat_add, he]
  change ((e.cpu.reg 2#5).toNat - 32 + 16) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem fitsWord {b : Nat} {j : Nat} (h : Fits b 8) (hj : j < 8) :
    Within b 8 (addr b + addr j) := by
  unfold Fits at h
  rw [← BitVec.ofNat_add]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem frameProps {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (h : Admissible (argsList a) 32 (readable m a) (writable m a) e m) :
    RAMWindow (frameSlot e) 8 ∧ (frameSlot e).toNat % 8 = 0 ∧
    (∀ q, Within (frameSlot e).toNat 8 q → stack e q) := by
  have hs : 0x80000000 + 32 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := h.stackRAM
  have hal := h.spAligned
  change (e.cpu.reg 2#5).toNat % 16 = 0 at hal
  have ha := (frameArithmetic e (by rcases hs with ⟨h0, _⟩; omega)).2
  refine ⟨?_, ?_, ?_⟩
  · unfold RAMWindow; rw [ha]; omega
  · rw [ha]; omega
  · intro q hq
    unfold Within at hq
    change (e.cpu.reg 2#5).toNat - e.bound ≤ q.toNat ∧ q.toNat < (e.cpu.reg 2#5).toNat
    rw [h.stackBound]
    rw [ha] at hq
    omega

theorem frameOutside {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (h : Admissible (argsList a) 32 (readable m a) (writable m a) e m)
    (q : Lantern.Reference.Address) (hq : ¬stack e q) :
    frameMem e q = e.cpu.mem q := by
  obtain ⟨hw, _, hs⟩ := frameProps h
  unfold frameMem
  rw [← show addr (frameSlot e).toNat = frameSlot e by change BitVec.ofNat 64 _ = _; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  exact store64Mem_outside _ _ _ hw.noWrap _ (fun hi => hq (hs _ hi))

theorem frameValue {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (h : Admissible (argsList a) 32 (readable m a) (writable m a) e m) :
    read64Mem (frameMem e) (frameSlot e) = e.cpu.reg 1#5 := by
  obtain ⟨hw, _, _⟩ := frameProps h
  unfold frameMem
  rw [← show addr (frameSlot e).toNat = frameSlot e by change BitVec.ofNat 64 _ = _; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  rw [read64Mem_eq_ofNat_u64At _ _ hw.noWrap, u64At_store64Mem _ _ _ hw.noWrap]
  change BitVec.ofNat 64 (e.cpu.reg 1#5).toNat = e.cpu.reg 1#5
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem codeByte {e : Env} {p : Preset} (hsize : e.textBytes = fetchSize p)
    (hp : CodePlaced e.base p) {i : Nat} (hi : i < byteCount p) :
    image e (e.base + addr i) := by
  have hn := hp.noWrap
  have hb := byteCount_le_fetchSize p
  unfold image Within
  rw [hsize, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show e.base.toNat + i < 2^64 by omega)]
  omega

theorem frameLoaded {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (h : Admissible (argsList a) 32 (readable m a) (writable m a) e m)
    (hs : e.textBytes = fetchSize a.preset) (hp : CodePlaced e.base a.preset)
    (hl : CodeLoaded e.base a.preset e.cpu.mem) : CodeLoaded e.base a.preset (frameMem e) := by
  intro i hi
  let q := e.base + addr i
  rw [show frameMem e q = e.cpu.mem q from frameOutside h q
    (fun hs' => (h.stackApart q hs').1 (codeByte hs hp hi))]
  exact hl i hi

theorem sizeWord (p : Preset) (n : Nat) (hn : n < 2^64) :
    (addr n <<< (5 : Nat)) + addr (baseBytes p) = addr (byteSize p n) := by
  have hshift : addr n <<< (5 : Nat) = addr (32 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, Nat.mul_comm n]
  rw [hshift, ← BitVec.ofNat_add, byteSize_eq]

theorem limitWord (p : Preset) :
    ((addr (baseBytes p) ^^^ (0xfff#12).signExtend 64) >>> (5 : Nat)) =
      addr (maxValidators p) := by cases p <;> decide

theorem argWord {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : entry m a) (h : Admissible (argsList a) 32 (readable m a) (writable m a) e m) :
    read64Mem (frameMem e) (addr a.validators) = addr (u64At m a.validators) := by
  rw [read64Mem_eq_ofNat_u64At _ _ he.2.1]
  congr 1
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro i hi
  have hq : Within a.validators 8 (addr (a.validators + i)) := by
    change Within a.validators 8 (BitVec.ofNat 64 (a.validators + i))
    rw [BitVec.ofNat_add]; exact fitsWord he.2.1 hi
  exact (frameOutside h _ (fun hs => (h.stackApart _ hs).2.1 hq)).trans (h.memory _)

theorem regPutSame (s : CPU) (r : Reg) (v : Addr) (h : r ≠ 0#5) :
    (cpuPut s r v).reg r = v := by simp [cpuPut_reg, h]

theorem regPutOther (s : CPU) (d r : Reg) (v : Addr) (h : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  exact reg_writeRegCpu_other s h v

theorem pcAdd {s : CPU} {b : Addr} {off delta : Nat} (h : s.pc = b + addr off) :
    s.pc + addr delta = b + addr (off + delta) := by
  rw [h, BitVec.add_assoc]
  change b + (BitVec.ofNat 64 off + BitVec.ofNat 64 delta) = b + BitVec.ofNat 64 (off + delta)
  rw [BitVec.ofNat_add]

structure Transition (sail : SailMachine) (s : CPU) (i : instruction) where
  next : SailMachine
  view : CPU
  run : stepScalar.run sail = .ok (some i) next
  board : ScalarBoard next
  agrees : StateAgrees ramWindowPred next view
  system : SystemRegistersAgree sail next
  viewEq : view = cpuStep s i

theorem abstractStep {sail : SailMachine} {s : CPU} {i : instruction}
    (h : ∃ next, stepScalar.run sail = .ok (some i) next ∧ ScalarBoard next ∧
      StateAgrees ramWindowPred next (cpuStep s i) ∧ SystemRegistersAgree sail next) :
    Nonempty (Transition sail s i) := by
  obtain ⟨next, hrun, hboard, hagree, hsystem⟩ := h
  exact ⟨⟨next, cpuStep s i, hrun, hboard, hagree, hsystem, rfl⟩⟩

theorem Transition.chain {sail : SailMachine} {s : CPU} {i : instruction}
    (t : Transition sail s i) (nr : isReturn i = false) {fm : SailMachine} {fs : CPU} {evs : List Event}
    (tail : SailWalk t.next t.view fm fs evs) :
    SailWalk sail s fm fs (mkEvent s i :: evs) := by
  have agreed := t.agrees
  rw [t.viewEq] at agreed tail
  exact SailWalk.step t.run nr agreed tail

structure FrameCursor (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  sail : SailMachine
  s : CPU
  board : ScalarBoard sail
  agrees : StateAgrees ramWindowPred sail s
  system : SystemRegistersAgree e.sail sail
  pc : s.pc = e.base + addr 8
  count : s.reg 5#5 = addr (u64At m a.validators)
  sp : s.reg 2#5 = frameSP e
  mem : s.mem = frameMem e
  preserved : ∀ q : Reg, q ≠ 2#5 → q ≠ 5#5 → s.reg q = e.cpu.reg q
  walk : ∀ {fm : SailMachine} {fs : CPU} {ev : List Event},
    SailWalk sail s fm fs ev → SailWalk e.sail e.cpu fm fs (frameEvents e a ++ ev)

theorem replayFrame (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) : Nonempty (FrameCursor e m a) := by
  obtain ⟨adm, board0, agrees0, placed, loaded, alignment, textSize, entryZero, inputRam, outputRam⟩ := ha
  have savedLoad := frameLoaded adm textSize placed loaded
  let m0 := e.sail
  let n := u64At m a.validators
  have ⟨stackWord, stackAlignment, inStack⟩ := frameProps adm
  have hCount := argWord he adm
  have hInput : e.cpu.reg 10#5 = addr a.validators := adm.argRegs 0 (by simp [argsList])
  have inAlign : (addr a.validators).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.validators < 2^64 by have h := he.2.1; unfold Fits at h; omega)]
    exact he.1
  have pc0 : e.cpu.pc = e.base + addr 0 := by rw [adm.pc, entryZero]
  obtain ⟨t0⟩ := abstractStep (i := iFrame)
    (step_rvc_addi (p := a.preset) board0 agrees0 placed alignment loaded
      0 pc0 (by cases a.preset <;> decide) (by decide) 0x1101#16 (by cases a.preset <;> decide) (by decide) 0x20#6 2#5
      (decodeCompressed m0 board0.bare).1)
  let s1 := t0.view
  have view1 : s1 = cpuStep e.cpu (iFrame) := t0.viewEq
  have pc1 : s1.pc = e.base + addr 2 := by
    rw [view1]
    exact pcAdd pc0
  have mem1 : s1.mem = e.cpu.mem := by
    rw [view1]
    rfl
  have load1 : CodeLoaded e.base a.preset s1.mem := mem1.symm ▸ loaded
  have sp1 : s1.reg 2#5 = frameSP e := by
    rw [view1]
    have ht : e.cpu.reg 2#5 + (0x20#6).signExtend 64 = frameSP e := by
      unfold frameSP
      change e.cpu.reg 2#5 + (-32#64) = e.cpu.reg 2#5 - 32#64
      bv_omega
    exact (regPutSame (cpuAdvance e.cpu 2) 2#5 _ (by decide)).trans ht
  have slot1 : s1.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64 = frameSlot e := by
    rw [sp1]; rfl
  have saveRam := slot1.symm ▸ stackWord
  have saveAlign := slot1.symm ▸ stackAlignment
  obtain ⟨t1⟩ := abstractStep (i := iSave)
    (step_rvc_sdsp (p := a.preset) t0.board t0.agrees placed alignment load1
      2 pc1 (by cases a.preset <;> decide) (by decide) 0xe806#16 (by cases a.preset <;> decide) (by decide) 2#6 1#5
      (decodeCompressed t0.next t0.board.bare).2.1 saveRam saveAlign)
  let s2 := t1.view
  have view2 : s2 = cpuStep s1 (iSave) := t1.viewEq
  have pc2 : s2.pc = e.base + addr 4 := by
    rw [view2]
    exact pcAdd pc1
  have rFrame (q : Reg) (hq : q ≠ 2#5) : s1.reg q = e.cpu.reg q := by
    rw [view1]
    exact regPutOther (cpuAdvance e.cpu 2) 2#5 q (e.cpu.reg 2#5 + (0x20#6).signExtend 64) hq
  have mem2 : s2.mem = frameMem e := by
    rw [view2]
    change store64Mem s1.mem (s1.reg 2#5 + (2#6 +++ 0#3).zeroExtend 64) (s1.reg 1#5) = _
    rw [mem1, slot1, rFrame 1#5 (by decide)]
    rfl
  have frLoad : CodeLoaded e.base a.preset s2.mem := mem2.symm ▸ savedLoad
  have r10 : s2.reg 10#5 + (0#12).signExtend 64 = addr a.validators := by
    rw [view2]
    change s1.reg 10#5 + 0#64 = _
    rw [rFrame 10#5 (by decide), BitVec.add_zero, hInput]
  have loadRam := r10.symm ▸ inputRam
  have loadAlign := r10.symm ▸ inAlign
  obtain ⟨t2⟩ := abstractStep (i := iLoad)
    (step_base_load8 (p := a.preset) t1.board t1.agrees placed alignment frLoad
      4 pc2 (by cases a.preset <;> decide) (by decide) 0x00053283#32
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) 0#12 10#5 5#5
      (decodeBase t1.next t1.board.bare).1 loadRam loadAlign)
  let s3 := t2.view
  have view3 : s3 = cpuStep s2 (iLoad) := t2.viewEq
  have pc3 : s3.pc = e.base + addr 8 := by
    rw [view3]
    change s2.pc + addr 4 = _
    exact pcAdd pc2
  have reg3 (q : Reg) (hq : q ≠ 5#5) : s3.reg q = s2.reg q := by
    rw [view3]
    exact regPutOther (cpuAdvance s2 4) 5#5 q (read64Mem s2.mem (s2.reg 10#5 + (0#12).signExtend 64)) hq
  have n3 : s3.reg 5#5 = addr n := by
    rw [view3]
    calc (cpuStep s2 iLoad).reg 5#5 = read64Mem s2.mem (s2.reg 10#5 + (0#12).signExtend 64) :=
           regPutSame (cpuAdvance s2 4) 5#5 (read64Mem s2.mem (s2.reg 10#5 + (0#12).signExtend 64)) (by decide)
      _ = addr n := by rw [r10, mem2, hCount]
  have sp2 : s2.reg 2#5 = frameSP e := by
    rw [view2]
    exact sp1
  have sp3 : s3.reg 2#5 = frameSP e := (reg3 2#5 (by decide)).trans sp2
  have mem3 : s3.mem = frameMem e := by
    rw [view3]
    exact mem2
  have ev3 : [mkEvent e.cpu iFrame, mkEvent s1 iSave, mkEvent s2 iLoad] = frameEvents e a := by
    simp only [frameEvents, mkEvent, accesses, iFrame, iSave, iLoad, pc0, pc1, pc2, sp1, sp2, slot1, r10]
    all_goals rfl
  refine ⟨⟨t2.next, s3, t2.board, t2.agrees, (t0.system.trans t1.system).trans t2.system, pc3, n3, sp3, mem3, ?_, ?_⟩⟩
  · intro q h2 h5
    calc s3.reg q = s2.reg q := reg3 q h5
      _ = s1.reg q := by rw [view2]; rfl
      _ = e.cpu.reg q := rFrame q h2
  · intro fm fs ev tail
    have walk2 := t2.chain rfl tail
    have walk1 := t1.chain rfl walk2
    have walk0 := t0.chain rfl walk1
    rw [← ev3]
    exact walk0

end Lantern.RISCV64.lantern_committee_cache_size
