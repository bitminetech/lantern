import LanternProofs.RISCV64.lantern_committee_cache_init.Steps
import LanternReference.SaturatingSub

namespace Lantern.RISCV64.lantern_committee_cache_init

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open lantern_committee_cache_size (iFrame iSave iLoad frameArithmetic fitsWord pcAdd limitWord sizeWord)

set_option autoImplicit false

def ok (m : Lantern.Reference.Memory) (a : Args) : Prop := count m a ≤ CommitteeCacheSize.maxValidators a.preset

instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (ok m a) := inferInstanceAs (Decidable (_ ≤ _))

def frameEvents (e : Env) (a : Args) : List Event :=
  [⟨e.base + addr 0, e.cpu.reg 2#5, [], none⟩,
   ⟨e.base + addr 2, frameSP e, [⟨true, frameSlot e, 8⟩], none⟩,
   ⟨e.base + addr 4, frameSP e, [⟨false, addr a.validators, 8⟩], none⟩]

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
  have haddr : addr (frameSlot e).toNat = frameSlot e := by simp
  have hout := store64Mem_outside e.cpu.mem (frameSlot e).toNat (e.cpu.reg 1#5) hw.noWrap q
    (fun hi => hq (hs _ hi))
  rw [haddr] at hout
  exact hout

theorem frameValue {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (h : Admissible (argsList a) 32 (readable m a) (writable m a) e m) :
    read64Mem (frameMem e) (frameSlot e) = e.cpu.reg 1#5 := by
  obtain ⟨hw, _, _⟩ := frameProps h
  have haddr : addr (frameSlot e).toNat = frameSlot e := by simp
  have hv := u64At_store64Mem e.cpu.mem (frameSlot e).toNat (e.cpu.reg 1#5) hw.noWrap
  rw [haddr] at hv
  rw [← haddr, read64Mem_eq_ofNat_u64At _ _ hw.noWrap]
  change BitVec.ofNat 64 (u64At (store64Mem e.cpu.mem (frameSlot e) (e.cpu.reg 1#5))
    (frameSlot e).toNat) = e.cpu.reg 1#5
  rw [hv]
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
  exact (frameOutside h _ (fun hs => (h.stackApart _ hs).2.1 (Or.inl hq))).trans (h.memory _)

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
  let n := u64At m a.validators
  have ⟨stackWord, stackAlignment, inStack⟩ := frameProps adm
  have hCount := argWord he adm
  have hInput : e.cpu.reg 10#5 = addr a.validators := adm.argRegs 0 (by simp [argsList])
  have inAlign : (addr a.validators).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.validators < 2^64 by have h := he.2.1; unfold Fits at h; omega)]
    exact he.1
  have pc0 : e.cpu.pc = e.base + addr 0 := by rw [adm.pc, entryZero]
  obtain ⟨t0⟩ := stepHalf board0 agrees0 placed alignment loaded pc0 0 0x1101#16 iFrame
    (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (by decide) (retireFrame board0 agrees0)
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
  obtain ⟨t1⟩ := stepHalf t0.board t0.agree placed alignment load1 pc1 1 0xe806#16 iSave
    (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (by decide)
    (retireSave t0.board t0.agree saveRam saveAlign)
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
  have r10' : s2.reg 10#5 = addr a.validators := by
    have h := r10
    change s2.reg 10#5 + 0#64 = _ at h
    rwa [BitVec.add_zero] at h
  have loadRam := r10'.symm ▸ inputRam
  have loadAlign := r10'.symm ▸ inAlign
  obtain ⟨t2⟩ := stepWord t1.board t1.agree placed alignment frLoad pc2 2 0x00053283#32 iLoad
    (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (by decide)
    (retireLoad t1.board t1.agree 10#5 5#5 loadRam loadAlign)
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
  have ev3 : [event e.cpu iFrame, event s1 iSave, event s2 iLoad] = frameEvents e a := by
    simp only [frameEvents, event, accesses, lantern_committee_cache_size.accesses, iFrame, iSave, iLoad, pc0, pc1, pc2, sp1, sp2, slot1, r10]
    all_goals rfl
  refine ⟨⟨t2.next, s3, t2.board, t2.agree, (t0.system.trans t1.system).trans t2.system, pc3, n3, sp3, mem3, ?_, ?_⟩⟩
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

end Lantern.RISCV64.lantern_committee_cache_init
