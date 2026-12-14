import LanternProofs.RISCV64.lantern_committee_cache_init.Markers

namespace Lantern.RISCV64.lantern_committee_cache_init

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open lantern_committee_cache_size (iSuccess iRestore iUnframe iReturn)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

def exitEvents (e : Env) (a : Args) : List Event :=
  let d := overflowOffset a.preset
  [⟨e.base + addr (d + 56), frameSP e, [⟨false, frameSlot e, 8⟩], none⟩,
   ⟨e.base + addr (d + 58), frameSP e, [], none⟩,
   ⟨e.base + addr (d + 60), e.cpu.reg 2#5, [], none⟩]

def successEvent (e : Env) (a : Args) : List Event :=
  [⟨e.base + addr (overflowOffset a.preset + 54), frameSP e, [], none⟩]

structure Exit (e : Env) (a : Args) (p : Point e a (overflowOffset a.preset + 56)) where
  final : Final
  mem : final.cpu.mem = p.s.mem
  status : final.cpu.reg 10#5 = p.s.reg 10#5
  abi : scalarMachine.returned e final
  walk : SailWalk p.sail p.s final.sail final.cpu (exitEvents e a)

private theorem readFrame (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (mem : Lantern.Reference.Memory) (heq : ∀ q, ¬writable m a q → mem q = frameMem e q) :
    read64Mem mem (frameSlot e) = e.cpu.reg 1#5 := by
  obtain ⟨hw, _, inStack⟩ := frameProps ha.1
  have addrSlot : addr (frameSlot e).toNat = frameSlot e := by simp
  have eq : read64Mem mem (addr (frameSlot e).toNat) =
      read64Mem (frameMem e) (addr (frameSlot e).toNat) := by
    rw [read64Mem_eq_ofNat_u64At _ _ hw.noWrap, read64Mem_eq_ofNat_u64At _ _ hw.noWrap]
    apply congrArg (BitVec.ofNat 64)
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi
    have hq : Within (frameSlot e).toNat 8 (addr ((frameSlot e).toNat + i)) := by
      change Within (frameSlot e).toNat 8 (BitVec.ofNat 64 ((frameSlot e).toNat + i))
      rw [BitVec.ofNat_add]
      exact fitWord hw.noWrap hi
    exact heq _ (ha.1.stackApart _ (inStack _ hq)).2.2
  rw [addrSlot] at eq
  exact eq.trans (frameValue ha.1)

theorem replayExit (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (p0 : Point e a (overflowOffset a.preset + 56))
    (sys : SystemRegistersAgree e.sail p0.sail) (sp : p0.s.reg 2#5 = frameSP e)
    (mem : ∀ q, ¬writable m a q → p0.s.mem q = frameMem e q)
    (kept : PreservesKept e p0.s) : Nonempty (Exit e a p0) := by
  let d := overflowOffset a.preset
  have placed := ha.2.2.2.1
  have align := ha.2.2.2.2.2.1
  obtain ⟨hRam, hAlign, _⟩ := frameProps ha.1
  have slot : p0.s.reg 2#5 + 16#64 = frameSlot e := by rw [sp]; rfl
  have hload := readFrame e m a ha p0.s.mem mem
  obtain ⟨t1⟩ := stepHalf p0.board p0.agree placed align p0.code p0.pc 25 0x60c2#16 iRestore
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (retireRestore p0.board p0.agree (slot.symm ▸ hRam) (slot.symm ▸ hAlign))
  let z1 : RegStep p0 iRestore 2 1#5 (read64Mem p0.s.mem (p0.s.reg 2#5 + 16#64)) := ⟨t1, t1.viewEq⟩
  let p1 := z1.point
  obtain ⟨t2⟩ := stepHalf p1.board p1.agree placed align p1.code p1.pc 26 0x6105#16 iUnframe
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (retireUnframe p1.board p1.agree)
  let z2 : RegStep p1 iUnframe 2 2#5 (p1.s.reg 2#5 + 32#64) := ⟨t2, t2.viewEq⟩
  let p2 := z2.point
  have hra : p2.s.reg 1#5 = e.cpu.reg 1#5 := by
    rw [z2.other _ (by decide), z1.reg (by decide), slot, hload]
  have hsp1 : p1.s.reg 2#5 = frameSP e := (z1.other _ (by decide)).trans sp
  have hsp2 : p2.s.reg 2#5 = e.cpu.reg 2#5 := by
    rw [z2.reg (by decide), hsp1]
    rw [frameSP, lantern_committee_cache_size.frameSP, BitVec.sub_add_cancel]
  have hEven : (p2.s.reg 1#5).toNat % 2 = 0 := hra.symm ▸ ha.1.raEven
  obtain ⟨t3⟩ := stepHalf p2.board p2.agree placed align p2.code p2.pc 27 0x8082#16 iReturn
    (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
    (retireReturn p2.board p2.agree hEven)
  have returnReg (s : CPU) (pc : Addr) (reg : Reg) : ({s with pc := pc} : CPU).reg reg = s.reg reg := rfl
  have r3 (r : Reg) : t3.view.reg r = p2.s.reg r := by
    rw [t3.viewEq]
    exact returnReg p2.s (p2.s.reg 1#5) r
  have mem3 : t3.view.mem = p0.s.mem := by rw [t3.viewEq]; exact z2.mem.trans z1.mem
  have hpc3 : t3.view.pc = e.cpu.reg 1#5 := by rw [t3.viewEq]; exact hra
  let final : Final := ⟨t3.next, t3.view⟩
  have hstatus : final.cpu.reg 10#5 = p0.s.reg 10#5 :=
    (r3 _).trans ((z2.other _ (by decide)).trans (z1.other _ (by decide)))
  have hABI : scalarMachine.returned e final := by
    change Returned e final ∧ final.cpu.reg 1#5 = e.cpu.reg 1#5 ∧ SystemRegistersAgree e.sail final.sail
    refine ⟨⟨hpc3, ?_⟩, (r3 _).trans hra, ((sys.trans t1.system).trans t2.system).trans t3.system⟩
    intro q hq
    by_cases isSP : BitVec.ofNat 5 q = 2#5
    · change final.cpu.reg (BitVec.ofNat 5 q) = e.cpu.reg (BitVec.ofNat 5 q)
      rw [isSP]
      exact (r3 _).trans hsp2
    · have others : q ≠ 1#5 ∧ q ≠ 5#5 ∧ q ≠ 6#5 ∧ q ≠ 7#5 ∧ q ≠ 10#5 ∧ q ≠ 28#5 := by
        simp [lp64dPreservedRegs] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | contradiction | decide
      obtain ⟨h1, h5, h6, h7, h10, h28⟩ := others
      exact (r3 q).trans ((z2.other q isSP).trans ((z1.other q h1).trans (kept q isSP h5 h6 h7 h10 h28)))
  have acts : [event p0.s iRestore, event p1.s iUnframe, event p2.s iReturn] = exitEvents e a := by
    have h0 := p0.pc
    have h1 := p1.pc
    have h2 := p2.pc
    have slot' : frameSP e + (2#6 +++ 0#3).zeroExtend 64 = frameSlot e := rfl
    simp only [exitEvents, event, accesses, lantern_committee_cache_size.accesses, h0, h1, h2,
      sp, hsp1, hsp2, slot']
  refine ⟨⟨final, mem3, hstatus, hABI, ?_⟩⟩
  rw [← acts]
  exact t1.chain rfl (t2.chain rfl (t3.last rfl))

end Lantern.RISCV64.lantern_committee_cache_init
