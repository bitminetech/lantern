import LanternProofs.RISCV64.lantern_app_store_slot.Body

namespace Lantern.Proofs.RISCV64.lantern_app_store_slot

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppStoreSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  bodyTrace e m a ++ [writtenEvent e a, quietEvent e 20, quietEvent e 21]

private theorem keepPlaced {e : Env} {m : Lantern.Reference.Memory} {a : Args} {before : Memory}
    (ha : admitted e m a) (he : Entry m a) (p : Placed e.canRead e.base before) (v : Addr) :
    Placed e.canRead e.base (store64Mem before (addr a.out) v) := by
  refine ⟨p.window, p.aligned, ?_, p.mapped⟩
  intro j hj
  have hi : image e (e.base + addr j) := by
    unfold image Within
    rw [pcNat p hj, ha.1.size]
    omega
  exact (store64Mem_outside before a.out v he.outFits _
    (fun hw => ha.2.1.dataApart _ hw hi)).trans (p.loaded j hj)

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : machine.returned e final
  status : final.cpu.reg 10 = 0
  after : final.cpu.mem = store64Mem e.cpu.mem (addr a.out) (addr (slot m a))

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨sail, s, pos, value, bodyWalk⟩ := executeBody e m a he ha
  have pointer : s.reg 11 = addr a.out :=
    (pos.core.keptReg 11 (Or.inr (Or.inl rfl))).trans (ha.2.1.argRegs 1 (by simp [argsList]))
  have zeroLoc : s.reg 11 + 0 = addr a.out := (BitVec.add_zero _).trans pointer
  have hal : (s.reg 11 + 0).toNat % 8 = 0 := by
    rw [zeroLoc]
    simpa only [Nat.add_zero] using alignedWord a.out 0 (by simpa only [Nat.add_zero] using he.outFits)
      he.outAligned (by decide)
  obtain ⟨storedSail, storedRetire, storedBoard, storedAgree, storedSys⟩ :=
    retireStore sail s pos.core.agrees pos.core.board (zeroLoc.symm ▸ ha.2.2.2) hal
  let after := store64Mem s.mem (addr a.out) (addr (slot m a))
  let stored := {cpuAdvance s 4 with mem := after}
  have storeCPU : cpuStep s (atIns 19) = stored := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11 + 0) (s.reg 30)} = _
    rw [zeroLoc, show s.reg 30 = _ from value]
  have storeWalk := stepAt (i := ⟨19, by decide⟩) pos.core pos.pc storedRetire
  have storeAgree : StateAgrees e.canRead storedSail stored := storeCPU ▸ storedAgree
  have p20 : stored.pc = pcAt e 20 := increment pos.pc
  have storedPlaced : Placed e.canRead e.base stored.mem := keepPlaced ha he pos.core.placed _
  obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
    retireAddi storedSail stored storeAgree storedBoard 10 0 0
  let before := aluCpu stored 10 0
  have statusCPU : cpuStep stored (atIns 20) = before := rfl
  have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
  have statusWalk := stepAtState (i := ⟨20, by decide⟩) storeAgree storedBoard storedPlaced p20 beforeRetire
  have p21 : before.pc = pcAt e 21 := by
    change (cpuPut (cpuAdvance stored 4) 10 0).pc = _
    rw [cpuPut_pc]
    exact increment p20
  have nextPlaced : Placed e.canRead e.base before.mem := by
    simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using storedPlaced
  have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
    have different : r ≠ 10 := by
      intro h
      subst r
      exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
    exact (getAluOther stored r 10 0 different).trans (pos.core.keptReg r (Or.inr (Or.inr (Or.inl hr))))
  have link : before.reg 1 = e.cpu.reg 1 :=
    (getAluOther stored 1 10 0 (by decide)).trans (pos.core.keptReg 1 (by decide))
  have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
  obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
    retireReturn beforeSail before nextAgree beforeBoard aligned
  have lastWalk := stepAtState (i := ⟨21, by decide⟩) nextAgree beforeBoard nextPlaced p21 lastRetire
  let final : Final := ⟨lastSail, cpuStep before returnInst⟩
  have sp : s.reg 2 = e.cpu.reg 2 := pos.core.keptReg 2 (by decide)
  have ev19 : (⟨s.pc, s.reg 2, accesses s (atIns 19), none⟩ : Event) = writtenEvent e a := by
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc, sp, ?_, rfl⟩
    change [DataAccess.mk true (s.reg 11 + 0) 8] = _
    rw [zeroLoc]
  have ev20 : (⟨stored.pc, stored.reg 2, accesses stored (atIns 20), none⟩ : Event) =
      quietEvent e 20 := Event.mk.injEq .. |>.mpr ⟨p20, sp, rfl, rfl⟩
  have ev21 : (⟨before.pc, before.reg 2, accesses before returnInst, none⟩ : Event) =
      quietEvent e 21 := Event.mk.injEq .. |>.mpr ⟨p21, kept 2 (by decide), rfl, rfl⟩
  have completed : SailWalk e.canRead sail s final.sail final.cpu
      [writtenEvent e a, quietEvent e 20, quietEvent e 21] := by
    rw [← ev19, ← ev20, ← ev21]
    exact .step rfl storeWalk storeCPU.symm storeAgree
      (.step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree))
  refine ⟨⟨final, bodyWalk _ _ _ completed, ?_, getAluSame stored 10 0 (by decide), ?_⟩⟩
  · refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
      have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
        intro n hn
        simp [lp64dPreservedRegs] at hn
        omega
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, pos.core.sys.trans (storedSys.trans (statusSys.trans lastSys))⟩
    change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_db_size.evenMask _ aligned, link]
  · have hs : s.mem = e.cpu.mem := funext pos.core.imageMemory
    change store64Mem s.mem (addr a.out) (addr (slot m a)) = _
    rw [hs]

end Lantern.Proofs.RISCV64.lantern_app_store_slot
