import LanternProofs.ParentRoomMath
import LanternProofs.RISCV64.lantern_parent_room.Pending

namespace Lantern.Proofs.RISCV64.lantern_parent_room

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ParentRoom Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.ParentRoom

def Framed (m : Lantern.Reference.Memory) (a : Args) (after : Lantern.Reference.Memory) :=
  ∀ q, ¬writable m a q → after q = m q

def pathTrace (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  depositsTrace e a ++ withdrawalsTrace e a ++ consolidationsTrace e a ++ buildersTrace e a ++ pendingTrace e a

theorem prepare (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At a.preset e n t 63 ∧ get t 6 = addr (Lantern.Reference.ParentRoom.ref ref a) ∧
      Fragment e e.sail e.cpu n t (pathTrace e ref a) := by
  obtain ⟨_,_,p0,v0,w0⟩ := doDeposits he ha
  obtain ⟨_,_,p1,v1,w1⟩ := doWithdrawals he ha p0 v0
  obtain ⟨_,_,p2,v2,w2⟩ := doConsolidations he ha p1 v1
  obtain ⟨_,_,p3,v3,w3⟩ := doBuilders he ha p2 v2
  obtain ⟨_,_,p4,v4,w4⟩ := doPending he ha p3 v3
  exact ⟨_,_,p4,v4,(fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4)⟩

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathTrace e m a ++ [quietEvent e 63,quietEvent e 64]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : machine.returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨b34,s34,pos,ep,pre⟩ := prepare he ha
  have p34 := pos.core
  have original : s34.mem = m := funext (fun q => (pos.core.imageMemory q).trans (ha.2.1.memory q))
  let answer := addr (Lantern.Reference.ParentRoom.ref m a)
  have code : answer.toNat = Lantern.Reference.ParentRoom.ref m a := by
    unfold answer Lantern.Reference.ParentRoom.ref
    split <;> rfl
  obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
    retireAddi b34 s34 p34.agrees p34.board 10 6 0
  let before := aluCpu s34 10 answer
  have statusCPU : cpuStep s34 (atIns a.preset 63) = before := by
    change aluCpu s34 10 (get s34 6 + 0#64) = _
    rw [BitVec.add_zero,ep]
  have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
  have statusWalk := stepAtState (i := ⟨63, by decide⟩) p34.agrees p34.board p34.placed pos.pc beforeRetire
  have p35 : before.pc = pcAt e 64 := by
    change (cpuPut (cpuAdvance s34 4) 10 answer).pc = _
    rw [cpuPut_pc]
    exact increment pos.pc
  have nextPlaced : Placed a.preset e.canRead e.base before.mem := by
    simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p34.placed
  have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
    have different : r ≠ 10 := by
      intro h
      subst r
      exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
    exact (getAluOther s34 r 10 answer different).trans (p34.keptReg r (Or.inr (Or.inr (Or.inl hr))))
  have link : before.reg 1 = e.cpu.reg 1 :=
    (getAluOther s34 1 10 answer (by decide)).trans (p34.keptReg 1 (by decide))
  have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
  obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
    retireReturn beforeSail before nextAgree beforeBoard aligned
  have lastWalk := stepAtState (i := ⟨64, by decide⟩) nextAgree beforeBoard nextPlaced p35 lastRetire
  let final : Final := ⟨lastSail, cpuStep before returnInst⟩

  have ev34 : (⟨s34.pc,s34.reg 2,accesses s34 (atIns a.preset 63),none⟩ : Event) =
      quietEvent e 63 := Event.mk.injEq .. |>.mpr ⟨pos.pc,p34.keptReg _ (by decide),rfl,rfl⟩
  have ev35 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
      quietEvent e 64 := Event.mk.injEq .. |>.mpr ⟨p35,kept 2 (by decide),rfl,rfl⟩
  have last : SailWalk e.canRead b34 s34 final.sail final.cpu [quietEvent e 63,quietEvent e 64] := by
    rw [← ev34,← ev35]
    exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
  have status : final.cpu.reg 10 = answer := getAluSame s34 10 answer (by decide)
  have mem : final.cpu.mem = s34.mem := by
    change (cpuPut (cpuAdvance s34 4) 10 answer).mem = _
    rw [cpuPut_mem,cpuAdvance_mem]
  refine ⟨⟨final,pre _ _ _ last,?_,⟨by rw [status,code],mem.trans original⟩,fun q _ => congrFun (mem.trans original) q⟩⟩
  refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
      have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
        intro n hn
        simp [lp64dPreservedRegs] at hn
        omega
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p34.sys.trans (statusSys.trans lastSys)⟩
  change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
  rw [lantern_db_size.evenMask _ aligned, link]

end Lantern.Proofs.RISCV64.lantern_parent_room
