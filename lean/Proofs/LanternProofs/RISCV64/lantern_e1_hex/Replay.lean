import LanternProofs.E1HexStores
import LanternProofs.RISCV64.lantern_e1_hex.Body

namespace Lantern.Proofs.RISCV64.lantern_e1_hex

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1Hex


def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e m a ++ [quietEvent e 21,quietEvent e 22]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : (machine).returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem


theorem execute {m : Lantern.Reference.Memory} (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Completed e m a) := by
    obtain ⟨b21,s21,p21,bytes,fr,pre⟩ := prepare he ha
    obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
      retireAddi b21 s21 p21.core.agrees p21.core.board 10 0 0
    let before := aluCpu s21 10 0
    have statusCPU : cpuStep s21 (atIns 21) = before := rfl
    have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
    have statusWalk := stepAtState (i := ⟨21, by decide⟩) p21.core.agrees p21.core.board p21.core.placed p21.pc beforeRetire
    have p22 : before.pc = pcAt e 22 := by
      change (cpuPut (cpuAdvance s21 4) 10 0).pc = _
      rw [cpuPut_pc]
      exact increment p21.pc
    have nextPlaced : Placed e.canRead e.base before.mem := by
      simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p21.core.placed
    have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
      have different : r ≠ 10 := by
        intro h
        subst r
        exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
      exact (getAluOther s21 r 10 0 different).trans (p21.core.keptReg r (Or.inr (Or.inl hr)))
    have link : before.reg 1 = e.cpu.reg 1 :=
      (getAluOther s21 1 10 0 (by decide)).trans (p21.core.keptReg 1 (by decide))
    have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
    obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
      retireReturn beforeSail before nextAgree beforeBoard aligned
    have lastWalk := stepAtState (i := ⟨22, by decide⟩) nextAgree beforeBoard nextPlaced p22 lastRetire
    let final : Final := ⟨lastSail, cpuStep before returnInst⟩

    have ev21 : (⟨s21.pc,s21.reg 2,accesses s21 (atIns 21),none⟩ : Event) =
        quietEvent e 21 := Event.mk.injEq .. |>.mpr ⟨p21.pc,p21.core.keptReg _ (by decide),rfl,rfl⟩
    have ev22 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
        quietEvent e 22 := Event.mk.injEq .. |>.mpr ⟨p22,kept 2 (by decide),rfl,rfl⟩
    have last : SailWalk e.canRead b21 s21 final.sail final.cpu [quietEvent e 21,quietEvent e 22] := by
      rw [← ev21,← ev22]
      exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
    have status : final.cpu.reg 10 = 0 := getAluSame s21 10 0 (by decide)
    have mem : final.cpu.mem = s21.mem := by
      change (cpuPut (cpuAdvance s21 4) 10 0).mem = _
      rw [cpuPut_mem,cpuAdvance_mem]
    refine ⟨⟨final,by exact pre _ _ _ last,?_,by rw [status,mem];exact ⟨rfl,bytes⟩,mem.symm ▸ fr⟩⟩
    refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
        have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
          intro n hn
          simp [lp64dPreservedRegs] at hn
          omega
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p21.core.sys.trans (statusSys.trans lastSys)⟩
    change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_db_size.evenMask _ aligned, link]


end Lantern.Proofs.RISCV64.lantern_e1_hex
