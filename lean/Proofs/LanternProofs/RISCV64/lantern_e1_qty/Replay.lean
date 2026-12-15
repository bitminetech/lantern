import LanternProofs.E1QtyStores
import LanternProofs.RISCV64.lantern_e1_qty.Body

namespace Lantern.Proofs.RISCV64.lantern_e1_qty

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1Qty


def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e a (value m a) ++ [written e 18 a.out,quietEvent e 19,quietEvent e 20]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : (machine).returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem


theorem execute {m : Lantern.Reference.Memory} (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Completed e m a) := by
    obtain ⟨b,s,p18,hc,bytes,fr,pre⟩ := prepare he ha
    obtain ⟨b19,s19,p19,_,st,storeWalk⟩ := saveWord (i := ⟨18,by decide⟩) he ha p18
      7 0 0 rfl rfl (by decide) (by decide) _ (cursorLt (i := digits (value m a)) (by have := digitsLe m a;omega)) hc
    have ok := publish he bytes fr st
    obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
      retireAddi b19 s19 p19.core.agrees p19.core.board 10 0 0
    let before := aluCpu s19 10 0
    have statusCPU : cpuStep s19 (atIns 19) = before := rfl
    have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
    have statusWalk := stepAtState (i := ⟨19, by decide⟩) p19.core.agrees p19.core.board p19.core.placed p19.pc beforeRetire
    have p20 : before.pc = pcAt e 20 := by
      change (cpuPut (cpuAdvance s19 4) 10 0).pc = _
      rw [cpuPut_pc]
      exact increment p19.pc
    have nextPlaced : Placed e.canRead e.base before.mem := by
      simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p19.core.placed
    have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
      have different : r ≠ 10 := by
        intro h
        subst r
        exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
      exact (getAluOther s19 r 10 0 different).trans (p19.core.keptReg r (Or.inr (Or.inl hr)))
    have link : before.reg 1 = e.cpu.reg 1 :=
      (getAluOther s19 1 10 0 (by decide)).trans (p19.core.keptReg 1 (by decide))
    have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
    obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
      retireReturn beforeSail before nextAgree beforeBoard aligned
    have lastWalk := stepAtState (i := ⟨20, by decide⟩) nextAgree beforeBoard nextPlaced p20 lastRetire
    let final : Final := ⟨lastSail, cpuStep before returnInst⟩

    have ev19 : (⟨s19.pc,s19.reg 2,accesses s19 (atIns 19),none⟩ : Event) =
        quietEvent e 19 := Event.mk.injEq .. |>.mpr ⟨p19.pc,p19.core.keptReg _ (by decide),rfl,rfl⟩
    have ev20 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
        quietEvent e 20 := Event.mk.injEq .. |>.mpr ⟨p20,kept 2 (by decide),rfl,rfl⟩
    have last : SailWalk e.canRead b19 s19 final.sail final.cpu [quietEvent e 19,quietEvent e 20] := by
      rw [← ev19,← ev20]
      exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
    have status : final.cpu.reg 10 = 0 := getAluSame s19 10 0 (by decide)
    have mem : final.cpu.mem = s19.mem := by
      change (cpuPut (cpuAdvance s19 4) 10 0).mem = _
      rw [cpuPut_mem,cpuAdvance_mem]
    refine ⟨⟨final,by exact pre _ _ _ (storeWalk _ _ _ last),?_,by rw [status,mem];exact ok.1,mem.symm ▸ ok.2⟩⟩
    refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
        have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
          intro n hn
          simp [lp64dPreservedRegs] at hn
          omega
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p19.core.sys.trans (statusSys.trans lastSys)⟩
    change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_db_size.evenMask _ aligned, link]


end Lantern.Proofs.RISCV64.lantern_e1_qty
