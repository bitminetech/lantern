import LanternProofs.RlpUint256Stores
import LanternProofs.RISCV64.lantern_rlp_uint256.Body

namespace Lantern.Proofs.RISCV64.lantern_rlp_uint256

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpUint256


def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e a (value m a) ++ [written e 25 a.out,quietEvent e 26,quietEvent e 27]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : (machine).returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem


theorem execute {m : Lantern.Reference.Memory} (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Completed e m a) := by
    obtain ⟨b,s,p25,hc,bytes,fr,pre⟩ := prepare he ha
    obtain ⟨b26,s26,p26,_,st,storeWalk⟩ := saveWord (i := ⟨25,by decide⟩) he ha p25
      7 0 0 rfl rfl (by decide) (by decide) _ (cursorLt (digitsLe m a)) hc
    have ok := publish he bytes fr st
    obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
      retireAddi b26 s26 p26.core.agrees p26.core.board 10 0 0
    let before := aluCpu s26 10 0
    have statusCPU : cpuStep s26 (atIns 26) = before := rfl
    have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
    have statusWalk := stepAtState (i := ⟨26, by decide⟩) p26.core.agrees p26.core.board p26.core.placed p26.pc beforeRetire
    have p27 : before.pc = pcAt e 27 := by
      change (cpuPut (cpuAdvance s26 4) 10 0).pc = _
      rw [cpuPut_pc]
      exact increment p26.pc
    have nextPlaced : Placed e.canRead e.base before.mem := by
      simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p26.core.placed
    have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
      have different : r ≠ 10 := by
        intro h
        subst r
        exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
      exact (getAluOther s26 r 10 0 different).trans (p26.core.keptReg r (Or.inr (Or.inl hr)))
    have link : before.reg 1 = e.cpu.reg 1 :=
      (getAluOther s26 1 10 0 (by decide)).trans (p26.core.keptReg 1 (by decide))
    have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
    obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
      retireReturn beforeSail before nextAgree beforeBoard aligned
    have lastWalk := stepAtState (i := ⟨27, by decide⟩) nextAgree beforeBoard nextPlaced p27 lastRetire
    let final : Final := ⟨lastSail, cpuStep before returnInst⟩

    have ev26 : (⟨s26.pc,s26.reg 2,accesses s26 (atIns 26),none⟩ : Event) =
        quietEvent e 26 := Event.mk.injEq .. |>.mpr ⟨p26.pc,p26.core.keptReg _ (by decide),rfl,rfl⟩
    have ev27 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
        quietEvent e 27 := Event.mk.injEq .. |>.mpr ⟨p27,kept 2 (by decide),rfl,rfl⟩
    have last : SailWalk e.canRead b26 s26 final.sail final.cpu [quietEvent e 26,quietEvent e 27] := by
      rw [← ev26,← ev27]
      exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
    have status : final.cpu.reg 10 = 0 := getAluSame s26 10 0 (by decide)
    have mem : final.cpu.mem = s26.mem := by
      change (cpuPut (cpuAdvance s26 4) 10 0).mem = _
      rw [cpuPut_mem,cpuAdvance_mem]
    refine ⟨⟨final,by exact pre _ _ _ (storeWalk _ _ _ last),?_,by rw [status,mem];exact ok.1,mem.symm ▸ ok.2⟩⟩
    refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
        have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
          intro n hn
          simp [lp64dPreservedRegs] at hn
          omega
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p26.core.sys.trans (statusSys.trans lastSys)⟩
    change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_db_size.evenMask _ aligned, link]


end Lantern.Proofs.RISCV64.lantern_rlp_uint256
