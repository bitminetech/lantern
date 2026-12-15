import LanternProofs.RlpHeaderStores
import LanternProofs.RISCV64.RlpHeader.Body

namespace Lantern.Proofs.RISCV64.RlpHeader

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpHeader


def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e a (len m a) ++ [written e 16 a.out,quietEvent e 17,quietEvent e 18]

structure Completed (forward : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : (machine forward).returned e final
  outcome : result forward m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem


theorem execute {m : Lantern.Reference.Memory} (he : Entry m a) (ha : admitted forward e m a) :
    Nonempty (Completed forward e m a) := by
    obtain ⟨b,s,p16,hc,bytes,fr,pre⟩ := prepare he ha
    obtain ⟨b17,s17,p17,_,st,storeWalk⟩ := saveWord (i := ⟨16,by decide⟩) he ha p16
      7 0 0 rfl rfl (by decide) (by decide) _ (cursorLt forward (digitsLe m a)) hc
    have ok := publish he bytes fr st
    obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
      retireAddi b17 s17 p17.core.agrees p17.core.board 10 0 0
    let before := aluCpu s17 10 0
    have statusCPU : cpuStep s17 (atIns forward 17) = before := rfl
    have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
    have statusWalk := stepAtState (i := ⟨17, by decide⟩) p17.core.agrees p17.core.board p17.core.placed p17.pc beforeRetire
    have p18 : before.pc = pcAt e 18 := by
      change (cpuPut (cpuAdvance s17 4) 10 0).pc = _
      rw [cpuPut_pc]
      exact increment p17.pc
    have nextPlaced : Placed forward e.canRead e.base before.mem := by
      simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p17.core.placed
    have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
      have different : r ≠ 10 := by
        intro h
        subst r
        exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
      exact (getAluOther s17 r 10 0 different).trans (p17.core.keptReg r (Or.inr (Or.inl hr)))
    have link : before.reg 1 = e.cpu.reg 1 :=
      (getAluOther s17 1 10 0 (by decide)).trans (p17.core.keptReg 1 (by decide))
    have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
    obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
      retireReturn beforeSail before nextAgree beforeBoard aligned
    have lastWalk := stepAtState (i := ⟨18, by decide⟩) nextAgree beforeBoard nextPlaced p18 lastRetire
    let final : Final := ⟨lastSail, cpuStep before returnInst⟩

    have ev17 : (⟨s17.pc,s17.reg 2,accesses s17 (atIns forward 17),none⟩ : Event) =
        quietEvent e 17 := Event.mk.injEq .. |>.mpr ⟨p17.pc,p17.core.keptReg _ (by decide),rfl,rfl⟩
    have ev18 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
        quietEvent e 18 := Event.mk.injEq .. |>.mpr ⟨p18,kept 2 (by decide),rfl,rfl⟩
    have last : SailWalk e.canRead b17 s17 final.sail final.cpu [quietEvent e 17,quietEvent e 18] := by
      rw [← ev17,← ev18]
      exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
    have status : final.cpu.reg 10 = 0 := getAluSame s17 10 0 (by decide)
    have mem : final.cpu.mem = s17.mem := by
      change (cpuPut (cpuAdvance s17 4) 10 0).mem = _
      rw [cpuPut_mem,cpuAdvance_mem]
    refine ⟨⟨final,by exact pre _ _ _ (storeWalk _ _ _ last),?_,by rw [status,mem];exact ok.1,mem.symm ▸ ok.2⟩⟩
    refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
        have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
          intro n hn
          simp [lp64dPreservedRegs] at hn
          omega
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p17.core.sys.trans (statusSys.trans lastSys)⟩
    change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_db_size.evenMask _ aligned, link]


end Lantern.Proofs.RISCV64.RlpHeader
