import LanternProofs.AppDbRecordStores
import LanternProofs.RISCV64.lantern_app_db_record.Body

namespace Lantern.Proofs.RISCV64.lantern_app_db_record

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.AppDbRecord


def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e a m ++ [written e 17 a.out,quietEvent e 18,quietEvent e 19]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : (machine).returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem


theorem execute {m : Lantern.Reference.Memory} (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Completed e m a) := by
    obtain ⟨b,s,p17,hc,fr,pre⟩ := prepare he ha
    obtain ⟨b18,s18,p18,_,st,storeWalk⟩ := saveWord (i := ⟨17,by decide⟩) he ha p17
      30 0 0 rfl rfl (by decide) (by decide) _ (bitFits he) hc
    have frame := st.frame (d := 0) (by decide) fr
    obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
      retireAddi b18 s18 p18.core.agrees p18.core.board 10 0 0
    let before := aluCpu s18 10 0
    have statusCPU : cpuStep s18 (atIns 18) = before := rfl
    have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
    have statusWalk := stepAtState (i := ⟨18, by decide⟩) p18.core.agrees p18.core.board p18.core.placed p18.pc beforeRetire
    have p19 : before.pc = pcAt e 19 := by
      change (cpuPut (cpuAdvance s18 4) 10 0).pc = _
      rw [cpuPut_pc]
      exact increment p18.pc
    have nextPlaced : Placed e.canRead e.base before.mem := by
      simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p18.core.placed
    have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
      have different : r ≠ 10 := by
        intro h
        subst r
        exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
      exact (getAluOther s18 r 10 0 different).trans (p18.core.keptReg r (Or.inr (Or.inl hr)))
    have link : before.reg 1 = e.cpu.reg 1 :=
      (getAluOther s18 1 10 0 (by decide)).trans (p18.core.keptReg 1 (by decide))
    have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
    obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
      retireReturn beforeSail before nextAgree beforeBoard aligned
    have lastWalk := stepAtState (i := ⟨19, by decide⟩) nextAgree beforeBoard nextPlaced p19 lastRetire
    let final : Final := ⟨lastSail, cpuStep before returnInst⟩

    have ev18 : (⟨s18.pc,s18.reg 2,accesses s18 (atIns 18),none⟩ : Event) =
        quietEvent e 18 := Event.mk.injEq .. |>.mpr ⟨p18.pc,p18.core.keptReg _ (by decide),rfl,rfl⟩
    have ev19 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
        quietEvent e 19 := Event.mk.injEq .. |>.mpr ⟨p19,kept 2 (by decide),rfl,rfl⟩
    have last : SailWalk e.canRead b18 s18 final.sail final.cpu [quietEvent e 18,quietEvent e 19] := by
      rw [← ev18,← ev19]
      exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
    have status : final.cpu.reg 10 = 0 := getAluSame s18 10 0 (by decide)
    have mem : final.cpu.mem = s18.mem := by
      change (cpuPut (cpuAdvance s18 4) 10 0).mem = _
      rw [cpuPut_mem,cpuAdvance_mem]
    refine ⟨⟨final,by exact pre _ _ _ (storeWalk _ _ _ last),?_,by rw [status,mem];exact ⟨rfl,st.value⟩,mem.symm ▸ frame⟩⟩
    refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
        have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
          intro n hn
          simp [lp64dPreservedRegs] at hn
          omega
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p18.core.sys.trans (statusSys.trans lastSys)⟩
    change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_db_size.evenMask _ aligned, link]


end Lantern.Proofs.RISCV64.lantern_app_db_record
