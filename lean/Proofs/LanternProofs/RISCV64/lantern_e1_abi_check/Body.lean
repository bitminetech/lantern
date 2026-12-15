import LanternProofs.E1AbiCheckStores
import LanternProofs.RISCV64.lantern_e1_abi_check.Setup

namespace Lantern.Proofs.RISCV64.lantern_e1_abi_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1AbiCheck


def tailEvents (e : Env) (v : Addr) :=
  [quietEvent e 147,quietEvent e 148] ++ (if v = 0 then [quietEvent e 149] else [])

theorem finish {v : Addr} (p : At e b s 147) (val : get s 7 = v) :
    ∃ bt t, At e bt t 150 ∧ t.mem = s.mem ∧ get t 6 = addr (if v = 0 then 1 else 0) ∧
      Fragment e b s bt t (tailEvents e v) := by
  let u := aluCpu s 6 0
  obtain ⟨bu,pu,w⟩ := addImm (i := ⟨147,by decide⟩) p 6 0 0 rfl (by decide) 0 rfl
  have pu : At e bu u 148 := pu
  have branchOk := retireBne _ _ pu.core.agrees pu.core.board 7 0 8 (by decide)
    (Even (i := ⟨148,by decide⟩) pu)
  have sem : cpuStep u (atIns 148) =
      {u with pc := pcAt e (if v = 0 then 149 else 150)} := by
    change {u with pc := if get s 7 ≠ 0 then u.pc + (8#13).signExtend 64
      else (cpuAdvance u 4).pc} = _
    have skip : u.pc + (8#13).signExtend 64 = pcAt e 150 := displace pu.pc _ (by decide)
    have ahead : (cpuAdvance u 4).pc = pcAt e 149 := increment pu.pc
    rw [val,skip,ahead]
    by_cases h : v = 0 <;> simp only [ne_eq,h,ite_true,ite_false,not_true_eq_false,not_false_eq_true]
  obtain ⟨bt,pt,wb⟩ := liftJump (i := ⟨148,by decide⟩) pu branchOk rfl rfl sem
  by_cases h : v = 0
  · simp only [h,ite_true,tailEvents] at pt wb ⊢
    obtain ⟨bf,pf,wf⟩ := addImm (i := ⟨149,by decide⟩) pt 6 0 1 rfl (by decide) 1 rfl
    exact ⟨bf,_,pf,rfl,rfl,fragmentAppend (fragmentAppend w wb) wf⟩
  · simp only [h,ite_false,tailEvents] at pt wb ⊢
    have all := fragmentAppend w wb
    exact ⟨bt,_,pt,rfl,rfl,all⟩

def prefixTrace (e : Env) (a : Args) (v : Lantern.Reference.Address) := scanEvents e a ++ tailEvents e v

theorem prepare (he : Entry ref a) (ha : admitted e ref a) :
    ∃ bt t, At e bt t 150 ∧ get t 6 = addr (E1AbiCheck.ref ref a) ∧ Framed ref a t.mem ∧
      Fragment e e.sail e.cpu bt t (prefixTrace e a (total ref a)) := by
  obtain ⟨b,s,p,mem,val,w⟩ := scan he ha
  obtain ⟨bt,t,pt,mt,vt,wt⟩ := finish p val
  refine ⟨bt,t,pt,by rw [ref_eq];exact vt,?_,fragmentAppend w wt⟩
  rw [mt,mem];exact fun q _ => ha.2.1.memory q

end Lantern.Proofs.RISCV64.lantern_e1_abi_check
