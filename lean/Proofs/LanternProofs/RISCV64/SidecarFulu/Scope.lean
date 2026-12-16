import LanternProofs.RISCV64.SidecarFulu.Safety
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

theorem savedOk (ha : FrameEntry g e.base l (buf e) e.cpu) (n) (hn : n ≤ 11) :
    Allowed e m a l (saveEvents e.base (buf e) n hn) ∧ Allowed e m a l (restoreEvents e.base (buf e) n) := by
  induction n with
  | zero => exact ⟨nilOk,nilOk⟩
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    simp only [restoreEvents,saveEvents,appendOk,h1,h2,consOk,nilOk,and_true,true_and]
    simp only [Good,stackRow,row,or_true,true_or,true_and,List.mem_singleton,forall_eq]
    exact ⟨frameAccess ha (by unfold savedIndex;omega) _,frameAccess ha (by omega) _⟩

theorem safeTrace (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    {xs} (o : Outcome) (obs : o ≠ .high → o ≠ .empty → Observed e m a l xs) :
    Allowed e m a l (trace e a l xs o) := by
  have ha := frameEntry h v
  obtain ⟨save,restore⟩ := savedOk (m := m) ha 11 (by decide)
  have out : AccessOk e m a ⟨true,addr a.out,8⟩ := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact .inr (addr_within_sub he.outFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
  have side (k : Nat) (le : k+8 ≤ 72) : AccessOk e m a ⟨false,addr (a.sidecar+k),8⟩ := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact .inr (.inl (addr_within_sub he.sideFit (by rw [sideSize hf];exact le : k+8 ≤ sideBytes a)
      (List.mem_range.mp hj)))
  have low := frameAccess (m:=m) (a:=a) ha (k:=0) (by decide) true
  have high := frameAccess (m:=m) (a:=a) ha (k:=16) (by decide) false
  cases o
  all_goals try have child := calleeOk ha he hf (obs (by decide) (by decide))
  all_goals simp only [trace,beforeTrace,startTrace,endTrace,returnEvents,setupTrace,appendOk,
    consOk,nilOk,save,restore,true_and,and_true]
  all_goals simp [Good,tick,row,out,side 8 (by decide),side 24 (by decide),side 40 (by decide),
    side 56 (by decide),side 64 (by decide),low,high]
  all_goals repeat first | exact save | exact restore | exact low | exact child | constructor

theorem lengthEvents (e : Env) (n : Nat) (hn : n ≤ 11) :
    (saveEvents e.base (buf e) n hn).length = n ∧ (restoreEvents e.base (buf e) n).length = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    simp [saveEvents,restoreEvents,h1,h2]

theorem lengthBound {o : Outcome} {xs : List Event} (obs : o ≠ .high → o ≠ .empty → Observed e m a l xs) :
    (trace e a l xs o).length ≤ 254 := by
  obtain ⟨s,r⟩ := lengthEvents e 11 (by decide)
  cases o <;> simp [trace,beforeTrace,startTrace,endTrace,returnEvents,setupTrace,s,r]
  all_goals have := (obs (by decide) (by decide)).bound;omega

end Lantern.Proofs.RISCV64.SidecarFulu
