import LanternProofs.RISCV64.SidecarFulu.Execution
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

open Lantern.Proofs.RISCV64.lantern_get_blob_parameters (loopAccesses)


def AccessOk (e : Env) (m : Lantern.Reference.Memory) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, Within (buf e) 128 q ∨ if x.write then Within a.out 8 q else readable m a q

def Good (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (x : Event) :=
  (x.sp = addr (buf e) ∨ x.sp = addr (buf e+128)) ∧
  (x.target = none ∨ x.target = some l.callee) ∧ ∀ y ∈ x.accesses, AccessOk e m a y

def Allowed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (xs : List Event) :=
  ∀ x ∈ xs, Good e m a l x

theorem appendOk {xs ys} : Allowed e m a l (xs ++ ys) ↔ Allowed e m a l xs ∧ Allowed e m a l ys := by
  simp [Allowed,List.mem_append,or_imp,forall_and]

theorem consOk {x xs} : Allowed e m a l (x :: xs) ↔ Good e m a l x ∧ Allowed e m a l xs := by
  simp [Allowed]

theorem nilOk : Allowed e m a l [] := by simp [Allowed]

theorem frameAccess (ha : FrameEntry g e.base l (buf e) e.cpu) {k : Nat} (hk : k+8 ≤ 128) (w : Bool) :
    AccessOk e m a ⟨w,addr (buf e+k),8⟩ := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact .inl (addr_within_sub ha.fits hk (List.mem_range.mp hj))

theorem cfgOk (he : Entry m a) (hf : a.era = .fulu) (o : Nat)
    (h : o+8 ≤ GetBlobParameters.configSize) : AccessOk e m a ⟨false,addr (a.source+o),8⟩ := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have fit := he.sourceFit
  rw [sourceSize hf] at fit
  exact .inr (.inr (addr_within_sub he.sourceFit (by rw [sourceSize hf];exact h : o+8 ≤ sourceBytes a)
    (List.mem_range.mp hj)))

theorem calleeOk (ha : FrameEntry g e.base l (buf e) e.cpu) (he : Entry m a) (hf : a.era = .fulu)
    {xs} (obs : Observed e m a l xs) : Allowed e m a l xs := by
  intro ev hv
  refine ⟨.inl (obs.quiet ev hv).2,.inl (obs.quiet ev hv).1,?_⟩
  suffices ∀ x ∈ xs.flatMap Event.accesses, AccessOk e m a x from
    fun x hx => this x (List.mem_flatMap.mpr ⟨ev,hv,hx⟩)
  obtain ⟨n,sch,_,_,access⟩ := obs.log
  rw [access]
  have cfg := cfgOk (e := e) he hf
  have loop (k) (le : k ≤ 32) : ∀ x ∈ loopAccesses n (inputs e a) k,
      AccessOk e m a x := by
    induction k with
    | zero =>
      intro x hx
      simp only [loopAccesses,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact cfg 80 (by decide)
      · exact cfg 208 (by decide)
      · exact frameAccess ha (k:=8) (by decide) _
      · exact frameAccess ha (k:=16) (by decide) _
    | succ k ih =>
      intro x hx
      have first : AccessOk e m a ⟨false,addr (a.source+408+16*k),8⟩ := by
        rw [Nat.add_assoc]
        exact cfg _ (by unfold GetBlobParameters.configSize;omega)
      unfold loopAccesses at hx
      split at hx
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl
        · exact first
        · change AccessOk e m a ⟨false,addr (a.source+408+16*k+8),8⟩
          simp only [Nat.add_assoc]
          exact cfg _ (by unfold GetBlobParameters.configSize;omega)
        · exact frameAccess ha (k:=8) (by decide) _
        · exact frameAccess ha (k:=16) (by decide) _
      · rw [List.singleton_append,List.mem_cons] at hx
        exact hx.elim (fun h => h.symm ▸ first) (ih (by omega) x)
  intro x hx
  simp only [List.cons_append,List.nil_append,List.mem_cons] at hx
  rcases hx with rfl|rfl|hx
  · exact frameAccess ha (k:=0) (by decide) _
  · exact cfg 400 (by decide)
  · exact loop _ (sch.count ▸ he.count hf) _ hx

end Lantern.Proofs.RISCV64.SidecarFulu
