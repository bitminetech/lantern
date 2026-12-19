import LanternProofs.PayloadIndexSchedule
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Return

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.GetIndexedPayloadAttestation
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

noncomputable section

def sortTrace (e : Env) (a : Args) :=
  Lantern.ARM64.SortU64.footprint (child e a e.state) (sortArgs a)

def suffix (e : Env) (a : Args) : EndAt → List Event
  | .sort => ev e 59 :: sortTrace e a
  | last => [ev e (returnAt last)]

def trace (e : Env) (a : Args) (last : EndAt) (path : Tape) :=
  eventsLog e a path ++ suffix e a last

theorem length (e : Env) {last : EndAt} {path : Tape} (sched : Schedule a last path) :
    (trace e a last path).length ≤ 16*1600+1+Reference.SortU64.budget (sortArgs a) := by
  have h := sched.bounds.2
  have w := eventBound e a path
  have childLen : (sortTrace e a).length ≤ Reference.SortU64.budget (sortArgs a) := by
    rw [sortTrace,Lantern.ARM64.SortU64.footprint,List.length_map]
    exact (Reference.SortU64.scheduleOk (sortArgs a) .arm).1
  rw [trace,List.length_append]
  cases last <;> simp only [suffix,List.length_cons,List.length_nil] <;> omega

theorem sameRow (e d : Env) (a : Args) (s t : State) (base : e.base = d.base)
    (sp : s.sp = t.sp) (r : Reference.SortU64.Row) :
    Lantern.ARM64.SortU64.observe (child e a s) (sortArgs a) r =
      Lantern.ARM64.SortU64.observe (child d a t) (sortArgs a) r := by
  obtain ⟨i,touch⟩ := r
  cases touch <;> simp only [Lantern.ARM64.SortU64.observe,Lantern.ARM64.SortU64.quiet,
    Lantern.ARM64.SortU64.rd,Lantern.ARM64.SortU64.wr,pcAt,child,childBase,base,State.setPC,sp]

theorem runSort (ha : admitted e m a) (he : Entry m a) (h : Ready e 59 s)
    (ready : Exit m a s .sort) :
    ∃ f, Walk e s f (suffix e a .sort) ∧ Returned e f ∧
      Result m a (get f 0).toNat f.mem.read8 ∧ Unchanged m a f.mem.read8 := by
  obtain ⟨en,hit,pre,ptr,num⟩ := ready
  have adm := startSort ha he en hit h pre ptr num
  obtain ⟨f,w,⟨rt,_⟩,res,fr⟩ := Lantern.ARM64.SortU64.execution (child e a s) s.mem.read8
    (sortArgs a) (fullEntry he en pre) adm
  have done : Returned e f := by
    refine ⟨rt.1.trans (h.saved 30 (by decide) (by decide)),rt.2.1.trans h.sp,?_,
      rt.2.2.2.trans (h.saved 18 (by decide) (by decide))⟩
    exact fun j lo hi => (rt.2.2.1 j lo hi).trans (h.saved j (by omega) (by omega))
  obtain ⟨frame,result⟩ := Lantern.Proofs.GetIndexedPayloadAttestation.finish he en hit pre
    (n:=(get f 0).toNat) (c:=f.mem.read8) res fr
  have eq : sortTrace e a = Lantern.ARM64.SortU64.footprint (child e a s) (sortArgs a) := by
    apply List.map_congr_left
    exact fun r _ => sameRow e e a e.state s rfl h.sp.symm r
  rw [suffix,eq]
  exact ⟨f,transfer ha h (embed ha w),done,result,frame⟩

theorem safeRow (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (r : Reference.SortU64.Row) (ok : Reference.SortU64.Allowed (sortArgs a) r.2) :
    Safe e a [Lantern.ARM64.SortU64.observe (child e a e.state) (sortArgs a) r] := by
  obtain ⟨i,touch⟩ := r
  apply localSafe ha
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    cases touch <;> rfl
  · intro d hd
    cases touch <;> simp only [Lantern.ARM64.SortU64.observe,Lantern.ARM64.SortU64.quiet,
      Lantern.ARM64.SortU64.rd,Lantern.ARM64.SortU64.wr,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_singleton,List.not_mem_nil] at hd
    · subst d
      exact readPerm (fixedSpan he en hit (off:=16) (by decide)).fit (fun q r => childRead en hit q (.inr r))
    · subst d
      have hi : _ < (signers a).length := ok
      apply readPerm (elementFit he en (Nat.lt_of_lt_of_le hi (lengthBound a)))
      intro q r
      apply childRead en hit q
      left
      simp only [Reference.SortU64.Writable,sortArgs,Within,cell] at *
      omega
    · subst d
      have hi : _ < (signers a).length := ok
      apply writePerm (elementFit he en (Nat.lt_of_lt_of_le hi (lengthBound a)))
      intro q r
      apply childWrite en hit q
      simp only [Reference.SortU64.Writable,sortArgs,Within,cell] at *
      omega
  · cases touch <;> simp [calls,Lantern.ARM64.SortU64.observe,Lantern.ARM64.SortU64.quiet,
      Lantern.ARM64.SortU64.rd,Lantern.ARM64.SortU64.wr]

theorem safe (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule a last path) : Safe e a (trace e a last path) := by
  refine (safeRoute ha he sched.bounds.1).join ?_
  cases sched with
  | sort en hit =>
    have first : Safe e a [ev e 59] := by apply localSafe ha <;> simp [ev,calls]
    refine first.join (r:=(sortTrace e a)) ?_
    have ok := (Reference.SortU64.scheduleOk (sortArgs a) .arm).2
    unfold sortTrace Lantern.ARM64.SortU64.footprint
    generalize Reference.SortU64.schedule (sortArgs a) .arm = rows at ok ⊢
    induction rows with
    | nil => apply localSafe ha <;> simp [calls]
    | cons x xs ih => exact (safeRow ha he en hit x (ok x (.head _))).join (ih (fun y hy => ok y (.tail _ hy)))
  | _ => apply localSafe ha <;> simp [suffix,ev,calls]

end

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
