import LanternProofs.ARM64.ComputeDomain.After

namespace Lantern.ARM64.ComputeDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

def trace (e : Env) (a : Args) (l : List Event) :=
  front e ++ l ++ post e a

theorem traceCalls (ha : admitted e m a) (l : List Event) :
    calls e (trace e a l) = "lantern_compute_fork_data_root" :: calls e l := by
  have f : calls e (front e) = [e.calleeName (ForkDataRoot.startPC e)] := rfl
  have z : calls e (post e a) = [] := by unfold post;split <;> rfl
  have app (x y : List Event) : calls e (x++y) = calls e x ++ calls e y := List.filterMap_append
  rw [trace,app,app,z,List.append_nil,f,ha.1.call];rfl

theorem lengthBound (e : Env) (a : Args) (l : List Event) :
    (trace e a l).length ≤ 24 + l.length := by
  have f : (front e).length = 8 := rfl
  have b : (post e a).length ≤ 16 := by unfold post;split <;> simp [body,back]
  rw [trace,List.length_append,List.length_append]
  omega

private theorem depth {l : List Event} (x : Event) (hx : x ∈ l) (e : Env) :
    (e.state.sp-x.low).toNat ≤ stackUse e l := by
  unfold stackUse
  generalize 0 = init
  induction l generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.map_cons,List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · have hge : ∀ (xs : List Nat) (a0 : Nat), a0 ≤ xs.foldl max a0 := by
        intro xs
        induction xs with
        | nil => exact fun _ => le_rfl
        | cons _ _ ihy => intro a0; exact le_trans (le_max_left _ _) (ihy _)
      exact le_trans (le_max_right _ _) (hge _ _)
    · exact ih h _

theorem traceStack (ha : admitted e m a) (h : Call e m a s) {l : List Event}
    (bound : stackUse (sub e s) l ≤ 432) : stackUse e (trace e a l) ≤ 496 := by
  apply stackUse_le_of_all
  intro x hx
  have top : e.state.sp = addr (low e)+64#64 := by rw [← lowAddr ha,BitVec.add_assoc];exact (BitVec.add_zero _).symm
  have own (z : x.low = e.state.sp ∨ x.low = addr (low e)) : (e.state.sp-x.low).toNat ≤ 496 := by
    rcases z with z|z
    · rw [z,BitVec.sub_self];decide
    · rw [z,top];bv_omega
  rw [trace,List.mem_append,List.mem_append] at hx
  rcases hx with (f|child)|p
  · apply own
    simp only [front,List.mem_cons,List.not_mem_nil,or_false] at f
    rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact .inl rfl | exact .inr rfl
  · have b := (depth x child _).trans bound
    change (s.sp-x.low).toNat ≤ 432 at b
    rw [h.sp] at b
    rw [top];bv_omega
  · apply own
    unfold post at p
    split at p <;> simp only [body,back,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at p
    · rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact .inl rfl | exact .inr rfl
    · rcases p with rfl|rfl|rfl
      all_goals first | exact .inl rfl | exact .inr rfl

abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

def Safe (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q

private theorem parent (he : Entry m a) (ha : admitted e m a) (x : DataAccess)
    (hx : x ∈ (front e ++ post e a).flatMap Event.accesses) : Safe e a x := by
  have sk (w : Bool) (i n : Nat) (hi : i+n ≤ 64) : Safe e a ⟨w,addr (low e+i),n⟩ := by
    intro q hq ns
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact (ns (localByte ha hi (ForkDataRoot.byteIn (localFit ha hi) (List.mem_range.mp hj)))).elim
  have kind : Safe e a ⟨false,addr a.kind,4⟩ := by
    intro q hq _
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inl (.inl (ForkDataRoot.byteIn he.kindFit (List.mem_range.mp hj)))
  have out (k n : Nat) (h : k+n ≤ 32) : Safe e a ⟨true,addr (a.out+k),n⟩ := by
    intro q hq _
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    obtain ⟨fit,ok⟩ := output he h
    exact ok _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj))
  unfold post at hx
  split at hx <;> simp only [front,back,body,startEvent,ev,callEvent,endEvent,slots,rd,wr,
    List.cons_append,List.nil_append,List.flatMap_cons,List.flatMap_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
  · rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact sk true 0 8 (by decide)
    · exact sk true 8 8 (by decide)
    · exact sk true 16 8 (by decide)
    · exact sk true 24 8 (by decide)
    · exact sk false 16 8 (by decide)
    · exact sk false 24 8 (by decide)
    · exact kind
    · exact out 0 4 (by decide)
    · exact sk false 32 8 (by decide)
    · exact out 4 8 (by decide)
    · exact sk false 40 8 (by decide)
    · exact out 12 8 (by decide)
    · exact sk false 48 8 (by decide)
    · exact out 20 8 (by decide)
    · exact sk false 56 4 (by decide)
    · exact out 28 4 (by decide)
    · exact sk false 0 8 (by decide)
    · exact sk false 8 8 (by decide)
  · rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact sk true 0 8 (by decide)
    · exact sk true 8 8 (by decide)
    · exact sk true 16 8 (by decide)
    · exact sk true 24 8 (by decide)
    · exact sk false 0 8 (by decide)
    · exact sk false 8 8 (by decide)

theorem access (he : Entry m a) (ha : admitted e m a) (h : Call e m a s)
    {l : List Event} (g : Guarantee e s t a l) (w : Bool) (q : Reference.Address)
    (hq : q ∈ dataBytes e w (trace e a l)) : allowed a w q := by
  have filt := (List.mem_filter.mp hq).2
  have ns : ¬stack e q := by intro sk;simp [sk] at filt
  have ni : ¬image e q := by intro im;simp [im] at filt
  have nsub : ¬stack (sub e s) q := fun z => ns (childStack ha h.sp z).1
  have nimg : ¬image (sub e s) q := ni
  have nested (z : q ∈ dataBytes e w l) : allowed a w q := by
    have z' : q ∈ dataBytes (sub e s) w l :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp z).1,by simp [nsub,nimg]⟩
    have wr (hw : ForkDataRoot.Writable (fork a (dst e)) q) : Writable a q :=
      (writeFork _ _ hw).resolve_right (fun hd => ns (inDst ha hd))
    cases w
    · rcases g.reads q z' with hr | hw | no
      · exact Or.inl (readFork _ _ hr)
      · exact Or.inr (wr hw)
      · exact no.elim
    · exact wr ((g.writes q z').resolve_right id)
  by_cases child : q ∈ dataBytes e w l
  · exact nested child
  have caller : q ∈ dataBytes e w (front e ++ post e a) := by
    rw [ForkDataRoot.bytesAppend,List.mem_append]
    rw [trace,ForkDataRoot.bytesAppend,ForkDataRoot.bytesAppend,List.mem_append,List.mem_append] at hq
    rcases hq with (f|c)|p
    · exact .inl f
    · exact (child c).elim
    · exact .inr p
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp (List.mem_filter.mp caller).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  exact parent he ha x hx q inside ns

end Lantern.ARM64.ComputeDomain
