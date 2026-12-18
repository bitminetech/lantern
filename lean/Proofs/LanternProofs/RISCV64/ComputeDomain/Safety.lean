import LanternProofs.RISCV64.ComputeDomain.After

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def trace (e : Env) (a : Args) (l : List Event) :=
  front e ++ l ++ post e a


theorem traceCalls (ha : admitted e m a) {l : List Event} (g : Guarantee e u s t a l)
    (c : String) (hc : c ∈ calls e (trace e a l)) : c ∈ spec.callees := by
  have f : calls e (front e) = [e.calleeName (ForkDataRoot.start e)] := rfl
  have z : calls e (post e a) = [] := by unfold post;split <;> rfl
  have app (x y : List Event) : calls e (x++y) = calls e x ++ calls e y := List.filterMap_append
  rw [trace,app,app,z,List.append_nil,f,List.singleton_append,List.mem_cons] at hc
  rcases hc with rfl|hc
  · rw [ha.1.names]
    have ne : ForkDataRoot.start e ≠ shaAddress e := by
      have small := (ha.1.placed.mp ha.2.placed).noWrap
      have lo := ha.1.space
      have small' : shaOffset e.textBytes < 2^64 := by
        unfold shaOffset lantern_sha256_at.Linked.shaDelta;omega
      unfold ForkDataRoot.start shaAddress
      intro eq
      have same : addr 64 = addr (shaOffset e.textBytes) := by bv_omega
      have := congrArg BitVec.toNat same
      rw [show (addr 64).toNat = 64 by decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small'] at this
      omega
    simp [ne,spec]
  · obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp hc
    change x.target.map e.calleeName = some c at eq
    cases ht : x.target with
    | none => rw [ht] at eq;contradiction
    | some y =>
      have name : (sub e u s).calleeName y ∈ ForkDataRoot.spec.callees :=
        g.calls _ (List.mem_filterMap.mpr ⟨x,hx,by rw [ht];rfl⟩)
      change (if y == shaAddress e then "crypto_sha256" else "") ∈ ["lantern_sr_hash","crypto_sha256"] at name
      rw [ht,Option.map_some,ha.1.names,Option.some.injEq] at eq
      by_cases hy : (y == shaAddress e) = true
      · simp only [hy,ite_true] at eq
        rw [← eq];decide
      · rw [ite_eq_right hy] at name
        contradiction

theorem lengthBound (e : Env) (a : Args) (l : List Event) :
    (trace e a l).length ≤ 33 + l.length := by
  have f : (front e).length = 10 := rfl
  have b : (post e a).length ≤ 23 := by unfold post;split <;> simp [body,back,chunkTrace]
  rw [trace,List.length_append,List.length_append]
  omega

private theorem depth {l : List Event} (x : Event) (hx : x ∈ l) (e : Env) :
    (e.cpu.reg 2-x.sp).toNat ≤ stackUse e l := by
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

theorem traceStack (ha : admitted e m a) (h : Call e m a u s) {l : List Event}
    (bound : stackUse (sub e u s) l ≤ 496) : stackUse e (trace e a l) ≤ 560 := by
  apply stackUse_le_of_all
  intro x hx
  have top : e.cpu.reg 2 = addr (low e)+64#64 := by rw [← lowAddr ha,BitVec.add_assoc];exact (BitVec.add_zero _).symm
  have own (z : x.sp = e.cpu.reg 2 ∨ x.sp = addr (low e)) : (e.cpu.reg 2-x.sp).toNat ≤ 560 := by
    rcases z with z|z
    · rw [z,BitVec.sub_self];decide
    · rw [z,top];bv_omega

  rw [trace,List.mem_append,List.mem_append] at hx
  rcases hx with (f|child)|p
  · apply own
    simp only [front,opening,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at f
    rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact .inl rfl | exact .inr rfl
  · have b := (depth x child _).trans bound
    change (s.reg 2-x.sp).toNat ≤ 496 at b
    rw [h.sp] at b
    rw [top];bv_omega
  · apply own
    unfold post at p
    split at p <;> simp only [body,chunkTrace,back,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at p
    · rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact .inl rfl | exact .inr rfl
    · rcases p with rfl|rfl|rfl|rfl
      all_goals first | exact .inl rfl | exact .inr rfl

abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

def Safe (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q

private theorem parent (he : Entry m a) (ha : admitted e m a) (x : DataAccess)
    (hx : x ∈ (front e ++ post e a).flatMap Event.accesses) : Safe e a x := by
  have sk (w : Bool) (i n : Nat) (hi : i+n ≤ 64) : Safe e a ⟨w,addr (low e + i),n⟩ := by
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

    have fit : Fits (a.out+k) n := by have := he.outFit;unfold Fits at *;omega
    have z := ForkDataRoot.byteIn fit (List.mem_range.mp hj)
    exact Or.inr (show Within a.out 32 (addr (a.out+k) + addr j) by unfold Within at *;omega)
  unfold post at hx
  split at hx <;> simp only [front,opening,back,body,chunkTrace,linkEvent,row,quiet,rwEvent,
    List.cons_append,List.nil_append,List.flatMap_cons,List.flatMap_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
  · rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact sk true 48 8 (by decide)
    · exact sk true 0 8 (by decide)
    · exact sk true 8 8 (by decide)
    · exact sk false 0 8 (by decide)
    · exact sk false 8 8 (by decide)
    · exact kind
    · exact out 0 4 (by decide)
    · exact sk false 16 4 (by decide)
    · exact out 4 4 (by decide)
    · exact sk false 20 4 (by decide)
    · exact out 8 4 (by decide)
    · exact sk false 24 4 (by decide)
    · exact out 12 4 (by decide)
    · exact sk false 28 4 (by decide)
    · exact out 16 4 (by decide)
    · exact sk false 32 4 (by decide)
    · exact out 20 4 (by decide)
    · exact sk false 36 4 (by decide)
    · exact out 24 4 (by decide)
    · exact sk false 40 4 (by decide)
    · exact out 28 4 (by decide)
    · exact sk false 48 8 (by decide)
  · rcases hx with rfl|rfl|rfl|rfl
    · exact sk true 48 8 (by decide)
    · exact sk true 0 8 (by decide)
    · exact sk true 8 8 (by decide)
    · exact sk false 48 8 (by decide)

theorem access (he : Entry m a) (ha : admitted e m a) (h : Call e m a u s)
    {l : List Event} (g : Guarantee e u s t a l) (w : Bool) (q : Reference.Address)
    (hq : q ∈ dataBytes e w (trace e a l)) : allowed a w q := by
  have filt := (List.mem_filter.mp hq).2
  have ns : ¬stack e q := by intro sk;simp [sk] at filt
  have ni : ¬image e q := by intro im;simp [im] at filt
  have nsub : ¬stack (sub e u s) q := fun z => ns (childStack ha h.sp z).1
  have nimg : ¬image (sub e u s) q := ni
  have nested (z : q ∈ dataBytes e w l) : allowed a w q := by
    have z' : q ∈ dataBytes (sub e u s) w l :=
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

end Lantern.Proofs.RISCV64.ComputeDomain
