import LanternProofs.X86_64.ComputeDomain.After

namespace Lantern.X86_64.ComputeDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

abbrev allowed (a : Args) (w : Bool) (q : Val) :=
  if w then Writable a q else Readable a q ∨ Writable a q
def Safe (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q

theorem parent (he : Entry m a) (ha : admitted e m a) (x : DataAccess)
    (hx : x ∈ frontAcc e ++ postAcc e a) : Safe e a x := by
  have sk (w : Bool) (i n : Nat) (hi : i+n ≤ 72) : Safe e a ⟨w,addr (low e+i),n⟩ := by
    intro q hq ns
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    have z := within_of_add (lowFit ha hi) (List.mem_range.mp hj)
    have small := room ha
    apply False.elim
    apply ns
    rw [stackWithin ha]
    change Within _ 592 (addr (low e+i) + BitVec.ofNat 64 j)
    unfold Within low at *
    omega
  have ret : Safe e a ⟨false,e.cpu.regs.get .rsp,8⟩ := by
    have top : e.cpu.regs.get .rsp = addr (low e+64) := by rw [lowAddr ha];exact (BitVec.ofNat_add _ _).symm
    rw [top];exact sk false 64 8 (by decide)
  have kind : Safe e a (rd a.kind 4) := by
    intro q hq _
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inl (.inl (within_of_add he.kindFit (List.mem_range.mp hj)))
  have out (k n : Nat) (h : k+n ≤ 32) : Safe e a (wr (a.out+k) n) := by
    intro q hq _
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    have fit : Fits (a.out+k) n := by have := he.outFit;unfold Fits at *;omega
    have z := within_of_add fit (List.mem_range.mp hj)
    exact Or.inr (show Within a.out 32 (addr (a.out+k) + BitVec.ofNat 64 j) by unfold Within at *;omega)
  unfold postAcc middleAcc at hx
  split at hx <;> simp only [frontAcc,savedAcc,bodyAcc,restoreAcc,retAcc,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  · rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact sk true 8 8 (by decide)
    · exact sk true 16 8 (by decide)
    · exact sk true 0 8 (by decide)
    · exact sk false 8 8 (by decide)
    · exact sk false 16 8 (by decide)
    · exact kind
    · exact out 0 4 (by decide)
    · exact sk false 24 8 (by decide)
    · exact out 4 8 (by decide)
    · exact sk false 32 8 (by decide)
    · exact out 12 8 (by decide)
    · exact sk false 40 8 (by decide)
    · exact out 20 8 (by decide)
    · exact sk false 48 4 (by decide)
    · exact out 28 4 (by decide)
    · exact ret
  · rcases hx with rfl|rfl|rfl|rfl
    · exact sk true 8 8 (by decide)
    · exact sk true 16 8 (by decide)
    · exact sk true 0 8 (by decide)
    · exact ret

variable {l : Log} {before after : List (Cpu × Instr)}
theorem access (he : Entry m a) (ha : admitted e m a) (h : Call e a s) (g : Guarantee e s t a l)
    (pre : accessList before = frontAcc e) (last : accessList after = postAcc e a)
    (w : Bool) (q : Val) (hq : q ∈ dataBytes e w (before ++ obs s l ++ after)) : allowed a w q := by
  have filt := (List.mem_filter.mp hq).2
  have ns : ¬stack e q := by intro sk;simp [sk] at filt
  have ni : ¬code e q := by intro im;simp [im] at filt
  have nsub : ¬stack (sub e s) q := fun z => ns (inStack ha (childStack ha h.sp z).1)
  have nimg : ¬code (sub e s) q := ni
  by_cases child : q ∈ dataBytes e w (obs s l)
  · have z' : q ∈ dataBytes (sub e s) w (obs s l) :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp child).1,by simp [nsub,nimg]⟩
    have wr (hw : ForkDataRoot.Writable (fork a (dst e)) q) : Writable a q :=
      (writeFork _ _ hw).resolve_right (fun hd => ns (inDst ha hd))
    cases w
    · rcases g.reads q z' with hr | hw | no
      · exact Or.inl (readFork _ _ hr)
      · exact Or.inr (wr hw)
      · exact no.elim
    · exact wr ((g.writes q z').resolve_right id)
  have caller : q ∈ dataBytes e w (before ++ after) := by
    rw [dataBytes_append,List.mem_append]
    rw [dataBytes_append,dataBytes_append,List.mem_append,List.mem_append] at hq
    rcases hq with (f|c)|p
    · exact .inl f
    · exact (child c).elim
    · exact .inr p
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp (List.mem_filter.mp caller).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  exact parent he ha x (by rw [← pre,← last];unfold accessList at *;rw [List.flatMap_append] at hx;exact hx) q inside ns

private theorem depth (x : Cpu × Instr) (hx : x ∈ before) (e : Env) :
    (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ stackUse e before := by
  unfold stackUse
  generalize 0 = init
  induction before generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · have hge : ∀ (xs : List (Cpu × Instr)) (a0 : Nat), a0 ≤
          xs.foldl (fun acc v => max acc (e.cpu.regs.get .rsp + 8 - v.1.regs.get .rsp).toNat) a0 := by
        intro xs
        induction xs with
        | nil => exact fun _ => le_rfl
        | cons _ _ ihy => intro a0;exact le_trans (le_max_left _ _) (ihy _)
      exact le_trans (le_max_right _ _) (hge _ _)
    · exact ih h _

theorem traceStack (ha : admitted e m a) (h : Call e a s) (g : Guarantee e s t a l)
    (pre : ∀ x ∈ before, shallow e x.1) (last : ∀ x ∈ after, shallow e x.1) :
    stackUse e (before ++ obs s l ++ after) ≤ 592 := by
  apply stackUse_le_of_all
  intro x hx
  rw [List.mem_append,List.mem_append] at hx
  rcases hx with (f|c)|p
  · exact pre x f
  · have b := (depth x c (sub e s)).trans g.stack
    change (s.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 528 at b
    rw [h.sp] at b
    rw [lowAddr ha];bv_omega
  · exact last x p

end Lantern.X86_64.ComputeDomain
