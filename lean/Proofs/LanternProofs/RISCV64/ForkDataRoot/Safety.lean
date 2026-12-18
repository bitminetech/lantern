import LanternProofs.RISCV64.ForkDataRoot.Tail

noncomputable section
namespace Lantern.Proofs.RISCV64.ForkDataRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ForkDataRoot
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
structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p n, Mutable a p n ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, Inside a p n ∧ x = ⟨false,addr p,n⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p n, Mutable a p n ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, Inside a p n ∧ x = ⟨false,addr p,n⟩)) :
    Safe e a (⟨start e + addr i,e.cpu.reg 2,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

private theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (observe e (i,[]) :: l) (fuel+1) :=
  h.add i [] (by simp)

private theorem Safe.out {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p n : Nat} (ok : Mutable a p n) :
    Safe e a (observe e (i,wr p n) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨p,n,ok,List.mem_singleton.mp hx⟩)

private theorem Safe.read {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p n : Nat} (ok : Inside a p n) :
    Safe e a (observe e (i,rd p n) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨p,n,ok,List.mem_singleton.mp hx⟩)


theorem shortSafe (e : Env) (a : Args) : Safe e a ((shortTicks a).map (observe e)) 5 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have g : Inside a a.work 8 := Or.inr (Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)
  exact ((((nil.skip 124).skip 120).skip 8).skip 4).read 0 g

theorem goodSafe (e : Env) (a : Args) : Safe e a ((fullTicks a).map (observe e)) 30 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have g : Inside a a.work 8 := Or.inr (Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)
  have v : Inside a a.version 4 := Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩
  have gen (j : Nat) (h : j+4 ≤ 32) : Inside a (a.genesis+j) 4 := Or.inr (Or.inl (by omega))
  have out (d n : Nat) (h : 32 ≤ d ∧ d+n ≤ 104) : Mutable a (a.work+d) n := by unfold Mutable;omega
  have l := (((nil.skip 116).skip 112).skip 108).skip 104
  have n := (l.out 100 (out 96 8 (by decide))).skip 96
  have n7 := (n.out 92 (out 92 4 (by decide))).read 88 (gen 28 (by decide))
  have n6 := (n7.out 84 (out 88 4 (by decide))).read 80 (gen 24 (by decide))
  have n5 := (n6.out 76 (out 84 4 (by decide))).read 72 (gen 20 (by decide))
  have n4 := (n5.out 68 (out 80 4 (by decide))).read 64 (gen 16 (by decide))
  have n3 := (n4.out 60 (out 76 4 (by decide))).read 56 (gen 12 (by decide))
  have n2 := (n3.out 52 (out 72 4 (by decide))).read 48 (gen 8 (by decide))
  have n1 := (n2.out 44 (out 68 4 (by decide))).read 40 (gen 4 (by decide))
  have n0 := (n1.out 36 (out 64 4 (by decide))).read 32 (gen 0 (by decide))

  have t := (n0.out 28 (out 56 8 (by decide))).out 24 (out 48 8 (by decide))
  have u := (t.out 20 (out 40 8 (by decide))).out 16 (out 32 8 (by decide))
  exact (((u.read 12 v).skip 8).skip 4).read 0 g

theorem byteIn {j : Nat} (fit : Fits p n) (hj : j < n) : Within p n (addr p + addr j) := by
  rw [← BitVec.ofNat_add]
  exact lantern_sha256_at.addrWithin _ _ _ fit hj

theorem Safe.access {l : List Event} (he : Entry m a) (hs : Safe e a l n)
    (w : Bool) (q : Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then required ≤ a.capacity → Writable a q else Readable a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,n,hd,rfl⟩ | ⟨d,n,hd,rfl⟩
  · exact fun space => hd.wr space _ (byteIn (hd.fits he space) (List.mem_range.mp hj))
  · exact hd.rd he _ (byteIn (hd.fits he) (List.mem_range.mp hj))

theorem Safe.stackUse {l : List Event} (hs : Safe e a l n) (tail : List Event) :
    Lantern.Proofs.RISCV64.Contract.stackUse e (l ++ tail) = Lantern.Proofs.RISCV64.Contract.stackUse e tail := by
  have h := hs.sp
  have hz : ((l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0) = 0 := by
    clear hs
    induction l with
    | nil => rfl
    | cons x tl ih =>
      rw [List.map_cons,List.foldl_cons,h x (by simp),BitVec.sub_self]
      exact ih (fun ev hv => h ev (by simp [hv]))
  rw [Lantern.Proofs.RISCV64.Contract.stackUse,List.map_append,List.foldl_append,hz]
  rfl

theorem bytesAppend (e : Env) (w : Bool) (a b : List Event) :
    dataBytes e w (a++b) = dataBytes e w a ++ dataBytes e w b := by
  simp only [dataBytes,List.flatMap_append,List.filter_append]

theorem Transfer.stackEq (h : Transfer e m a v t) (q : Reference.Address) :
    stack (tailEnv e v t) q ↔ stack e q := by simp only [stack,tailEnv,h.sp]

theorem Transfer.bytesEq (h : Transfer e m a v t) (w : Bool) (l : List Event) :
    dataBytes e w l = dataBytes (tailEnv e v t) w l := by
  unfold dataBytes
  refine congrArg (fun pred => List.filter pred _) (funext fun q => ?_)
  by_cases sk : stack e q
  · simp [sk,(h.stackEq q).mpr sk]
  · simp only [sk,mt (h.stackEq q).mp sk,decide_false]
    rfl

end Lantern.Proofs.RISCV64.ForkDataRoot
