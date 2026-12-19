import LanternProofs.GetValidatorsSweepWithdrawals

namespace Lantern.Proofs.GetValidatorsSweepWithdrawals

open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Reference.GetBuilderWithdrawals (maxCount listBytes)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.Reference.WithdrawalAppend (word)
open EthLib.Consensus (Withdrawal)
open GetIndexForNewBuilder (u64At_lt)
open Lantern.Models
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {a : Args} {m b c d : Memory} {p n i j k off v : Nat}
  {next : UInt64} {ws : Array Withdrawal} {w : Withdrawal} {xs : List (Nat × Nat)}

/-- A batch of disjoint eight-byte stores. The list is in reverse execution order. -/
structure Change (b c : Memory) (xs : List (Nat × Nat)) : Prop where
  get : ∀ p v, (p,v) ∈ xs → u64At c p = v
  same : ∀ q, (∀ x ∈ xs, ¬Within x.1 8 q) → c q = b q

theorem beginChange (b : Memory) : Change b b [] :=
  ⟨by simp,fun _ _ => rfl⟩

theorem Change.read (h : Change b c xs) (fit : Fits p n)
    (away : ∀ x ∈ xs, x.1+8 ≤ p ∨ p+n ≤ x.1) : readLE c p n = readLE b p n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro j hj
  apply h.same
  intro x hx
  have := away x hx
  have := AddBuilderToRegistry.atByte fit hj
  unfold Within at *
  omega

theorem Change.push (h : Change b c xs) (wr : Wrote c d p 8 v)
    (away : ∀ x ∈ xs, x.1+8 ≤ p ∨ p+8 ≤ x.1) (fit : ∀ x ∈ xs, Fits x.1 8) :
    Change b d ((p,v)::xs) := by
  constructor
  · intro y z hy
    rcases List.mem_cons.mp hy with eq|hx
    · cases eq;exact wr.value
    refine Eq.trans (GetMaxPayloadGasLimit.readLE_congr ?_) (h.get y z hx)
    intro l hl
    apply wr.frame
    have sep := away (y,z) hx
    have bound := AddBuilderToRegistry.atByte (fit (y,z) hx) hl
    simp only [Within] at *
    omega
  · intro q hq
    exact (wr.frame q (hq (p,v) (.head _))).trans (h.same q (fun x hx => hq x (.tail _ hx)))

theorem Change.frame (h : Change b c xs) (fb : Frame m a b)
    (inside : ∀ x ∈ xs, a.out ≤ x.1 ∧ x.1+8 ≤ a.out+extent a) : Frame m a c := by
  intro q nq
  refine (h.same q ?_).trans (fb q nq)
  intro x hx
  have := inside x hx
  unfold Writable Within at *
  omega

def initWrites (a : Args) : List (Nat × Nat) :=
  [(a.out+32,0),(a.out+24,24),(a.out+16,listBytes a.preset),(a.out+8,0),(a.out,a.first)]

theorem hold (m : Memory) (p : Nat) {v : Nat} (h : u64At m p = v) : HoldsU64 m p v :=
  ⟨h ▸ u64At_lt m p,h⟩

theorem initial (he : Entry m a) (h : Change m b (initWrites a)) :
    Published m a b #[] (UInt64.ofNat a.first) 0 := by
  constructor
  · rw [UInt64.toNat_ofNat_of_lt' he.firstLt]
    exact hold _ _ (h.get _ _ (by simp [initWrites]))
  · exact hold _ _ (h.get _ _ (by simp [initWrites]))
  · exact hold _ _ (h.get _ _ (by simp [initWrites]))
  · exact hold _ _ (h.get _ _ (by simp [initWrites]))
  · exact hold _ _ (h.get _ _ (by simp [initWrites]))
  · simp
  · intro q nq
    apply h.same
    simp [initWrites,Within] at *
    omega

theorem frame (x : Published m a b ws next k) (small : ws.size ≤ limit a) : Frame m a b := by
  intro q h
  apply x.untouched
  have := inside a
  unfold Writable Within at *
  omega

def writes (a : Args) (i : Nat) (w : Withdrawal) (after : UInt64) : List (Nat × Nat) :=
  [(a.out+32,i+1),(dest a i+72,word w 4),(dest a i+64,word w 3),
   (dest a i+56,word w 2),(dest a i+80,word w 5),(dest a i+48,word w 1),
   (a.out,after.toNat),(dest a i+40,word w 0)]

theorem added (he : Entry m a) (x : Published m a b ws next k) (small : ws.size < limit a)
    {after : UInt64} (h : Change b c (writes a ws.size w after)) :
    Published m a c (ws.push w) after k := by
  have wide := inside a
  have fit := he.outFit
  constructor
  · exact hold _ _ (h.get _ _ (by simp [writes]))
  · exact hold _ _ ((h.read (by unfold Fits at *;omega) (by simp [writes,dest];omega)).trans x.done.2)
  · exact hold _ _ ((h.read (by unfold Fits at *;omega) (by simp [writes,dest];omega)).trans x.bytes.2)
  · exact hold _ _ ((h.read (by unfold Fits at *;omega) (by simp [writes,dest];omega)).trans x.off.2)
  · rw [Array.size_push];exact hold _ _ (h.get _ _ (by simp [writes]))
  · intro i hi j hj
    by_cases lt : i < ws.size
    · rw [Array.getElem_push_lt lt]
      apply hold
      refine (h.read ?_ ?_).trans (x.rows i lt j hj).2
      · unfold dest;unfold Fits at *;omega
      · simp [writes,dest];omega
    rw [Array.size_push] at hi
    have eq : i = ws.size := by omega
    subst i
    rw [Array.getElem_push_eq]
    apply hold
    apply h.get
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [writes, Nat.add_assoc]
  · intro q nq
    rw [Array.size_push] at nq
    refine (h.same q ?_).trans (x.untouched q (by unfold Within at *;omega))
    simp [writes,dest,Within] at *
    omega

theorem processed (he : Entry m a) (x : Published m a b ws next k) (small : ws.size ≤ limit a)
    (wr : Wrote b c (a.out+8) 8 (k+1)) : Published m a c ws next (k+1) := by
  have h := (beginChange b).push wr (by simp) (by simp)
  have wide := inside a
  have fit := he.outFit
  constructor
  · exact hold _ _ ((h.read (by unfold Fits at *;omega) (by simp)).trans x.index.2)
  · exact hold _ _ wr.value
  · exact hold _ _ ((h.read (by unfold Fits at *;omega) (by simp)).trans x.bytes.2)
  · exact hold _ _ ((h.read (by unfold Fits at *;omega) (by simp)).trans x.off.2)
  · exact hold _ _ ((h.read (by unfold Fits at *;omega) (by simp)).trans x.count.2)
  · intro i hi j hj
    apply hold
    refine (h.read ?_ ?_).trans (x.rows i hi j hj).2
    · unfold dest;unfold Fits at *;omega
    · simp [dest];omega
  · intro q nq
    exact (wr.frame q (by unfold Within at *;omega)).trans (x.untouched q nq)

end Lantern.Proofs.GetValidatorsSweepWithdrawals
