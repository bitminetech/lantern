import LanternProofs.ARM64.PtcVote.Execution

namespace Lantern.ARM64.PtcVote

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n : Nat}
open Lantern.Reference.ProduceCopyBits (octetIndex bitIndex)

def Allowed (a : Args) (x : DataAccess) : Prop :=
  ∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j)

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    Allowed a x
  steps : l.length ≤ fuel

theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, Allowed a x) :
    Safe e a (⟨pcAt e i,e.state.sp,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)

theorem Safe.extendFuel {e : Env} {a : Args} {l : List Event} {fuel b : Nat}
    (h : Safe e a l fuel) (le : fuel ≤ b) : Safe e a l b :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩



def Access (a : Args) (w : Bool) (p : Lantern.Reference.Address) :=
  ∀ j : Nat, j < 8 → if w then Writable a (p + addr j) else Readable a (p + addr j)
theorem Safe.load {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Access a false (addr p)) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i [⟨false,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ok)

theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Access a true (addr p)) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i [⟨true,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ok)



theorem Safe.byte {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (w : Bool)
    (ok : if w then Writable a (addr p) else Readable a (addr p)) :
    Safe e a (octetLog e i w p :: l) (fuel+1) := by
  apply h.add
  intro x hx
  rw [List.mem_singleton.mp hx]
  intro j hj
  change j < 1 at hj
  rw [show j = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
  exact ok


theorem safeEdits (he : Entry m a) (hi : i < size a) {l : List Event}
    (h : Safe e a l n) : Safe e a (edits e a i ++ l) (n+23) := by
  have f3 := nodeField (field he hi (k := 3) (by decide)).1
  have h := (h.byte 36 _ true (.inl f3)).skip 35 |>.skip 34 |>.skip 33 |>.skip 32
  have h := h.byte 31 _ false (.inr f3)
  have f1 := nodeField (field he hi (k := 1) (by decide)).1
  have h := (h.byte 30 _ true (.inl f1)).skip 29 |>.skip 28 |>.skip 27 |>.skip 26
  have h := h.byte 25 _ false (.inr f1)
  have f2 := nodeField (field he hi (k := 2) (by decide)).1
  have h := (h.byte 24 _ true (.inl f2)).skip 23
  have h := h.byte 22 _ false (.inr f2)
  have f0 := nodeField (field he hi (k := 0) (by decide)).1
  have h := (h.byte 21 _ true (.inl f0)).skip 20
  have h := h.byte 19 _ false (.inr f0)

  exact h.skip 18 |>.skip 17 |>.skip 16 |>.skip 15 |>.skip 14

theorem loopSafe (e : Env) (he : Entry m a) (i left : Nat) (le : i+left = size a) :
    Safe e a (loopLog e m a i left) (5+32*left) := by
  induction left generalizing i with
  | zero =>
    rw [loopLog]
    have h : Safe e a [quiet e 40,quiet e 41] 2 :=
      ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
    have hw : Access a true (addr a.out) :=
      fun _ hj => .inr (cwWithin he.outFit (by decide : 0+8 ≤ 8) hj)
    exact ((h.store 39 _ hw).skip 8).skip 7
  | succ j ih =>
    have hi : i < size a := by omega
    have hd : Access a false (addr (a.ptc+i*8)) := fun _ hj =>
      .inl (.inl (cwWithin he.ptcFit (by omega : i*8+8 ≤ size a * 8) hj))
    have tail := ((ih (i+1) (by omega)).skip 38).skip 37
    rw [loopLog,bodyLog]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    have body : Safe e a (matchLog e m a i ++
        quiet e 37 :: quiet e 38 :: loopLog e m a (i+1) j) (5+32*j+27) := by
      unfold matchLog
      split
      · split
        · exact ((tail.skip 13).skip 12).extendFuel (by omega)
        · exact ((safeEdits he hi tail).skip 13).skip 12
      · exact tail.extendFuel (by omega)
    exact (((((body.skip 11).skip 10).load 9 _ hd).skip 8).skip 7).extendFuel (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have hv (n) (h : n+8 ≤ 32) : Access a false (addr (a.vote+n)) :=
    fun _ hj => .inl (.inr (cwWithin he.voteFit h hj))
  have h := ((loopSafe e he 0 (size a) (Nat.zero_add _)).skip 6).skip 5
  have h := (h.load 4 _ (hv 0 (by decide))).load 3 _ (hv 24 (by decide))
  exact (((h.load 2 _ (hv 16 (by decide))).load 1 _ (hv 8 (by decide))).skip 0).extendFuel
    (by unfold stepBound;omega)

end Lantern.ARM64.PtcVote
