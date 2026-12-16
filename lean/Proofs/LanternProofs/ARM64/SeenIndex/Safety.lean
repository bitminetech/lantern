import LanternProofs.ARM64.SeenIndex.Execution

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}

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




variable {stop : Lantern.Reference.Address} {U : Index} {xs : List (Nat × Lantern.Reference.Address)}

variable {geom : Layout}

theorem headOK (he : Entry m a) (j : Nat) (hj : j+8 ≤ 112) : Access a false (addr (a.seen+j)) :=
  fun _ hk => cwWithin he.geom.extentFits (by have : 112 ≤ a.extent := he.geom.fixedFits;omega : j+8 ≤ a.extent) hk

theorem fieldOK (hv : Valid geom a) (hi : i < geom.count) (j : Nat) (hj : j+8 ≤ 32) :
    Access a false (addr (geom.row i+j)) :=
  fun _ hk => hv.rowByte hi hj (by rw [← BitVec.ofNat_add];exact inRange (hv.fieldFit hi hj) hk)

variable {evs : List Event} {fuel : Nat}

theorem Safe.cell (safe : Safe e a evs fuel) (hv : Valid geom a) (hi : i < geom.slots)
    (k : Nat) (wr : Bool) :
    Safe e a (⟨pcAt e k,e.state.sp,[⟨wr,addr (geom.cell i),4⟩],none⟩ :: evs) (fuel+1) := by
  apply safe.add
  intro x hx
  rw [List.mem_singleton.mp hx]
  intro j hj
  have g := hv.cellByte hi (inRange (hv.cellFit hi) (show j < 4 from hj))
  rw [addr,BitVec.ofNat_add] at g
  split <;> exact g

theorem clearSafe (hv : Valid geom a) (sum : i+n = geom.slots) (z : Safe e a evs fuel) :
    Safe e a (clearLog e geom i n ++ evs) (fuel+2+8*n) := by
  induction n generalizing i with
  | zero => exact (z.skip 5).skip 4
  | succ n ih =>
    have h := ih (i := i+1) (by omega)
    have hi : i < geom.slots := by omega
    have h := ((((h.skip 8).skip 7).cell hv hi 6 true).skip 5).skip 4
    exact h.extendFuel (by omega)

theorem scanSafe (hv : Valid geom a) (h : Lantern.Reference.Address) (n : Nat) (z : Safe e a evs fuel) :
    Safe e a (scanLog e geom h n ++ evs) (fuel+8*(n+1)) := by
  induction n generalizing h with
  | zero =>
    have b := z.skip 28
    have b := (b.cell hv (hv.slotLt h) 27 false).skip 26
    simp only [scanLog,List.append_assoc]
    exact b.extendFuel (by omega)
  | succ n ih =>
    have b := ((ih (geom.next h)).skip 30).skip 29
    have b := b.skip 28
    have b := (b.cell hv (hv.slotLt h) 27 false).skip 26
    simp only [scanLog,List.append_assoc]
    exact b.extendFuel (by omega)

theorem fillSafe (hv : Valid geom a) (pr : Fill geom i T xs U) (z : Safe e a evs fuel) :
    Safe e a (fillLog e geom i xs ++ evs) (fuel+2+(32+8*geom.slots)*(geom.count - i)) := by
  induction pr with
  | done =>
    rw [Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    exact (z.skip 17).skip 16
  | @step idx tbl n h tail fin hi _ lt _ ih =>
    have b := ((ih.skip 33).skip 32).cell hv (hv.slotLt h) 31 true
    have b := scanSafe hv (geom.digest idx) n b
    have b := b.skip 25
    have b := b.skip 24
    have b := b.skip 23
    have b := b.load 22 _ (fieldOK hv hi 16 (by decide))
    have b := b.skip 21
    have b := b.load 20 _ (fieldOK hv hi 24 (by decide))
    have b := b.add 19 [⟨false,addr (geom.row idx),8⟩,⟨false,addr (geom.row idx+8),8⟩] (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact fieldOK hv hi 0 (by decide)
      · rw [List.mem_singleton.mp hx];exact fieldOK hv hi 8 (by decide))
    have b := b.skip 18
    have b := b.skip 17
    have b := b.skip 16

    simp only [fillLog,List.append_assoc]
    rw [show geom.count - idx = geom.count - (idx+1)+1 by omega,Nat.mul_succ]
    exact b.extendFuel (by omega)

theorem safety (e : Env) (he : Entry m a) (pr : Fill (layout m a) 0 empty xs U) :
    Safe e a (footprint e a (layout m a) xs) (stepBound m a) := by
  have z : Safe e a [] 0 := ⟨by simp,rfl,by simp,Nat.le_refl _⟩
  have b := fillSafe he.valid pr ((z.skip 35).skip 34)
  have b := b.skip 15
  have b := b.skip 14
  have b := b.skip 13
  have b := b.skip 12
  have b := b.load 11 _ (headOK he 16 (by decide))
  have b := b.load 10 _ (headOK he 8 (by decide))
  have b := b.skip 9
  have b := clearSafe he.valid (Nat.zero_add _) b
  have b := b.skip 3
  have b := b.skip 2
  have b := b.load 1 _ (headOK he 80 (by decide))
  have b := b.load 0 _ (headOK he 88 (by decide))
  simp only [footprint,List.append_assoc]
  exact b.extendFuel (by unfold stepBound;rw [Nat.sub_zero];omega)

end Lantern.ARM64.SeenIndex
