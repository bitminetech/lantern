import LanternProofs.RISCV64.SeenSuperset.Loop

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000
def Access (a : Args) (w : Bool) (p : Lantern.Reference.Address) :=
  ∀ j : Nat, j < 8 → if w then Writable a (p + addr j) else Readable a (p + addr j)
def Allowed (a : Args) (x : DataAccess) : Prop :=
  ∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j)

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    Allowed a x
  steps : l.length ≤ fuel

theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, Allowed a x) :
    Safe e a (⟨pcAt e i,e.cpu.reg 2,xs,none⟩ :: l) (fuel+1) := by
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


theorem Safe.load {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Access a false (addr p)) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i [⟨false,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ok)

theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Access a true (addr p)) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i [⟨true,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ok)



variable {ans : Nat} {xs : List Nat}

variable {l : List Event} {fuel : Nat}

theorem Safe.octet (h : Safe e a l fuel) (i p : Nat) (ok : Readable a (addr p)) :
    Safe e a (rb e i p :: l) (fuel+1) := by
  apply h.add i [⟨false,addr p,1⟩]; intro x hx; rw [List.mem_singleton.mp hx]
  intro j hj
  have : j = 0 := by change j < 1 at hj; omega
  subst j
  change Readable a (addr p + addr 0)
  rw [show addr 0 = 0#64 by rfl,BitVec.add_zero];exact ok

theorem headerAccess (he : Entry m a) (j : Nat) (hj : j+8 ≤ 112) :
    Access a false (addr (a.seen+j)) := by
  have hf := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at hf
  exact fun _ hi => he.header hj (by rw [← BitVec.ofNat_add]; exact inRange (by unfold Fits;omega : Fits (a.seen+j) 8) hi)

theorem rowAccess (he : Entry m a) (hi : i < count m a) (j : Nat) (hj : j+8 ≤ 320) :
    Access a false (addr (row m a i+j)) := by
  have := he.rowBounds hi
  exact fun _ hk => he.rowByte hi hj (by rw [← BitVec.ofNat_add]; exact inRange (by unfold Fits;omega : Fits (row m a i+j) 8) hk)

theorem selAccess (he : Entry m a) (j : Nat) (hj : j+8 ≤ 32) :
    Access a false (addr (a.selector+j)) :=
  fun _ hi => .inr (.inl (cwWithin he.selFit hj hi))

theorem rootAccess (he : Entry m a) (j : Nat) (hj : j+8 ≤ 32) :
    Access a false (addr (a.root+j)) :=
  fun _ hi => .inr (.inr (.inl (cwWithin he.rootFit hj hi)))

attribute [local irreducible] u64At readLE same in
theorem compareSafe (he : Entry m a) (hi : i < count m a) (ok : Safe e a l fuel) :
    Safe e a (compareLog e m a i ++ l) (fuel+32) := by
  unfold compareLog
  repeat' split
  · have h := ok
    have h := (((h.skip 106).load 102 _ (rootAccess he 24 (by decide))).load 98 _ (rowAccess he hi 32 (by decide)))
    have h := (((h.skip 94).load 90 _ (rootAccess he 16 (by decide))).load 86 _ (rowAccess he hi 24 (by decide)))
    have h := (((h.skip 82).load 78 _ (rootAccess he 8 (by decide))).load 74 _ (rowAccess he hi 16 (by decide)))
    have h := (((h.skip 70).load 66 _ (rootAccess he 0 (by decide))).load 62 _ (rowAccess he hi 8 (by decide)))
    have h := (((h.skip 58).load 54 _ (selAccess he 24 (by decide))).load 50 _ (rowAccess he hi 56 (by decide)))
    have h := (((h.skip 46).load 42 _ (selAccess he 16 (by decide))).load 38 _ (rowAccess he hi 48 (by decide)))
    have h := (((h.skip 34).load 30 _ (selAccess he 8 (by decide))).load 26 _ (rowAccess he hi 40 (by decide)))
    have h := (((h.skip 22).load 18 _ (selAccess he 0 (by decide))).load 14 _ (rowAccess he hi 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 94).load 90 _ (rootAccess he 16 (by decide))).load 86 _ (rowAccess he hi 24 (by decide)))
    have h := (((h.skip 82).load 78 _ (rootAccess he 8 (by decide))).load 74 _ (rowAccess he hi 16 (by decide)))
    have h := (((h.skip 70).load 66 _ (rootAccess he 0 (by decide))).load 62 _ (rowAccess he hi 8 (by decide)))
    have h := (((h.skip 58).load 54 _ (selAccess he 24 (by decide))).load 50 _ (rowAccess he hi 56 (by decide)))
    have h := (((h.skip 46).load 42 _ (selAccess he 16 (by decide))).load 38 _ (rowAccess he hi 48 (by decide)))
    have h := (((h.skip 34).load 30 _ (selAccess he 8 (by decide))).load 26 _ (rowAccess he hi 40 (by decide)))
    have h := (((h.skip 22).load 18 _ (selAccess he 0 (by decide))).load 14 _ (rowAccess he hi 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 82).load 78 _ (rootAccess he 8 (by decide))).load 74 _ (rowAccess he hi 16 (by decide)))
    have h := (((h.skip 70).load 66 _ (rootAccess he 0 (by decide))).load 62 _ (rowAccess he hi 8 (by decide)))
    have h := (((h.skip 58).load 54 _ (selAccess he 24 (by decide))).load 50 _ (rowAccess he hi 56 (by decide)))
    have h := (((h.skip 46).load 42 _ (selAccess he 16 (by decide))).load 38 _ (rowAccess he hi 48 (by decide)))
    have h := (((h.skip 34).load 30 _ (selAccess he 8 (by decide))).load 26 _ (rowAccess he hi 40 (by decide)))
    have h := (((h.skip 22).load 18 _ (selAccess he 0 (by decide))).load 14 _ (rowAccess he hi 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 70).load 66 _ (rootAccess he 0 (by decide))).load 62 _ (rowAccess he hi 8 (by decide)))
    have h := (((h.skip 58).load 54 _ (selAccess he 24 (by decide))).load 50 _ (rowAccess he hi 56 (by decide)))
    have h := (((h.skip 46).load 42 _ (selAccess he 16 (by decide))).load 38 _ (rowAccess he hi 48 (by decide)))
    have h := (((h.skip 34).load 30 _ (selAccess he 8 (by decide))).load 26 _ (rowAccess he hi 40 (by decide)))
    have h := (((h.skip 22).load 18 _ (selAccess he 0 (by decide))).load 14 _ (rowAccess he hi 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 58).load 54 _ (selAccess he 24 (by decide))).load 50 _ (rowAccess he hi 56 (by decide)))
    have h := (((h.skip 46).load 42 _ (selAccess he 16 (by decide))).load 38 _ (rowAccess he hi 48 (by decide)))
    have h := (((h.skip 34).load 30 _ (selAccess he 8 (by decide))).load 26 _ (rowAccess he hi 40 (by decide)))
    have h := (((h.skip 22).load 18 _ (selAccess he 0 (by decide))).load 14 _ (rowAccess he hi 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 46).load 42 _ (selAccess he 16 (by decide))).load 38 _ (rowAccess he hi 48 (by decide)))
    have h := (((h.skip 34).load 30 _ (selAccess he 8 (by decide))).load 26 _ (rowAccess he hi 40 (by decide)))
    have h := (((h.skip 22).load 18 _ (selAccess he 0 (by decide))).load 14 _ (rowAccess he hi 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 34).load 30 _ (selAccess he 8 (by decide))).load 26 _ (rowAccess he hi 40 (by decide)))
    have h := (((h.skip 22).load 18 _ (selAccess he 0 (by decide))).load 14 _ (rowAccess he hi 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 22).load 18 _ (selAccess he 0 (by decide))).load 14 _ (rowAccess he hi 0 (by decide)))
    exact h.extendFuel (by omega)

end Lantern.Proofs.RISCV64.SeenSuperset
