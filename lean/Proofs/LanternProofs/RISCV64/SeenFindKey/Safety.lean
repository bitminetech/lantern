import LanternProofs.RISCV64.SeenFindKey.Loop

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenFindKey

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenProbe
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
  ∀ j : Nat, j < 8 → if w then Writable .find a (p + addr j) else Readable a (p + addr j)
def Allowed (a : Args) (x : DataAccess) : Prop :=
  ∀ j : Nat, j < x.bytes → if x.write then Writable .find a (x.address + addr j) else Readable a (x.address + addr j)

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



theorem keyAccess (he : Entry .find m a) (j : Nat) (hj : j+8 ≤ 32) :
    Access a false (addr (a.key+j)) :=
  fun _ hi => .inr (cwWithin he.keyFit hj hi)

theorem headerAccess (he : Entry .find m a) (j : Nat) (hj : j+8 ≤ 112) :
    Access a false (addr (a.seen+j)) := by
  have hf := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at hf
  exact fun _ hi => he.header hj (by rw [← BitVec.ofNat_add]; exact inRange (by unfold Fits;omega : Fits (a.seen+j) 8) hi)

attribute [local irreducible] u64At readLE in
theorem rowAccess (he : Entry .find m a) (hn : pos m a h ≠ 0) (j : Nat) (hj : j+8 ≤ 32) :
    Access a false (addr (item m a h+j)) := by
  have hf := he.geom.extentFits
  have := he.itemBounds hn
  unfold Fits at hf
  exact fun _ hi => he.itemByte hn hj (by rw [← BitVec.ofNat_add]; exact inRange (by unfold Fits;omega : Fits (item m a h+j) 8) hi)

variable {l : List Event} {fuel : Nat}

theorem probeSafe (he : Entry .find m a) (h : Lantern.Reference.Address)
    (ok : Safe e a l fuel) :
    Safe e a (probeLog e m a h ++ l) (fuel+5) := by
  have rd : Allowed a ⟨false,addr (cell m a h),4⟩ :=
    fun j hj => he.cellByte (h := h) (by rw [← BitVec.ofNat_add];exact inRange (he.cellFit h) hj)
  have st := (ok.skip 72).add 68 [⟨false,addr (cell m a h),4⟩]
    (fun x hx => by rw [List.mem_singleton.mp hx];exact rd)
  exact ((st.skip 66).skip 62).skip 58

theorem compareSafe (he : Entry .find m a) (hn : pos m a h ≠ 0) (ok : Safe e a l fuel) :
    Safe e a (compareLog e m a h ++ l) (fuel+14) := by
  unfold compareLog
  repeat' split
  · have h := ok
    have h := (h.skip 126).load 122 _ (rowAccess he hn 24 (by decide))
    have h := h.load 118 _ (keyAccess he 24 (by decide))
    have h := (h.skip 114).load 110 _ (rowAccess he hn 16 (by decide))
    have h := h.load 106 _ (keyAccess he 16 (by decide))
    have h := (h.skip 102).load 98 _ (rowAccess he hn 8 (by decide))
    have h := h.load 94 _ (keyAccess he 8 (by decide))
    have h := (h.skip 90).load 86 _ (rowAccess he hn 0 (by decide))
    have h := h.load 82 _ (keyAccess he 0 (by decide))
    exact ((h.skip 80).skip 76).extendFuel (by omega)
  · have h := ok
    have h := (h.skip 114).load 110 _ (rowAccess he hn 16 (by decide))
    have h := h.load 106 _ (keyAccess he 16 (by decide))
    have h := (h.skip 102).load 98 _ (rowAccess he hn 8 (by decide))
    have h := h.load 94 _ (keyAccess he 8 (by decide))
    have h := (h.skip 90).load 86 _ (rowAccess he hn 0 (by decide))
    have h := h.load 82 _ (keyAccess he 0 (by decide))
    exact ((h.skip 80).skip 76).extendFuel (by omega)
  · have h := ok
    have h := (h.skip 102).load 98 _ (rowAccess he hn 8 (by decide))
    have h := h.load 94 _ (keyAccess he 8 (by decide))
    have h := (h.skip 90).load 86 _ (rowAccess he hn 0 (by decide))
    have h := h.load 82 _ (keyAccess he 0 (by decide))
    exact ((h.skip 80).skip 76).extendFuel (by omega)
  · have h := ok
    have h := (h.skip 90).load 86 _ (rowAccess he hn 0 (by decide))
    have h := h.load 82 _ (keyAccess he 0 (by decide))
    exact ((h.skip 80).skip 76).extendFuel (by omega)

theorem loopSafe (e : Env) (he : Entry .find m a) {last : Lantern.Reference.Address} {ans : Nat}
    (p : Seek .find m a h n last ans) :
    Safe e a (loopLog e m a h n) (24*(n+1)) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have out : Access a true (addr a.out) :=
    fun _ hj => cwWithin (he.output rfl).1 (by decide : 0+8 ≤ 8) hj
  have store := ((nil.skip 144).skip 142).store 140 _ out
  induction p with
  | @empty h z =>
    rw [loopLog,ite_eq_left z]
    exact (probeSafe he h ((store.skip 136).skip 134)).extendFuel (by decide)
  | @found h _ hn _ =>
    rw [loopLog,ite_eq_right hn]
    exact (probeSafe he h (compareSafe he hn (store.skip 138))).extendFuel (by decide)
  | @more h n t ans hn _ _ ih =>
    rw [loopLog]
    exact (probeSafe he h (compareSafe he hn ((ih.skip 132).skip 130))).extendFuel (by omega)

theorem safety (e : Env) (he : Entry .find m a) {last : Lantern.Reference.Address} {ans : Nat}
    (p : Seek .find m a (start m a) n last ans) (lt : n < slots m a) :
    Safe e a (footprint e m a n) (stepBound m a) := by
  have h := loopSafe e he p
  have h := h.skip 56
  have h := h.skip 54
  have h := h.load 52 _ (headerAccess he 8 (by decide))
  have h := h.skip 50
  have h := h.load 48 _ (headerAccess he 80 (by decide))
  have h := h.skip 46
  have h := h.load 42 _ (headerAccess he 88 (by decide))
  have h := h.skip 38
  have h := h.skip 34
  have h := h.skip 32
  have h := h.load 30 _ (keyAccess he 8 (by decide))
  have h := h.skip 26
  have h := h.skip 24
  have h := h.load 22 _ (keyAccess he 16 (by decide))
  have h := h.skip 18
  have h := h.skip 16
  have h := h.load 14 _ (keyAccess he 24 (by decide))
  have h := h.skip 10
  have h := h.load 8 _ (keyAccess he 0 (by decide))
  have h := h.skip 4
  have h := h.skip 0
  exact h.extendFuel (by unfold stepBound;omega)

end Lantern.Proofs.RISCV64.SeenFindKey
