import LanternProofs.RISCV64.SeenAddKey.Loop

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddKey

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
  ∀ j : Nat, j < 8 → if w then Writable .add a (p + addr j) else Readable a (p + addr j)
def Allowed (a : Args) (x : DataAccess) : Prop :=
  ∀ j : Nat, j < x.bytes → if x.write then Writable .add a (x.address + addr j) else Readable a (x.address + addr j)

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



theorem keyAccess (he : Entry .add m a) (j : Nat) (hj : j+8 ≤ 32) :
    Access a false (addr (a.key+j)) :=
  fun _ hi => .inr (cwWithin he.keyFit hj hi)

theorem headerAccess (he : Entry .add m a) (j : Nat) (hj : j+8 ≤ 112) :
    Access a false (addr (a.seen+j)) := by
  have hf := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at hf
  exact fun _ hi => he.header hj (by rw [← BitVec.ofNat_add]; exact inRange (by unfold Fits;omega : Fits (a.seen+j) 8) hi)

variable {l : List Event} {fuel : Nat}

theorem probeSafe (he : Entry .add m a) (h : Lantern.Reference.Address)
    (ok : Safe e a l fuel) :
    Safe e a (probeLog e m a h ++ l) (fuel+5) := by
  have rd : Allowed a ⟨false,addr (cell m a h),4⟩ :=
    fun j hj => he.cellByte (h := h) (by rw [← BitVec.ofNat_add];exact inRange (he.cellFit h) hj)
  have st := (ok.skip 66).add 62 [⟨false,addr (cell m a h),4⟩]
    (fun x hx => by rw [List.mem_singleton.mp hx];exact rd)
  exact ((st.skip 60).skip 56).skip 52


theorem appendSafe (e : Env) (he : Entry .add m a) (h : Lantern.Reference.Address) :
    Safe e a (appendLog e m a h) 18 := by
  have row (j) (le : j+8 ≤ 32) : Access a true (addr (dest m a+j)) :=
    fun _ hj => he.destByte le (by rw [← BitVec.ofNat_add];exact inRange (he.destWord le) hj)
  have count : Access a true (addr (a.seen+16)) :=
    fun _ hj => he.counterByte (by rw [← BitVec.ofNat_add];exact inRange he.counterFit hj)
  have index : Allowed a ⟨true,addr (cell m a h),4⟩ :=
    fun _ hj => he.indexByte (h := h) (by rw [← BitVec.ofNat_add];exact inRange (he.cellFit h) hj)
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have st := ((nil.skip 132).skip 130).add 126 [⟨true,addr (cell m a h),4⟩]
    (fun x hx => by rw [List.mem_singleton.mp hx];exact index)
  have st := (st.store 122 _ count).skip 120
  have st := (st.store 116 _ (row 24 (by decide))).load 112 _ (keyAccess he 24 (by decide))
  have st := (st.store 108 _ (row 16 (by decide))).load 104 _ (keyAccess he 16 (by decide))
  have st := (st.store 100 _ (row 8 (by decide))).load 96 _ (keyAccess he 8 (by decide))
  have st := (st.store 92 _ (row 0 (by decide))).load 88 _ (keyAccess he 0 (by decide))
  have st := (((st.skip 86).skip 82).skip 80)
  have st := st.load 78 _ (headerAccess he 8 (by decide))
  exact st.load 74 _ (headerAccess he 16 (by decide))

theorem loopSafe (e : Env) (he : Entry .add m a) (h : Lantern.Reference.Address) (n : Nat) :
    Safe e a (loopLog e m a h n) (24*(n+1)) := by
  induction n generalizing h with
  | zero => exact (probeSafe he h (appendSafe e he h)).extendFuel (by decide)
  | succ n ih =>
    exact (probeSafe he h (((ih _).skip 72).skip 70)).extendFuel (by omega)

theorem safety (e : Env) (he : Entry .add m a) (lt : n < slots m a) :
    Safe e a (footprint e m a n) (stepBound m a) := by
  have h := loopSafe e he (start m a) n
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

end Lantern.Proofs.RISCV64.SeenAddKey
