import LanternProofs.RISCV64.SeenAddBits.Loop

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenAddBits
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

theorem Safe.emit (h : Safe e a l fuel) (i p : Nat) (ok : Writable a (addr p)) :
    Safe e a (wb e i p :: l) (fuel+1) := by
  apply h.add i [⟨true,addr p,1⟩]; intro x hx; rw [List.mem_singleton.mp hx]
  intro j hj
  have : j = 0 := by change j < 1 at hj; omega
  subst j
  change Writable a (addr p + addr 0)
  rw [show addr 0 = 0#64 by rfl,BitVec.add_zero];exact ok


theorem countAccess (he : Entry m a) : Access a true (addr (a.seen+32)) :=
  fun _ hi => he.counterByte (by rw [← BitVec.ofNat_add];exact inRange he.counterFit hi)

theorem wordAccess (he : Entry m a) (j : Nat) (hj : j+8 ≤ 320) :
    Access a true (addr (dest m a+j)) :=
  fun _ hi => he.destByte hj (by rw [← BitVec.ofNat_add];exact inRange (he.destWord hj) hi)

theorem sourceAccess (he : Entry m a) (j : Nat) (al : j%8=0) (hj : j+8 ≤ 64) :
    Access a false (addr (source a j)) := by
  intro k hk
  change Readable a _
  have hw : Within (source a j) 8 (addr (source a j) + addr k) := by
    rw [← BitVec.ofNat_add];exact inRange (he.sourceInfo al hj).1 hk
  unfold source at *
  by_cases h : j = 0
  · right;left;simp only [ite_eq_left h] at *;unfold Within at *;omega
  by_cases lt : j < 40
  · right;right;left;simp only [ite_eq_right h,ite_eq_left lt] at *;unfold Within at *;omega
  · right;left;simp only [ite_eq_right h,ite_eq_right lt] at *;unfold Within at *;omega

end Lantern.Proofs.RISCV64.SeenAddBits
