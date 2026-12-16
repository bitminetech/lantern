import LanternProofs.RISCV64.SeenIndex.Execution

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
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



variable {stop : Addr} {U : Index} {xs : List (Nat × Addr)}

variable {geom : Layout}

theorem headOK (he : Entry m a) (j : Nat) (hj : j+8 ≤ 112) : Access a false (addr (a.seen+j)) :=
  fun _ hk => cwWithin he.geom.extentFits (by have : 112 ≤ a.extent := he.geom.fixedFits;omega : j+8 ≤ a.extent) hk

theorem fieldOK (hv : Valid geom a) (hi : i < geom.count) (j : Nat) (hj : j+8 ≤ 32) :
    Access a false (addr (geom.row i+j)) :=
  fun _ hk => hv.rowByte hi hj (by rw [← BitVec.ofNat_add];exact inRange (hv.fieldFit hi hj) hk)

variable {evs : List Event} {fuel : Nat}

theorem Safe.cell (safe : Safe e a evs fuel) (hv : Valid geom a) (hi : i < geom.slots)
    (k : Nat) (wr : Bool) :
    Safe e a (⟨pcAt e k,e.cpu.reg 2,[⟨wr,addr (geom.cell i),4⟩],none⟩ :: evs) (fuel+1) := by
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
  | zero => exact (z.skip 8).extendFuel (by omega)
  | succ n ih =>
    have h := ih (i := i+1) (by omega)
    have hi : i < geom.slots := by omega
    have h := (((((h.skip 24).skip 22).cell hv hi 18 true).skip 16).skip 12).skip 8
    exact h.extendFuel (by omega)

theorem scanSafe (hv : Valid geom a) (h : Addr) (n : Nat) (z : Safe e a evs fuel) :
    Safe e a (scanLog e geom h n ++ evs) (fuel+8*(n+1)) := by
  induction n generalizing h with
  | zero =>
    have b := z.skip 106
    have b := (((b.cell hv (hv.slotLt h) 102 false).skip 100).skip 96).skip 92
    simp only [scanLog,List.append_assoc]
    exact b.extendFuel (by omega)
  | succ n ih =>
    have b := ((ih (geom.next h)).skip 112).skip 110
    have b := b.skip 106
    have b := (((b.cell hv (hv.slotLt h) 102 false).skip 100).skip 96).skip 92
    simp only [scanLog,List.append_assoc]
    exact b.extendFuel (by omega)

theorem fillSafe (hv : Valid geom a) (pr : Fill geom i T xs U) (z : Safe e a evs fuel) :
    Safe e a (fillLog e geom i xs ++ evs) (fuel+2+(32+8*geom.slots)*(geom.count - i)) := by
  induction pr with
  | done =>
    rw [Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    exact (z.skip 44).extendFuel (by omega)
  | @step idx tbl n h tail fin hi _ lt _ ih =>
    have b := ((ih.skip 122).skip 118).cell hv (hv.slotLt h) 114 true
    have b := scanSafe hv (geom.digest idx) n b
    have b := b.skip 88
    have b := b.skip 84
    have b := b.skip 82
    have b := b.skip 78
    have b := b.load 74 _ (fieldOK hv hi 8 (by decide))
    have b := b.skip 72
    have b := b.skip 68
    have b := b.load 64 _ (fieldOK hv hi 16 (by decide))
    have b := b.skip 62
    have b := b.skip 58
    have b := b.load 54 _ (fieldOK hv hi 24 (by decide))
    have b := b.load 50 _ (fieldOK hv hi 0 (by decide))
    have b := b.skip 48
    have b := b.skip 44

    simp only [fillLog,List.append_assoc]
    rw [show geom.count - idx = geom.count - (idx+1)+1 by omega,Nat.mul_succ]
    exact b.extendFuel (by omega)

theorem safety (e : Env) (he : Entry m a) (pr : Fill (layout m a) 0 empty xs U) :
    Safe e a (footprint e a (layout m a) xs) (stepBound m a) := by
  have z : Safe e a [] 0 := ⟨by simp,rfl,by simp,Nat.le_refl _⟩
  have b := fillSafe he.valid pr ((z.skip 126).skip 124)
  have b := b.skip 42
  have b := b.skip 38
  have b := b.skip 34
  have b := b.skip 32
  have b := b.load 30 _ (headOK he 8 (by decide))
  have b := b.load 28 _ (headOK he 16 (by decide))
  have b := b.skip 26
  have b := clearSafe he.valid (Nat.zero_add _) b
  have b := b.skip 6
  have b := b.skip 4
  have b := b.load 2 _ (headOK he 80 (by decide))
  have b := b.load 0 _ (headOK he 88 (by decide))
  simp only [footprint,List.append_assoc]
  exact b.extendFuel (by unfold stepBound;rw [Nat.sub_zero];omega)

end Lantern.Proofs.RISCV64.SeenIndex
