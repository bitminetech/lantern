import LanternProofs.X86_64.SeenAddBits.Loop

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j))




structure Safe (e : Env) (a : Args) (l : Log) (acc : List DataAccess) (fuel : Nat) : Prop where
  accesses : ∀ x ∈ acc, Allowed e a x
  steps : l.length ≤ fuel

def ins (i : Nat) : Instr :=
  match i with
  | 0 => op0
  | 4 => op4
  | 8 => op8
  | 11 => op11
  | 18 => op18
  | 21 => op21
  | 24 => op24
  | 28 => op28
  | 31 => op31
  | 34 => op34
  | 37 => op37
  | 41 => op41
  | 45 => op45
  | 49 => op49
  | 53 => op53
  | 57 => op57
  | 61 => op61
  | 65 => op65
  | 69 => op69
  | 73 => op73
  | 77 => op77
  | 81 => op81
  | 85 => op85
  | 89 => op89
  | 93 => op93
  | 97 => op97
  | 100 => op100
  | 102 => op102
  | 105 => op105
  | 107 => op107
  | 112 => op112
  | 117 => op117
  | 120 => op120
  | 127 => op127
  | 129 => op129
  | 131 => op131
  | _ => returnInstr

variable {l : Log} {acc : List DataAccess} {fuel : Nat}

theorem Safe.extendFuel (h : Safe e a l acc fuel) {b} (le : fuel ≤ b) : Safe e a l acc b :=
  ⟨h.accesses,Nat.le_trans h.steps le⟩

theorem Safe.skip (h : Safe e a l acc fuel) (i : Nat) :
    Safe e a ((e.base+addr i,ins i)::l) acc (fuel+1) :=
  ⟨h.accesses,Nat.succ_le_succ h.steps⟩

theorem Safe.take (h : Safe e a l acc fuel) (i : Nat) (x : DataAccess) (hx : Allowed e a x) :
    Safe e a ((e.base+addr i,ins i)::l) (x::acc) (fuel+1) := by
  refine ⟨?_,Nat.succ_le_succ h.steps⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl|g
  · exact hx
  exact h.accesses q g

def Access (a : Args) (w : Bool) (p : Lantern.Reference.Address) :=
  ∀ j : Nat, j < 8 → if w then Writable a (p + addr j) else Readable a (p + addr j)

theorem Safe.load (h : Safe e a l acc fuel) (i p : Nat) (ok : Access a false (addr p)) :
    Safe e a ((e.base+addr i,ins i)::l) (⟨false,addr p,8⟩::acc) (fuel+1) :=
  h.take i _ (.inr ok)

theorem Safe.store (h : Safe e a l acc fuel) (i p : Nat) (ok : Access a true (addr p)) :
    Safe e a ((e.base+addr i,ins i)::l) (⟨true,addr p,8⟩::acc) (fuel+1) :=
  h.take i _ (.inr ok)

theorem Safe.octet (h : Safe e a l acc fuel) (i p : Nat) (ok : Readable a (addr p)) :
    Safe e a ((e.base+addr i,ins i)::l) (⟨false,addr p,1⟩::acc) (fuel+1) := by
  apply h.take;right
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

theorem Safe.emit (h : Safe e a l acc fuel) (i p : Nat) (ok : Writable a (addr p)) :
    Safe e a ((e.base+addr i,ins i)::l) (⟨true,addr p,1⟩::acc) (fuel+1) := by
  apply h.take;right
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

end Lantern.X86_64.SeenAddBits
