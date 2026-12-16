import LanternProofs.X86_64.SeenSuperset.Loop

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j))



variable {ans : Nat} {xs : List Nat}

structure Safe (e : Env) (a : Args) (l : Log) (acc : List DataAccess) (fuel : Nat) : Prop where
  accesses : ∀ x ∈ acc, Allowed e a x
  steps : l.length ≤ fuel

def ins (i : Nat) : Instr :=
  match i with
  | 0 => op0
  | 4 => op4
  | 8 => op8
  | 11 => op11
  | 14 => op14
  | 20 => op20
  | 23 => op23
  | 26 => op26
  | 28 => op28
  | 32 => op32
  | 36 => op36
  | 38 => op38
  | 42 => op42
  | 46 => op46
  | 48 => op48
  | 52 => op52
  | 56 => op56
  | 58 => op58
  | 61 => op61
  | 65 => op65
  | 67 => op67
  | 71 => op71
  | 75 => op75
  | 77 => op77
  | 81 => op81
  | 85 => op85
  | 87 => op87
  | 91 => op91
  | 95 => op95
  | 97 => op97
  | 101 => op101
  | 105 => op105
  | 109 => op109
  | 112 => op112
  | 115 => op115
  | 117 => op117
  | 123 => op123
  | 125 => op125
  | 129 => op129
  | 131 => op131
  | 134 => op134
  | 136 => op136
  | 143 => op143
  | 146 => op146
  | 151 => op151
  | 158 => op158
  | 160 => op160
  | 161 => op161
  | 168 => op168
  | 170 => op170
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
theorem compareSafe (he : Entry m a) (hi : i < count m a) (ok : Safe e a l acc fuel) :
    Safe e a (compareLog e m a i ++ l) (compareData m a i ++ acc) (fuel+24) := by
  unfold compareLog compareData
  repeat' split
  · have h := ok
    have h := (((h.skip 95).load 91 _ (rowAccess he hi 32 (by decide))).load 87 _ (rootAccess he 24 (by decide)))
    have h := (((h.skip 85).load 81 _ (rowAccess he hi 24 (by decide))).load 77 _ (rootAccess he 16 (by decide)))
    have h := (((h.skip 75).load 71 _ (rowAccess he hi 16 (by decide))).load 67 _ (rootAccess he 8 (by decide)))
    have h := (((h.skip 65).load 61 _ (rowAccess he hi 8 (by decide))).load 58 _ (rootAccess he 0 (by decide)))
    have h := (((h.skip 56).load 52 _ (rowAccess he hi 56 (by decide))).load 48 _ (selAccess he 24 (by decide)))
    have h := (((h.skip 46).load 42 _ (rowAccess he hi 48 (by decide))).load 38 _ (selAccess he 16 (by decide)))
    have h := (((h.skip 36).load 32 _ (rowAccess he hi 40 (by decide))).load 28 _ (selAccess he 8 (by decide)))
    have h := (((h.skip 26).load 23 _ (rowAccess he hi 0 (by decide))).load 20 _ (selAccess he 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 85).load 81 _ (rowAccess he hi 24 (by decide))).load 77 _ (rootAccess he 16 (by decide)))
    have h := (((h.skip 75).load 71 _ (rowAccess he hi 16 (by decide))).load 67 _ (rootAccess he 8 (by decide)))
    have h := (((h.skip 65).load 61 _ (rowAccess he hi 8 (by decide))).load 58 _ (rootAccess he 0 (by decide)))
    have h := (((h.skip 56).load 52 _ (rowAccess he hi 56 (by decide))).load 48 _ (selAccess he 24 (by decide)))
    have h := (((h.skip 46).load 42 _ (rowAccess he hi 48 (by decide))).load 38 _ (selAccess he 16 (by decide)))
    have h := (((h.skip 36).load 32 _ (rowAccess he hi 40 (by decide))).load 28 _ (selAccess he 8 (by decide)))
    have h := (((h.skip 26).load 23 _ (rowAccess he hi 0 (by decide))).load 20 _ (selAccess he 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 75).load 71 _ (rowAccess he hi 16 (by decide))).load 67 _ (rootAccess he 8 (by decide)))
    have h := (((h.skip 65).load 61 _ (rowAccess he hi 8 (by decide))).load 58 _ (rootAccess he 0 (by decide)))
    have h := (((h.skip 56).load 52 _ (rowAccess he hi 56 (by decide))).load 48 _ (selAccess he 24 (by decide)))
    have h := (((h.skip 46).load 42 _ (rowAccess he hi 48 (by decide))).load 38 _ (selAccess he 16 (by decide)))
    have h := (((h.skip 36).load 32 _ (rowAccess he hi 40 (by decide))).load 28 _ (selAccess he 8 (by decide)))
    have h := (((h.skip 26).load 23 _ (rowAccess he hi 0 (by decide))).load 20 _ (selAccess he 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 65).load 61 _ (rowAccess he hi 8 (by decide))).load 58 _ (rootAccess he 0 (by decide)))
    have h := (((h.skip 56).load 52 _ (rowAccess he hi 56 (by decide))).load 48 _ (selAccess he 24 (by decide)))
    have h := (((h.skip 46).load 42 _ (rowAccess he hi 48 (by decide))).load 38 _ (selAccess he 16 (by decide)))
    have h := (((h.skip 36).load 32 _ (rowAccess he hi 40 (by decide))).load 28 _ (selAccess he 8 (by decide)))
    have h := (((h.skip 26).load 23 _ (rowAccess he hi 0 (by decide))).load 20 _ (selAccess he 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 56).load 52 _ (rowAccess he hi 56 (by decide))).load 48 _ (selAccess he 24 (by decide)))
    have h := (((h.skip 46).load 42 _ (rowAccess he hi 48 (by decide))).load 38 _ (selAccess he 16 (by decide)))
    have h := (((h.skip 36).load 32 _ (rowAccess he hi 40 (by decide))).load 28 _ (selAccess he 8 (by decide)))
    have h := (((h.skip 26).load 23 _ (rowAccess he hi 0 (by decide))).load 20 _ (selAccess he 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 46).load 42 _ (rowAccess he hi 48 (by decide))).load 38 _ (selAccess he 16 (by decide)))
    have h := (((h.skip 36).load 32 _ (rowAccess he hi 40 (by decide))).load 28 _ (selAccess he 8 (by decide)))
    have h := (((h.skip 26).load 23 _ (rowAccess he hi 0 (by decide))).load 20 _ (selAccess he 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 36).load 32 _ (rowAccess he hi 40 (by decide))).load 28 _ (selAccess he 8 (by decide)))
    have h := (((h.skip 26).load 23 _ (rowAccess he hi 0 (by decide))).load 20 _ (selAccess he 0 (by decide)))
    exact h.extendFuel (by omega)
  · have h := ok
    have h := (((h.skip 26).load 23 _ (rowAccess he hi 0 (by decide))).load 20 _ (selAccess he 0 (by decide)))
    exact h.extendFuel (by omega)

end Lantern.X86_64.SeenSuperset
