import LanternProofs.RISCV64.AppLineIp4.Execute

noncomputable section

namespace Lantern.Proofs.RISCV64.AppLineIp4

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 110000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i n k : Nat} {bs : List Byte}

def Allowed (a : Args) (x : DataAccess) : Prop :=
  ∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j)

structure Safe (e : Env) (a : Args) (l : Trail) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    Allowed a x
  steps : l.length ≤ fuel

theorem Safe.add {e : Env} {a : Args} {l : Trail} {fuel : Nat}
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

theorem Safe.skip {e : Env} {a : Args} {l : Trail} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)

theorem Safe.extendFuel {e : Env} {a : Args} {l : Trail} {fuel b : Nat}
    (h : Safe e a l fuel) (le : fuel ≤ b) : Safe e a l b :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩



theorem Safe.load {l : Trail} {fuel : Nat} (h : Safe e a l fuel) (j : Nat)
    (he : Entry m a) : Safe e a (⟨pcAt e j,e.cpu.reg 2,[⟨false,addr a.line,8⟩],none⟩ :: l) (fuel+1) := by
  apply h.add
  intro x hx
  rw [List.mem_singleton.mp hx]
  intro q hj
  exact .inr (cwWithin he.lineFit (by decide : 0+8 ≤ 520) hj)

theorem Safe.readIp {l : Trail} {fuel : Nat} (h : Safe e a l fuel) (j : Nat)
    (he : Entry m a) (lt : i < 4) : Safe e a (⟨pcAt e j,e.cpu.reg 2,[⟨false,addr (a.value + i),1⟩],none⟩ :: l) (fuel+1) := by
  apply h.add
  intro x hx
  rw [List.mem_singleton.mp hx]
  intro q hj
  change q < 1 at hj
  rw [show q = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
  exact .inl (inRange he.valueFit (by omega))

theorem Safe.writeChar {l : Trail} {fuel : Nat} (h : Safe e a l fuel) (j : Nat)
    (he : Entry m a) (more : n < count a) : Safe e a (⟨pcAt e j,e.cpu.reg 2,[⟨true,addr (dst a+n),1⟩],none⟩ :: l) (fuel+1) := by
  apply h.add
  intro x hx
  rw [List.mem_singleton.mp hx]
  intro q hj
  change q < 1 at hj
  rw [show q = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
  exact .inr (inRange (by have := bounds he;omega) more)

theorem lastSafe (he : Entry m a) : Safe e a (lastLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,Nat.le_refl _⟩
  apply (((nil).skip 112).skip 108).add
  intro x hx
  rw [List.mem_singleton.mp hx]
  intro q hq
  exact .inl (cwWithin (by have := bounds he;unfold Fits;omega : Fits a.line 8) (by decide : 0+8 ≤ 8) hq)

theorem divSafe {tail : Trail} {fuel : Nat} (h : Safe e a tail fuel) (k : Nat) :
    Safe e a (divLog e k tail) (fuel+8*k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [divLog]
    exact (((((((((ih).skip 72).skip 68).skip 64).skip 60).skip 56).skip 52).skip 48).skip 44).extendFuel (by omega)

theorem sendSafe (he : Entry m a) {tail : Trail} {fuel : Nat} (h : Safe e a tail fuel)
    (hf : 3 ≤ fuel) (n k : Nat) (le : n+k ≤ (text a).length) :
    Safe e a (sendLog e a n k tail) (fuel+2+7*k) := by
  induction k generalizing n with
  | zero =>
    rw [sendLog]
    exact ((h).skip 100).extendFuel (by omega)
  | succ k ih =>
    rw [sendLog]
    split
    · rename_i room
      have more : n < count a := by unfold count;omega
      have rest := ih (n+1) (by omega)
      exact (((((((rest).skip 96).skip 92).skip 88).writeChar 84 he more).skip 80).skip 76).extendFuel (by omega)
    · have done : Safe e a (lastLog e a) 3 := lastSafe he
      exact ((done).skip 76).extendFuel (by omega)

theorem beginSafe (he : Entry m a) {tail : Trail} {fuel : Nat} (h : Safe e a tail fuel)
    (lt : i < 4) : Safe e a (beginLog e a i tail) (fuel+7) := by
  unfold beginLog
  split
  · exact ((((((h).skip 36).skip 32).skip 28).readIp 24 he lt).skip 20).extendFuel (by omega)
  · exact (((((((h).skip 40).skip 36).skip 32).skip 28).readIp 24 he lt).skip 20).extendFuel (by omega)

theorem groupSafe (he : Entry m a) (k i n : Nat) (eq : i+k = 4)
    (le : n+(render a.ip i k).length ≤ (text a).length) :
    Safe e a (groupLog e a i n k) (3+61*k) := by
  induction k generalizing i n with
  | zero => exact lastSafe he
  | succ k ih =>
    rw [render,List.length_append] at le
    rw [groupLog]
    have good := groupInfo a.ip i
    have len := width a.ip[i]!.toNat a.ip[i]!.isLt
    have rest := ih (i+1) (n+(part a.ip i).length) (by omega) (by omega)
    have bytes := sendSafe he rest (by omega) n (part a.ip i).length (by omega)
    have parts := divSafe bytes (digits a.ip[i]!.toNat).length
    exact (beginSafe he parts (i := i) (by omega)).extendFuel (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (trace e a) (stepBound m a) := by
  have h := groupSafe (e := e) he 4 0 0 rfl (by rw [Nat.zero_add];exact Nat.le_refl _)
  exact ((((((h).skip 16).skip 12).skip 8).skip 4).load 0 he).extendFuel (by unfold stepBound;decide)

end Lantern.Proofs.RISCV64.AppLineIp4
