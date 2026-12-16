import LanternProofs.X86_64.AppLineIp4.Execute

namespace Lantern.X86_64.AppLineIp4

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppLineIp4 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : Cpu} {i n k : Nat} {bs : List Byte}

def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j))

structure Safe (e : Env) (a : Args) (l : Trail) (fuel : Nat) : Prop where
  accesses : ∀ x ∈ l.2, Allowed e a x
  steps : l.1.length ≤ fuel

theorem Safe.add {l : Trail} {fuel : Nat} (h : Safe e a l fuel) (i : Nat) (op : Instr)
    (xs : List DataAccess) (ok : ∀ x ∈ xs, Allowed e a x) :
    Safe e a (cons e i op xs l) (fuel+1) :=
  ⟨fun x hx => (List.mem_append.mp hx).elim (ok x) (h.accesses x),Nat.succ_le_succ h.steps⟩

theorem Safe.skip {l : Trail} {fuel : Nat} (h : Safe e a l fuel) (i : Nat) (op : Instr) :
    Safe e a (cons e i op [] l) (fuel+1) := h.add i op [] (by simp)

theorem Safe.extendFuel {l : Trail} {fuel b : Nat} (h : Safe e a l fuel) (le : fuel ≤ b) : Safe e a l b :=
  ⟨h.accesses,Nat.le_trans h.steps le⟩

theorem Safe.load {l : Trail} {fuel : Nat} (h : Safe e a l fuel) (j : Nat) (op : Instr)
    (he : Entry m a) : Safe e a (cons e j op [⟨false,addr a.line,8⟩] l) (fuel+1) := by
  apply h.add
  intro x hx
  rw [List.mem_singleton.mp hx]
  right
  intro q hj
  exact .inr (cwWithin he.lineFit (by decide : 0+8 ≤ 520) hj)

theorem Safe.readIp {l : Trail} {fuel : Nat} (h : Safe e a l fuel) (j : Nat) (op : Instr)
    (he : Entry m a) (lt : i < 4) : Safe e a (cons e j op [⟨false,addr (a.value + i),1⟩] l) (fuel+1) := by
  apply h.add
  intro x hx
  rw [List.mem_singleton.mp hx]
  right
  intro q hj
  change q < 1 at hj
  rw [show q = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
  exact .inl (inRange he.valueFit (by omega))

theorem Safe.writeChar {l : Trail} {fuel : Nat} (h : Safe e a l fuel) (j : Nat) (op : Instr)
    (he : Entry m a) (more : n < count a) : Safe e a (cons e j op [⟨true,addr (dst a+n),1⟩] l) (fuel+1) := by
  apply h.add
  intro x hx
  rw [List.mem_singleton.mp hx]
  right
  intro q hj
  change q < 1 at hj
  rw [show q = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
  exact .inr (inRange (by have := bounds he;omega) more)

theorem lastSafe (he : Entry m a) : Safe e a (lastLog e a) 3 := by
  have ok : Safe e a (exitPath e 98,returnData e) 2 :=
    ⟨fun x hx => .inl (List.mem_singleton.mp hx),Nat.le_refl _⟩
  apply ok.add
  intro x hx
  rw [List.mem_singleton.mp hx]
  right
  intro q hq
  exact .inl (cwWithin (by have := bounds he;unfold Fits;omega : Fits a.line 8) (by decide : 0+8 ≤ 8) hq)

theorem divSafe {tail : Trail} {fuel : Nat} (h : Safe e a tail fuel) (k : Nat) :
    Safe e a (divLog e k tail) (fuel+8*k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [divLog]
    exact ((((((((ih).skip 60 i60).skip 57 i57).skip 54 i54).skip 50 i50).skip 46 i46).skip 43 i43).skip 41 i41).extendFuel (by omega)

theorem sendSafe (he : Entry m a) {tail : Trail} {fuel : Nat} (h : Safe e a tail fuel)
    (hf : 3 ≤ fuel) (n k : Nat) (le : n+k ≤ (text a).length) :
    Safe e a (sendLog e a n k tail) (fuel+2+7*k) := by
  induction k generalizing n with
  | zero =>
    rw [sendLog]
    exact (((h).skip 93 i93).skip 89 i89).extendFuel (by omega)
  | succ k ih =>
    rw [sendLog]
    split
    · rename_i room
      have more : n < count a := by unfold count;omega
      have rest := ih (n+1) (by omega)
      exact ((((((((rest).skip 87 i87).skip 84 i84).skip 80 i80).skip 76 i76).writeChar 71 i71 he more).skip 69 i69).skip 62 i62).extendFuel (by omega)
    · have done : Safe e a (lastLog e a) 3 := lastSafe he
      exact (((done).skip 69 i69).skip 62 i62).extendFuel (by omega)

theorem beginSafe (he : Entry m a) {tail : Trail} {fuel : Nat} (h : Safe e a tail fuel)
    (lt : i < 4) : Safe e a (beginLog e a i tail) (fuel+7) := by
  unfold beginLog
  split
  · exact ((((((h).skip 33 i33).skip 29 i29).skip 23 i23).skip 19 i19).readIp 14 i14 he lt).extendFuel (by omega)
  · exact (((((((h).skip 35 i35).skip 33 i33).skip 29 i29).skip 23 i23).skip 19 i19).readIp 14 i14 he lt).extendFuel (by omega)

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
  exact ((((h).skip 8 i8).skip 3 i3).load 0 i0 he).extendFuel (by unfold stepBound;decide)

end Lantern.X86_64.AppLineIp4
