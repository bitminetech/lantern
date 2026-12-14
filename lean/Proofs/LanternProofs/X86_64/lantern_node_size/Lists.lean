import LanternProofs.X86_64.lantern_node_size.Variable

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure ListPhase (field : Field) (off : Nat) where
  loadAt : instrAt off = some (load .rax field.offset 4)
  padAt : instrAt (off + 4) = some (imm .add .rax 31)
  guardAt : instrAt (off + 8) = some (guarded (off + 8) 2)
  maskAt : instrAt (off + 10) = some (imm .and .rax (-8))
  sumAt : instrAt (off + 14) = some (binary .add .r8 .rax)
  sumGuardAt : instrAt (off + 17) = some (guarded (off + 17) 2)
  fits : off + 19 ≤ 502

theorem outboundList : ListPhase .p2pOut 385 := by constructor <;> decide
theorem engineList : ListPhase .engineBytes 404 := by constructor <;> decide

def listTrace (e : Env) (field : Field) (off : Nat) : List (Val × Instr) :=
  [(e.base + addr off, load .rax field.offset 4),
   (e.base + addr (off + 4), imm .add .rax 31),
   (e.base + addr (off + 8), guarded (off + 8) 2)]

def listTail (e : Env) (off : Nat) : List (Val × Instr) :=
  [(e.base + addr (off + 10), imm .and .rax (-8))] ++ accumulationTrace e (off + 14) 2

theorem addRegisterCarry {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR) (amount : Val)
    (hdst : dst = .rax ∨ dst = .rcx ∨ dst = .r8)
    (hin : instrAt off = some (imm .add dst amount)) (hsize : off + 4 ≤ 508) :
    Cc.eval .b (addToRegister ha p dst amount hdst hin hsize).state.flags =
      (Flags.add .q (p.state.regs.get dst) amount p.state.flags).cf := rfl

theorem checkedList {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {field : Field} {off : Nat} (phase : ListPhase field off)
    {tr acs} (p : Point e off tr acs) (total : Nat) (ht : total < 2^64)
    (hsum : p.state.regs.get .r8 = addr total) :
    let capacity := n (decodeRoom m a.room) field
    let amount := listBytes capacity
    let early := tr ++ listTrace e field off
    let full := early ++ listTail e off
    let reads := acs ++ [readField a field]
    CheckOutcome (capacity + listFixed + 7 < 2^64)
      (if total + amount < 2^64 then
        ∃ q : Point e (off + 19) full reads, q.state.regs.get .r8 = addr (total + amount)
       else Nonempty (Point e failureOffset full reads))
      (Nonempty (Point e failureOffset early reads)) := by
  constructor
  let capacity := n (decodeRoom m a.room) field
  have hc : capacity < 2^64 := (decodeRoom m a.room field).toNat_lt
  have hb := phase.fits
  have b0 : off + 4 ≤ 508 := by omega
  have b1 : off + 4 + 4 ≤ 508 := by omega
  have b2 : off + 8 + 2 ≤ 508 := by omega
  have b3 : off + 8 + 2 + 4 ≤ 508 := by omega
  let p1 := loadRoom ha he p .rax field 4 (by decide) phase.loadAt b0
  let p2 := addToRegister ha p1 .rax 31 (by decide) phase.padAt b1
  have input : p1.state.regs.get .rax = addr capacity := rfl
  have pad : p2.state.regs.get .rax = addr (capacity + listFixed + 7) := by
    rw [addRegisterValue ha p1 .rax 31 (by decide) phase.padAt b1, input]
    change addr capacity + addr 31 = _
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  have guard : Cc.eval .b p2.state.flags = decide (2^64 ≤ capacity + listFixed + 7) := by
    rw [addRegisterCarry ha p1 .rax 31 (by decide) phase.padAt b1, input, Nat.add_assoc]
    exact carryAdd hc (by decide : 31 < 2^64) _
  have subtotal : p2.state.regs.get .r8 = addr total :=
    (addRegisterKeeps ha p1 .rax 31 (by decide) phase.padAt b1 .r8 (by decide)).trans
      ((sizedLoadKeeps ha he p .rax field 4 (by decide) phase.loadAt b0 .r8 (by decide)).trans hsum)
  let delta := failureOffset - (off + 8 + 2)
  have hd : off + 8 + 2 + delta = failureOffset := by
    change off + 8 + 2 + (502 - (off + 8 + 2)) = 502
    omega
  split
  · rename_i ok
    have stay := guard.trans (decide_eq_false (Nat.not_le_of_gt ok))
    let p3 := jumpToFailure ha p2 .b delta 2 false phase.guardAt b2 hd stay
    have same := jumpValues ha p2 .b delta 2 false phase.guardAt b2 hd stay
    let p4 := alignRegister ha p3 .rax (by decide) phase.maskAt b3
    have hp3 : p3.state.regs.get .rax = addr (capacity + listFixed + 7) :=
      (congrArg (Regs.get · .rax) same).trans pad
    have hmask : addr (capacity + listFixed + 7) &&& (-8#64) = addr (listBytes capacity) := by
      rw [Nat.add_comm capacity listFixed]
      have ok' : listFixed + capacity + 7 < 2^64 := by rwa [Nat.add_comm listFixed capacity]
      exact alignMask _ ok'
    have hvalue : p4.state.regs.get .rax = addr (listBytes capacity) :=
      (alignRegisterValue ha p3 .rax (by decide) phase.maskAt b3).trans
        (congrArg (· &&& (-8#64)) hp3 |>.trans hmask)
    have htotal : p4.state.regs.get .r8 = addr total :=
      (alignRegisterKeeps ha p3 .rax (by decide) phase.maskAt b3 .r8 (by decide)).trans
        ((congrArg (Regs.get · .r8) same).trans subtotal)
    have hfit : listBytes capacity < 2^64 := by
      apply (rounded_fits _).2
      rwa [Nat.add_comm listFixed capacity]
    have next := checkedAccumulate ha p4 phase.sumAt phase.sumGuardAt hb total (listBytes capacity)
      ht hfit htotal hvalue
    split at next
    · rename_i sumOK
      split
      case isTrue =>
        obtain ⟨q, h⟩ := next
        refine ⟨⟨q.state, ?_, q.pc, q.frame⟩, h⟩
        simpa only [listTrace, listTail, readField, List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append, Bool.false_eq_true, ite_false] using q.walked
      case isFalse => rename_i badSum; exact (badSum sumOK).elim
    · rename_i sumBad
      split
      case isTrue => rename_i goodSum; exact (sumBad goodSum).elim
      case isFalse =>
        obtain ⟨q⟩ := next
        refine ⟨⟨q.state, ?_, q.pc, q.frame⟩⟩
        simpa only [listTrace, listTail, readField, List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append, Bool.false_eq_true, ite_false] using q.walked
  · rename_i bad
    have take := guard.trans (decide_eq_true (Nat.le_of_not_gt bad))
    let q := jumpToFailure ha p2 .b delta 2 true phase.guardAt b2 hd take
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩⟩
    simpa only [listTrace, readField, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q.walked

end Lantern.Proofs.X86_64.lantern_node_size
