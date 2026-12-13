import LanternProofs.X86_64.lantern_node_size.Widths

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure VariablePhase (count : Field) (extra start len : Nat) where
  addAt : instrAt start = some (imm .add .rcx (addr extra))
  maskAt : instrAt (start + 4) = some (imm .and .rcx (-8))
  readAt : instrAt (start + 8) = some (load .rax count.offset len)
  mulAt : instrAt (start + 8 + len) = some mulInst
  guardAt : instrAt (start + 8 + len + 3) = some (guarded (start + 8 + len + 3) 6)
  bound : start + 8 + len + 3 + 6 ≤ 502
  extraPositive : 7 ≤ extra
  extraSmall : extra ≤ 95

theorem variableStreams : VariablePhase .streams 95 17 4 := by constructor <;> decide

theorem variableResponses : VariablePhase .responses 39 61 7 := by constructor <;> decide

def variableTrace (e : Env) (field : Field) (extra start len : Nat) : List (Val × Instr) :=
  [(e.base + addr start, imm .add .rcx (addr extra)),
   (e.base + addr (start + 4), imm .and .rcx (-8)),
   (e.base + addr (start + 8), load .rax field.offset len),
   (e.base + addr (start + 8 + len), mulInst),
   (e.base + addr (start + 8 + len + 3), guarded (start + 8 + len + 3) 6)]

theorem addRegisterValue {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR) (amount : Val)
    (hdst : dst = .rax ∨ dst = .rcx ∨ dst = .r8)
    (hin : instrAt off = some (imm .add dst amount)) (hsize : off + 4 ≤ 508) :
    (addToRegister ha p dst amount hdst hin hsize).state.regs.get dst = p.state.regs.get dst + amount :=
  Regs.get_set_same _ _ _

theorem addRegisterKeeps {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR) (amount : Val)
    (hdst : dst = .rax ∨ dst = .rcx ∨ dst = .r8)
    (hin : instrAt off = some (imm .add dst amount)) (hsize : off + 4 ≤ 508)
    (g : GPR) (hne : dst ≠ g) :
    (addToRegister ha p dst amount hdst hin hsize).state.regs.get g = p.state.regs.get g :=
  Regs.get_set_ne _ _ _ _ hne

theorem alignRegisterValue {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR) (hdst : dst = .rax ∨ dst = .rcx)
    (hin : instrAt off = some (imm .and dst (-8))) (hsize : off + 4 ≤ 508) :
    (alignRegister ha p dst hdst hin hsize).state.regs.get dst =
      p.state.regs.get dst &&& (-8#64) :=
  Regs.get_set_same _ _ _

theorem alignRegisterKeeps {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR) (hdst : dst = .rax ∨ dst = .rcx)
    (hin : instrAt off = some (imm .and dst (-8))) (hsize : off + 4 ≤ 508)
    (g : GPR) (hne : dst ≠ g) :
    (alignRegister ha p dst hdst hin hsize).state.regs.get g = p.state.regs.get g :=
  Regs.get_set_ne _ _ _ _ hne

theorem checkedVariable {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {field : Field} {extra off len : Nat} (phase : VariablePhase field extra off len)
    {tr acs} (p : Point e off tr acs) (width : Nat) (hw : width < rawBytesLimit)
    (harg : p.state.regs.get .rcx = addr width) :
    let amount := n (decodeRoom m a.room) field * roundUp8 (width + (extra - 7))
    let trace := tr ++ variableTrace e field extra off len
    let read := acs ++ [readField a field]
    if amount < 2^64 then
      ∃ q : Point e (off + 8 + len + 3 + 6) trace read,
        q.state.regs.get .rax = addr amount ∧ q.state.regs.get .r8 = p.state.regs.get .r8
    else Nonempty (Point e failureOffset trace read) := by
  let count := n (decodeRoom m a.room) field
  let stride := roundUp8 (width + (extra - 7))
  have hpositive := phase.extraPositive
  have hsmall := phase.extraSmall
  have hbound := phase.bound
  change width < 2^32 at hw
  have halign : width + (extra - 7) + 7 < 2^64 := by omega
  have hstride : stride < 2^64 := (rounded_fits _).2 halign
  have hc : count < 2^64 := (decodeRoom m a.room field).toNat_lt
  have b0 : off + 4 ≤ 508 := by omega
  have b1 : off + 4 + 4 ≤ 508 := by omega
  have b2 : off + 8 + len ≤ 508 := by omega
  have b3 : off + 8 + len + 3 ≤ 508 := by omega
  have b4 : off + 8 + len + 3 + 6 ≤ 508 := by omega
  let q1 := addToRegister ha p .rcx (addr extra) (by decide) phase.addAt b0
  let q2 := alignRegister ha q1 .rcx (by decide) phase.maskAt b1
  let q3 := loadRoom ha he q2 .rax field len (by decide) phase.readAt b2
  let q4 := multiply ha q3 phase.mulAt b3
  have hq1 : q1.state.regs.get .rcx = addr (width + extra) := by
    rw [addRegisterValue ha p .rcx (addr extra) (by decide) phase.addAt b0, harg, ← BitVec.ofNat_add]
  have hq2 : q2.state.regs.get .rcx = addr stride := by
    rw [alignRegisterValue ha q1 .rcx (by decide) phase.maskAt b1, hq1,
      show width + extra = width + (extra - 7) + 7 by omega]
    exact alignMask _ halign
  have hq3 : q3.state.regs.get .rcx = addr stride :=
    (sizedLoadKeeps ha he q2 .rax field len (by decide) phase.readAt b2 .rcx (by decide)).trans hq2
  have hcount : q3.state.regs.get .rax = addr count := rfl
  have hprod : q4.state.regs.get .rax = addr (count * stride) := by
    rw [(multiplyValues ha q3 phase.mulAt b3).1, hcount, hq3]
    exact lowMul hc hstride
  have hr8 : q4.state.regs.get .r8 = p.state.regs.get .r8 :=
    calc
      _ = q3.state.regs.get .r8 := (multiplyValues ha q3 phase.mulAt b3).2.1
      _ = q2.state.regs.get .r8 := sizedLoadKeeps ha he q2 .rax field len (by decide) phase.readAt b2 .r8 (by decide)
      _ = q1.state.regs.get .r8 := alignRegisterKeeps ha q1 .rcx (by decide) phase.maskAt b1 .r8 (by decide)
      _ = p.state.regs.get .r8 := addRegisterKeeps ha p .rcx (addr extra) (by decide) phase.addAt b0 .r8 (by decide)
  have hflag : Cc.eval .b q4.state.flags = decide (2^64 ≤ count * stride) := by
    rw [(multiplyValues ha q3 phase.mulAt b3).2.2, hcount, hq3]
    exact carryMul hc hstride
  let delta := failureOffset - (off + 8 + len + 3 + 6)
  have hdest : off + 8 + len + 3 + 6 + delta = failureOffset := by
    change off + 8 + len + 3 + 6 + (502 - (off + 8 + len + 3 + 6)) = 502
    omega
  dsimp only
  split
  · rename_i h
    have hpass := hflag.trans (decide_eq_false (Nat.not_le_of_gt h))
    let q := jumpToFailure ha q4 .b delta 6 false phase.guardAt b4 hdest hpass
    have same := jumpValues ha q4 .b delta 6 false phase.guardAt b4 hdest hpass
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩, (congrArg (Regs.get · .rax) same).trans hprod,
      (congrArg (Regs.get · .r8) same).trans hr8⟩
    simpa only [variableTrace, readField, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q.walked
  · rename_i h
    have hfail := hflag.trans (decide_eq_true (Nat.le_of_not_gt h))
    let q := jumpToFailure ha q4 .b delta 6 true phase.guardAt b4 hdest hfail
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩⟩
    simpa only [variableTrace, readField, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q.walked

end Lantern.Proofs.X86_64.lantern_node_size
