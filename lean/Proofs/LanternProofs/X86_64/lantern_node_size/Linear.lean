import LanternProofs.X86_64.lantern_node_size.Steps

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

structure CheckOutcome (condition yes no : Prop) [Decidable condition] : Prop where
  decision : if condition then yes else no

theorem CheckOutcome.pass {condition yes no : Prop} [Decidable condition]
    (h : CheckOutcome condition yes no) (ok : condition) : yes := by
  have result := h.decision
  rwa [ite_eq_left ok] at result

theorem CheckOutcome.fail {condition yes no : Prop} [Decidable condition]
    (h : CheckOutcome condition yes no) (bad : ¬condition) : no := by
  have result := h.decision
  rwa [ite_eq_right bad] at result

def linearPut {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off len : Nat} {tr acs} (p : Point e off tr acs) {code : Instr} (dst : GPR) (value : Val)
    (flags : Flags) (draws : Nat)
    (hdst : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9)
    (hdir : flags.df = p.state.flags.df)
    (hin : instrAt off = some code) (hlen : code.len = len) (hsize : off + len ≤ 508)
    (hstep : step code p.state = next { put p.state dst value with
      flags := flags
      oracle := { p.state.oracle with cursor := p.state.oracle.cursor + draws } } (addr len))
    (hdata : accessOf code p.state = []) :
    Point e (off + len) (tr ++ [(e.base + addr off, code)]) acs := by
  let out := next { put p.state dst value with
    flags := flags
    oracle := { p.state.oracle with cursor := p.state.oracle.cursor + draws } } (addr len)
  have preserve : Frame e out := by
    obtain ⟨mem, sp, live, df, input, output, float, int⟩ := framePut p.frame dst value hdst
    exact ⟨mem, sp, live, hdir.trans df, input, output, float, int⟩
  let q := p.advance ha hin (by rwa [hlen]) (out := out) hstep hdata (afterPC p len) preserve
  exact ⟨q.state, by simpa only [List.append_nil] using q.walked, q.pc, q.frame⟩

def addToRegister {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR) (amount : Val)
    (hdst : dst = .rax ∨ dst = .rcx ∨ dst = .r8)
    (hin : instrAt off = some (imm .add dst amount)) (hsize : off + 4 ≤ 508) :
    Point e (off + 4) (tr ++ [(e.base + addr off, imm .add dst amount)]) acs := by
  have allowed : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9 := by
    rcases hdst with rfl | rfl | rfl <;> decide
  refine linearPut ha p dst (p.state.regs.get dst + amount)
    (Flags.add .q (p.state.regs.get dst) amount p.state.flags) 0 allowed rfl hin rfl hsize ?_ rfl
  rw [addImmStep _ _ _ p.frame.live]
  simp only [Nat.add_zero]
  rfl

def alignRegister {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR)
    (hdst : dst = .rax ∨ dst = .rcx)
    (hin : instrAt off = some (imm .and dst (-8))) (hsize : off + 4 ≤ 508) :
    Point e (off + 4) (tr ++ [(e.base + addr off, imm .and dst (-8))]) acs := by
  let value := p.state.regs.get dst &&& (-8#64)
  let flags := Flags.logic .q value (p.state.oracle.bits p.state.oracle.cursor) p.state.flags
  have allowed : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9 := by
    rcases hdst with rfl | rfl <;> decide
  exact linearPut ha p dst value flags 1 allowed rfl hin rfl hsize (maskStep _ _ p.frame.live) rfl

def shiftRightRegister {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR) (bits : BitVec 8) (k : Nat)
    (hdst : dst = .rax ∨ dst = .rcx) (hk : Flags.shiftCount .q bits = k) (hn : k ≠ 0)
    (hin : instrAt off = some (shift .shr dst bits)) (hsize : off + 4 ≤ 508) :
    Point e (off + 4) (tr ++ [(e.base + addr off, shift .shr dst bits)]) acs := by
  let s := p.state
  let x := s.regs.get dst
  let v := x >>> k
  let flags := Flags.shiftFlags .shr .q x v k (s.oracle.bits s.oracle.cursor)
    (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 2)) s.flags
  have allowed : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9 := by
    rcases hdst with rfl | rfl <;> decide
  exact linearPut ha p dst v flags 3 allowed rfl hin rfl hsize
    (shrStep _ _ _ _ p.frame.live hk hn) rfl

theorem nonzeroShift (x : Val) (k : Nat) (u v w : Bool) (f : Flags) :
    Cc.eval .ne (Flags.shiftFlags .shr .q x (x >>> k) k u v w f) =
      decide (x >>> k ≠ 0#64) := by
  unfold Flags.shiftFlags
  by_cases h : x >>> k = 0#64 <;> simp [Cc.eval, Flags.fromResult, Value.isZero, trunc_q, h]

theorem shiftRightCheck {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR) (bits : BitVec 8) (k : Nat)
    (hdst : dst = .rax ∨ dst = .rcx) (hk : Flags.shiftCount .q bits = k) (hn : k ≠ 0)
    (hin : instrAt off = some (shift .shr dst bits)) (hs : off + 4 ≤ 508) :
    Cc.eval .ne (shiftRightRegister ha p dst bits k hdst hk hn hin hs).state.flags =
      decide (p.state.regs.get dst >>> k ≠ 0#64) :=
  nonzeroShift _ _ _ _ _ _

theorem shiftRightKeep {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR) (bits : BitVec 8) (k : Nat)
    (hdst : dst = .rax ∨ dst = .rcx) (hk : Flags.shiftCount .q bits = k) (hn : k ≠ 0)
    (hin : instrAt off = some (shift .shr dst bits)) (hs : off + 4 ≤ 508) (g : GPR) (hne : dst ≠ g) :
    (shiftRightRegister ha p dst bits k hdst hk hn hin hs).state.regs.get g =
      p.state.regs.get g :=
  Regs.get_set_ne _ _ _ _ hne

end Lantern.Proofs.X86_64.lantern_node_size
