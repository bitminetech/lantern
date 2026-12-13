import LanternProofs.X86_64.lantern_seen_size.Base

namespace Lantern.Proofs.X86_64.lantern_seen_size

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def jumpToFailure (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (c : Cc) (d : Nat) (take : Bool)
    (hc : instrAt off = some ⟨.jcc c (addr d), 2⟩)
    (hl : off + 2 ≤ 149) (hd : off + 2 + d = 143) (hflag : c.eval p.state.flags = take) :
    Point e (if take then 143 else off + 2) (tr ++ [(e.base + addr off, ⟨.jcc c (addr d), 2⟩)]) acs := by
  let out := { p.state with rip := e.base + addr (if take then 143 else off + 2) }
  have loaded : bytesLoaded bytes0 e.base e.cpu.mem := by
    rw [← ha.1.loaded]
    exact ha.2.loaded
  have hc' : canonical (e.base + addr 143) = true :=
    bytesLoaded_canonical_at loaded 143 (by decide)
  have stepEq : step ⟨.jcc c (addr d), 2⟩ p.state = out :=
    branchStep c p.pc p.frame.2.2.1 hc' hd take hflag
  let p' := p.advance ha hc hl stepEq (data := []) rfl rfl p.frame
  exact ⟨p'.state, by simpa only [List.append_nil] using p'.walked, p'.pc, p'.frame⟩

theorem jumpPreserves (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (c : Cc) (d : Nat) (take : Bool)
    (hc : instrAt off = some ⟨.jcc c (addr d), 2⟩)
    (hl : off + 2 ≤ 149) (hd : off + 2 + d = 143) (hflag : c.eval p.state.flags = take)
    (r : GPR) :
    (jumpToFailure e m a ha p c d take hc hl hd hflag).state.regs.get r = p.state.regs.get r := rfl

theorem addCarry {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (f : Flags) :
    (Flags.add .q (addr x) (addr y) f).cf = decide (2 ^ 64 ≤ x + y) := by
  simp [Flags.add, Flags.addCF, Size.bits, uval_q, addr_exact hx, addr_exact hy]

theorem mulLow {n stride : Nat} (hn : n < 2 ^ 64) (hs : stride ≤ 320) :
    (Value.mulPair .q (addr n) (addr stride)).1 = addr (n * stride) := by
  rw [BitVec.toNat_eq]
  simp [Value.mulPair, uval_q, Size.bits, addr_exact hn, addr_exact (by omega : stride < 2 ^ 64),
    BitVec.toNat_ofNat]

theorem mulCarry {n stride : Nat} (hn : n < 2 ^ 64) (hs : stride ≤ 320) :
    Value.mulOverflow .q (addr n) (addr stride) = decide (2 ^ 64 ≤ n * stride) := by
  change ((addr ((Value.uval .q (addr n) * Value.uval .q (addr stride)) / 2 ^ 64) : Val) != 0) = _
  simp only [uval_q, addr_exact hn, addr_exact (by omega : stride < 2 ^ 64), bne_iff_ne]
  have hdiv : n * stride / 2 ^ 64 < 2 ^ 64 := by
    have hb := Nat.mul_le_mul_left n hs
    omega
  have zero : addr (n * stride / 2 ^ 64) = 0#64 ↔ n * stride / 2 ^ 64 = 0 := by
    rw [BitVec.toNat_eq, addr_exact hdiv]
    rfl
  by_cases h : 2 ^ 64 ≤ n * stride
  · have hz : addr (n * stride / 2 ^ 64) ≠ 0#64 := fun hh => by
      have hzero := zero.mp hh
      omega
    simp [h, hz]
  · have hz : addr (n * stride / 2 ^ 64) = 0#64 := zero.mpr (by omega)
    simp [h, hz]

def multiply (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs)
    (hc : instrAt off = some mulStride) (hl : off + 3 ≤ 149) :
    Point e (off + 3) (tr ++ [(e.base + addr off, mulStride)]) acs := by
  let s := p.state
  let product := Value.mulPair .q (s.regs.get .rax) (s.regs.get .rcx)
  let f := Flags.mulFlags (Value.mulOverflow .q (s.regs.get .rax) (s.regs.get .rcx))
    (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
    (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
  let out := next { put (put s .rax product.1) .rdx product.2 with
    flags := f
    oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 3
  have preserve := framePut (framePut p.frame .rax product.1 (by decide)) .rdx product.2 (by decide)
  let p' := p.advance ha hc hl (out := out) (mulSlotsStep _ p.frame.2.2.1)
    (data := []) rfl (afterPC p 3) preserve
  exact ⟨p'.state, by simpa only [List.append_nil] using p'.walked, p'.pc, p'.frame⟩

structure ProductPhase (start disp stride jump : Nat) where
  loadAt : instrAt start = some (load .rax disp 4)
  moveAt : instrAt (start + 4) = some (imm32 .rcx stride)
  mulAt : instrAt (start + 9) = some mulStride
  mulJumpAt : instrAt (start + 12) = some ⟨.jcc .b (addr jump), 2⟩
  addAt : instrAt (start + 14) = some (add .r8 .rax)
  addJumpAt : instrAt (start + 17) = some ⟨.jcc .b (addr (jump - 5)), 2⟩
  roomFit : disp + 8 ≤ 40
  strideFit : stride ≤ 320
  strideKind : stride = 48 ∨ stride = 320
  bodyFit : start + 19 ≤ 149
  mulDestination : start + 12 + 2 + jump = 143
  addDestination : start + 17 + 2 + (jump - 5) = 143

theorem bitsPhase : ProductPhase 71 8 320 58 := ⟨rfl, rfl, rfl, rfl, rfl, rfl,
  by decide, by decide, by decide, by decide, rfl, rfl⟩
theorem blocksPhase : ProductPhase 90 16 48 39 := ⟨rfl, rfl, rfl, rfl, rfl, rfl,
  by decide, by decide, by decide, by decide, rfl, rfl⟩

def productTrace (e : Env) (start disp stride jump : Nat) : List (Val × Instr) :=
  [(e.base + addr start, load .rax disp 4), (e.base + addr (start + 4), imm32 .rcx stride),
    (e.base + addr (start + 9), mulStride), (e.base + addr (start + 12), ⟨.jcc .b (addr jump), 2⟩)]

def sumTrace (e : Env) (start jump : Nat) : List (Val × Instr) :=
  [(e.base + addr (start + 14), add .r8 .rax),
    (e.base + addr (start + 17), ⟨.jcc .b (addr (jump - 5)), 2⟩)]

theorem checkedProduct (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) {start disp stride jump : Nat} (phase : ProductPhase start disp stride jump)
    {tr acs : _} (p : Point e start tr acs) (subtotal : Nat) (hs : subtotal < 2 ^ 64)
    (hsub : p.state.regs.get .r8 = addr subtotal) (hout : p.state.regs.get .r9 = addr a.size) :
    let n := u64At m (a.room + disp)
    let read := acs ++ [⟨false, addr (a.room + disp), 8⟩]
    let prior := tr ++ productTrace e start disp stride jump
    if 2 ^ 64 ≤ n * stride then Nonempty (Point e 143 prior read)
    else if 2 ^ 64 ≤ subtotal + n * stride then
      Nonempty (Point e 143 (prior ++ sumTrace e start jump) read)
    else ∃ q : Point e (start + 19) (prior ++ sumTrace e start jump) read,
        q.state.regs.get .r8 = addr (subtotal + n * stride) ∧ q.state.regs.get .r9 = addr a.size := by
  let n := u64At m (a.room + disp)
  have hn : n < 2 ^ 64 := SeenSize.u64At_lt _ _
  have hb := phase.bodyFit
  let p4 := loadRoomWord e m a ha he p .rax disp 4 phase.roomFit (by decide) phase.loadAt (by omega)
  have hv : Value.trunc .d (addr stride) = addr stride := by
    rcases phase.strideKind with h | h <;> rw [h] <;> decide
  let p9 := assign ha p4 (imm32 .rcx stride) .rcx (addr stride) (by decide)
    phase.moveAt (by change start + 4 + 5 ≤ 149; omega)
    (by rw [movImmStep _ _ _ p4.frame.2.2.1, hv]; rfl) (data := []) rfl
  let p12 := multiply e m a ha p9 phase.mulAt (by change start + 9 + 3 ≤ 149; omega)
  have product : p12.state.regs.get .rax = addr (n * stride) := by
    change (Value.mulPair .q (addr n) (addr stride)).1 = _
    exact mulLow hn phase.strideFit
  have productFlag : Cc.eval .b p12.state.flags = decide (2 ^ 64 ≤ n * stride) := by
    change Value.mulOverflow .q (addr n) (addr stride) = _
    exact mulCarry hn phase.strideFit
  have subtotal12 : p12.state.regs.get .r8 = addr subtotal := hsub
  have output12 : p12.state.regs.get .r9 = addr a.size := hout
  dsimp only
  by_cases hp : 2 ^ 64 ≤ n * stride
  · rw [ite_eq_left hp]
    let q := jumpToFailure e m a ha p12 .b jump true phase.mulJumpAt (by change start + 14 ≤ 149; omega)
      phase.mulDestination (productFlag.trans (decide_eq_true hp))
    exact ⟨⟨q.state, by simpa only [productTrace, List.append_assoc, List.singleton_append,
      List.append_nil, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd, Bool.false_eq_true, ite_false] using q.walked, q.pc, q.frame⟩⟩
  · rw [ite_eq_right hp]
    let p14 := jumpToFailure e m a ha p12 .b jump false phase.mulJumpAt (by change start + 14 ≤ 149; omega)
      phase.mulDestination (productFlag.trans (decide_eq_false hp))
    let p17 := addRegisters e m a ha p14 phase.addAt (by change start + 17 ≤ 149; omega)
    have sumFlag : Cc.eval .b p17.state.flags = decide (2 ^ 64 ≤ subtotal + n * stride) := by
      change (Flags.add .q (p12.state.regs.get .r8) (p12.state.regs.get .rax) p12.state.flags).cf = _
      rw [subtotal12, product]
      exact addCarry hs (Nat.lt_of_not_ge hp) _
    have total17 : p17.state.regs.get .r8 = addr (subtotal + n * stride) := by
      change p12.state.regs.get .r8 + p12.state.regs.get .rax = _
      rw [subtotal12, product, ← BitVec.ofNat_add]
    by_cases hsum : 2 ^ 64 ≤ subtotal + n * stride
    · rw [ite_eq_left hsum]
      let q := jumpToFailure e m a ha p17 .b (jump - 5) true phase.addJumpAt (by change start + 19 ≤ 149; omega)
        phase.addDestination (sumFlag.trans (decide_eq_true hsum))
      exact ⟨⟨q.state, by simpa only [productTrace, sumTrace, List.append_assoc, List.singleton_append,
        List.append_nil, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd, Bool.false_eq_true, ite_false] using q.walked, q.pc, q.frame⟩⟩
    · rw [ite_eq_right hsum]
      let q := jumpToFailure e m a ha p17 .b (jump - 5) false phase.addJumpAt (by change start + 19 ≤ 149; omega)
        phase.addDestination (sumFlag.trans (decide_eq_false hsum))
      have total : q.state.regs.get .r8 = addr (subtotal + n * stride) :=
        (jumpPreserves e m a ha p17 .b (jump - 5) false phase.addJumpAt (by change start + 19 ≤ 149; omega) phase.addDestination (sumFlag.trans (decide_eq_false hsum)) .r8).trans total17
      have output17 := (addValues e m a ha p14 phase.addAt (by change start + 17 ≤ 149; omega)).2.1
      have output14 := jumpPreserves e m a ha p12 .b jump false phase.mulJumpAt (by change start + 14 ≤ 149; omega) phase.mulDestination (productFlag.trans (decide_eq_false hp)) .r9
      have output : q.state.regs.get .r9 = addr a.size :=
        (jumpPreserves e m a ha p17 .b (jump - 5) false phase.addJumpAt (by change start + 19 ≤ 149; omega) phase.addDestination (sumFlag.trans (decide_eq_false hsum)) .r9).trans
          (output17.trans (output14.trans output12))
      exact ⟨⟨q.state, by simpa only [productTrace, sumTrace, List.append_assoc, List.singleton_append,
        List.append_nil, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd, Bool.false_eq_true, ite_false] using q.walked,
        q.pc, q.frame⟩, total, output⟩

end Lantern.Proofs.X86_64.lantern_seen_size
