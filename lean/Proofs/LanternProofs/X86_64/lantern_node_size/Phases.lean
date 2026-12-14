import LanternProofs.X86_64.lantern_node_size.Steps

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def Point.linear {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) {code : Instr} {out : Cpu}
    (hin : instrAt off = some code) (hsize : off + code.len ≤ 508)
    (hstep : step code p.state = out) (hdata : accessOf code p.state = [])
    (hpc : out.rip = p.state.rip + addr code.len) (hframe : Frame e out) :
    Point e (off + code.len) (tr ++ [(e.base + addr off, code)]) acs := by
  let q := p.advance ha hin hsize hstep hdata (hpc.trans (afterPC p code.len)) hframe
  exact ⟨q.state, by simpa only [List.append_nil] using q.walked, q.pc, q.frame⟩

def movConstant {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (stride : Nat) (hstride : stride < 2^32)
    (hin : instrAt off = some (mov32 .rcx stride)) (hsize : off + 5 ≤ 508) :
    Point e (off + 5) (tr ++ [(e.base + addr off, mov32 .rcx stride)]) acs := by
  have hv : Value.trunc .d (addr stride) = addr stride := by
    have hh : stride < 2^64 := by omega
    simp only [Value.trunc, Size.mask, BitVec.toNat_eq, BitVec.toNat_and, addr_exact hh]
    exact congrArg (fun x => stride &&& x) (by rfl : (4294967295#64).toNat = (2 ^ 32 - 1)) |>.trans
      (Nat.and_two_pow_sub_one_eq_mod _ _ ▸ Nat.mod_eq_of_lt hstride)
  let q := assign ha p (mov32 .rcx stride) .rcx (addr stride) (by decide) hin hsize
    (by rw [movImmStep _ _ _ p.frame.live, hv]; rfl) (data := []) rfl
  exact ⟨q.state, by simpa only [List.append_nil] using q.walked, q.pc, q.frame⟩

def multiply {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs)
    (hin : instrAt off = some mulInst) (hsize : off + 3 ≤ 508) :
    Point e (off + 3) (tr ++ [(e.base + addr off, mulInst)]) acs := by
  let s := p.state
  let x := s.regs.get .rax
  let y := s.regs.get .rcx
  let product := Value.mulPair .q x y
  let overflow := Value.mulOverflow .q x y
  let flags := Flags.mulFlags overflow (s.oracle.bits s.oracle.cursor)
    (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 2))
    (s.oracle.bits (s.oracle.cursor + 3)) s.flags
  let state := next { put (put s .rax product.1) .rdx product.2 with
    flags := flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 3
  refine p.linear ha hin hsize (out := state) (mulSlotsStep _ p.frame.live) rfl rfl ?_
  obtain ⟨mm, sp, live, dir, input, output, fp, int⟩ :=
    framePut (framePut p.frame .rax product.1 (by decide)) .rdx product.2 (by decide)
  exact ⟨mm, sp, live, dir, input, output, fp, int⟩

def accumulate {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs)
    (hin : instrAt off = some (binary .add .r8 .rax)) (hsize : off + 3 ≤ 508) :
    Point e (off + 3) (tr ++ [(e.base + addr off, binary .add .r8 .rax)]) acs := by
  let x := p.state.regs.get .r8
  let y := p.state.regs.get .rax
  let out := next { put p.state .r8 (x + y) with flags := Flags.add .q x y p.state.flags } 3
  refine p.linear ha hin hsize (out := out) (addRegStep _ .r8 .rax p.frame.live) rfl rfl ?_
  obtain ⟨mm, sp, live, dir, input, output, fp, int⟩ := framePut p.frame .r8 (x + y) (by decide)
  exact ⟨mm, sp, live, dir, input, output, fp, int⟩

theorem multiplyValues {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs)
    (hin : instrAt off = some mulInst) (hsize : off + 3 ≤ 508) :
    let s := (multiply ha p hin hsize).state
    let x := p.state.regs.get .rax
    let y := p.state.regs.get .rcx
    s.regs.get .rax = (Value.mulPair .q x y).1 ∧
      s.regs.get .r8 = p.state.regs.get .r8 ∧ Cc.eval .b s.flags = Value.mulOverflow .q x y :=
  ⟨rfl, rfl, rfl⟩

theorem accumulateValues {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs)
    (hin : instrAt off = some (binary .add .r8 .rax)) (hsize : off + 3 ≤ 508) :
    let s := (accumulate ha p hin hsize).state
    let x := p.state.regs.get .r8
    let y := p.state.regs.get .rax
    s.regs.get .r8 = x + y ∧ Cc.eval .b s.flags = (Flags.add .q x y p.state.flags).cf :=
  ⟨rfl, rfl⟩

/-- Evidence tying a repeated product phase to the actual fetched instructions. -/
structure ProductPhase (field : Field) (stride start readLen mulJumpLen sumJumpLen : Nat) where
  loadAt : instrAt start = some (load .rax field.offset readLen)
  moveAt : instrAt (start + readLen) = some (mov32 .rcx stride)
  multiplyAt : instrAt (start + readLen + 5) = some mulInst
  multiplyGuardAt : instrAt (start + readLen + 5 + 3) =
    some ⟨.jcc .b (addr (failureOffset - (start + readLen + 5 + 3 + mulJumpLen))), mulJumpLen⟩
  addAt : instrAt (start + readLen + 5 + 3 + mulJumpLen) = some (binary .add .r8 .rax)
  sumGuardAt : instrAt (start + readLen + 5 + 3 + mulJumpLen + 3) =
    some ⟨.jcc .b (addr (failureOffset - (start + readLen + 5 + 3 + mulJumpLen + 3 + sumJumpLen))), sumJumpLen⟩
  fits : start + readLen + 5 + 3 + mulJumpLen + 3 + sumJumpLen ≤ failureOffset
  strideFits : stride < 2 ^ 32


abbrev guarded (off len : Nat) (cc : Cc := .b) : Instr :=
  ⟨.jcc cc (addr (failureOffset - (off + len))), len⟩

def productTrace (e : Env) (field : Field) (stride start readLen mulJumpLen : Nat) :
    List (Val × Instr) :=
  [(e.base + addr start, load .rax field.offset readLen),
   (e.base + addr (start + readLen), mov32 .rcx stride),
   (e.base + addr (start + readLen + 5), mulInst),
   (e.base + addr (start + readLen + 5 + 3), guarded (start + readLen + 5 + 3) mulJumpLen)]

def accumulationTrace (e : Env) (start len : Nat) : List (Val × Instr) :=
  [(e.base + addr start, binary .add .r8 .rax),
   (e.base + addr (start + 3), guarded (start + 3) len)]

def readField (a : Args) (field : Field) : DataAccess :=
  ⟨false, addr (a.room + field.offset), 8⟩

theorem loadKeepsTotal {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) {off : Nat} {tr acs} (p : Point e off tr acs)
    (f : Field) (len : Nat) (h : instrAt off = some (load .rax f.offset len)) (hl : off + len ≤ 508) :
    (loadRoom ha he p .rax f len (by decide) h hl).state.regs.get .r8 =
      p.state.regs.get .r8 := by
  change (p.state.regs.set .rax (addr (n (decodeRoom m a.room) f))).get .r8 = _
  exact Regs.get_set_ne _ _ _ _ (by decide)

theorem constantKeepsTotal {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs)
    (stride : Nat) (hf : stride < 2^32)
    (h : instrAt off = some (mov32 .rcx stride)) (hl : off + 5 ≤ 508) :
    (movConstant ha p stride hf h hl).state.regs.get .r8 = p.state.regs.get .r8 := rfl

theorem jumpValues {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (cc : Cc) (delta len : Nat) (taken : Bool)
    (hin : instrAt off = some ⟨.jcc cc (addr delta), len⟩) (hsize : off + len ≤ 508)
    (hpc : off + len + delta = failureOffset) (hflags : cc.eval p.state.flags = taken) :
    (jumpToFailure ha p cc delta len taken hin hsize hpc hflags).state.regs = p.state.regs := rfl

theorem checkedAccumulate {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off len : Nat} {tr acs} (p : Point e off tr acs)
    (hin : instrAt off = some (binary .add .r8 .rax))
    (hguard : instrAt (off + 3) = some (guarded (off + 3) len))
    (hsize : off + 3 + len ≤ 502) (subtotal amount : Nat)
    (hsub : subtotal < 2^64) (hamount : amount < 2^64)
    (hregSub : p.state.regs.get .r8 = addr subtotal)
    (hregAmount : p.state.regs.get .rax = addr amount) :
    if subtotal + amount < 2^64 then
      ∃ q : Point e (off + 3 + len) (tr ++ accumulationTrace e off len) acs,
        q.state.regs.get .r8 = addr (subtotal + amount)
    else Nonempty (Point e failureOffset (tr ++ accumulationTrace e off len) acs) := by
  have hadd : off + 3 ≤ 508 := by omega
  have hbranch : off + 3 + len ≤ 508 := by omega
  let delta := failureOffset - (off + 3 + len)
  have htarget : off + 3 + len + delta = failureOffset := by
    change off + 3 + len + (502 - (off + 3 + len)) = 502
    omega
  let sum := accumulate ha p hin hadd
  have hsum : sum.state.regs.get .r8 = addr (subtotal + amount) := by
    rw [(accumulateValues ha p hin hadd).1, hregSub, hregAmount, ← BitVec.ofNat_add]
  have hflag : Cc.eval .b sum.state.flags = decide (2^64 ≤ subtotal + amount) := by
    rw [(accumulateValues ha p hin hadd).2, hregSub, hregAmount]
    exact carryAdd hsub hamount _
  by_cases h : subtotal + amount < 2^64
  · rw [ite_eq_left h]
    have hpass := hflag.trans (decide_eq_false (Nat.not_le_of_gt h))
    let q := jumpToFailure ha sum .b delta len false hguard hbranch htarget hpass
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩, ?_⟩
    · simpa only [accumulationTrace, List.append_assoc, List.singleton_append] using q.walked
    · have hq := jumpValues ha sum .b delta len false hguard hbranch htarget hpass
      exact (congrArg (Regs.get · .r8) hq).trans hsum
  · rw [ite_eq_right h]
    let q := jumpToFailure ha sum .b delta len true hguard hbranch htarget
      (hflag.trans (decide_eq_true (Nat.le_of_not_gt h)))
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩⟩
    simpa only [accumulationTrace, List.append_assoc, List.singleton_append] using q.walked

theorem checkedProduct {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) {field : Field} {stride start readLen mj sj : Nat}
    (phase : ProductPhase field stride start readLen mj sj) {tr acs}
    (p : Point e start tr acs) (subtotal : Nat) (hfit : subtotal < 2^64)
    (hsub : p.state.regs.get .r8 = addr subtotal) :
    let n := n (decodeRoom m a.room) field
    let read := acs ++ [readField a field]
    let first := tr ++ productTrace e field stride start readLen mj
    let last := first ++ accumulationTrace e (start + readLen + 5 + 3 + mj) sj
    if n * stride < 2^64 then
      if subtotal + n * stride < 2^64 then
        ∃ next : Point e (start + readLen + 5 + 3 + mj + 3 + sj) last read,
          next.state.regs.get .r8 = addr (subtotal + n * stride)
      else Nonempty (Point e failureOffset last read)
    else Nonempty (Point e failureOffset first read) := by
  let n := n (decodeRoom m a.room) field
  have hn : n < 2^64 := (decodeRoom m a.room field).toNat_lt
  have hfitStride : stride < 2^64 := by have := phase.strideFits; omega
  have hb := phase.fits
  change start + readLen + 5 + 3 + mj + 3 + sj ≤ 502 at hb
  let q0 := loadRoom ha he p .rax field readLen (by decide) phase.loadAt (by omega)
  let q1 := movConstant ha q0 stride phase.strideFits phase.moveAt (by omega)
  let q2 := multiply ha q1 phase.multiplyAt (by omega)
  have harg : q1.state.regs.get .rax = addr n := rfl
  have hstride : q1.state.regs.get .rcx = addr stride := rfl
  have hq2val : q2.state.regs.get .rax = addr (n * stride) := by
    rw [(multiplyValues ha q1 phase.multiplyAt (by omega)).1, harg, hstride]
    exact lowMul hn hfitStride
  have hq2sub : q2.state.regs.get .r8 = addr subtotal :=
    calc
      _ = q1.state.regs.get .r8 := (multiplyValues ha q1 phase.multiplyAt (by omega)).2.1
      _ = q0.state.regs.get .r8 := constantKeepsTotal ha q0 stride phase.strideFits phase.moveAt (by omega)
      _ = p.state.regs.get .r8 := loadKeepsTotal ha he p field readLen phase.loadAt (by omega)
      _ = _ := hsub
  have hq2flag : Cc.eval .b q2.state.flags = decide (2^64 ≤ n * stride) := by
    rw [(multiplyValues ha q1 phase.multiplyAt (by omega)).2.2, harg, hstride]
    exact carryMul hn hfitStride
  let md := failureOffset - (start + readLen + 5 + 3 + mj)
  have hmDest : start + readLen + 5 + 3 + mj + md = failureOffset := by
    change start + readLen + 5 + 3 + mj + (502 - (start + readLen + 5 + 3 + mj)) = 502
    omega
  have hmBound : start + readLen + 5 + 3 + mj ≤ 508 := by omega
  dsimp only
  by_cases hm : n * stride < 2^64
  · rw [ite_eq_left hm]
    have hnot := hq2flag.trans (decide_eq_false (Nat.not_le_of_gt hm))
    let jumped := jumpToFailure ha q2 .b md mj false phase.multiplyGuardAt hmBound hmDest hnot
    let q3 : Point e (start + readLen + 5 + 3 + mj)
        (tr ++ productTrace e field stride start readLen mj) (acs ++ [readField a field]) :=
      ⟨jumped.state, by simpa only [productTrace, readField, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using jumped.walked, jumped.pc, jumped.frame⟩
    have hregs := jumpValues ha q2 .b md mj false phase.multiplyGuardAt hmBound hmDest hnot
    have hq3sub : q3.state.regs.get .r8 = addr subtotal :=
      (congrArg (Regs.get · .r8) hregs).trans hq2sub
    have hq3val : q3.state.regs.get .rax = addr (n * stride) :=
      (congrArg (Regs.get · .rax) hregs).trans hq2val
    exact checkedAccumulate ha q3 phase.addAt phase.sumGuardAt hb subtotal (n * stride)
      hfit hm hq3sub hq3val
  · rw [ite_eq_right hm]
    let q3 := jumpToFailure ha q2 .b md mj true phase.multiplyGuardAt hmBound hmDest
      (hq2flag.trans (decide_eq_true (Nat.le_of_not_gt hm)))
    refine ⟨⟨q3.state, ?_, q3.pc, q3.frame⟩⟩
    simpa only [productTrace, readField, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q3.walked

end Lantern.Proofs.X86_64.lantern_node_size
