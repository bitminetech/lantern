import LanternProofs.NodeBodyItemStores
import LanternProofs.X86_64.lantern_node_body_item.Loop

namespace Lantern.Proofs.X86_64.lantern_node_body_item

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.NodeBodyItem
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

theorem movStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (copyReg d r) s = next (put s d (get s r)) 3 := by
  rw [step_mov_reg_reg _ _ _ h, getReg_q, show Value.writeView .q (get s d) (get s r) = get s r from rfl]

private theorem viewWord {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cpu} (fr : Frame e.cpu s) (view : get s .rdi = addr a.view) (off : Nat)
    (fit : Fits (a.view + off) 8) :
    s.mem.readSize .q (get s .rdi + addr off) = addr (u64At m (a.view+off)) := by
  rw [view, ← show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add .., fr.memory]
  exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit

private theorem viewRead (s : Cpu) (r : GPR) (off bytes : Nat) :
    accessOf (load r (addr off) bytes) s = [⟨false, get s .rdi + addr off, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, fromView, Size.bytes, get]


private theorem wordDiff (x y : Word) : x-y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    rw [BitVec.sub_add_cancel] at this
    exact this.trans (BitVec.zero_add y)
  · intro h
    rw [h,BitVec.sub_self];rfl


theorem compareLE (v w : Word) (f : Flags) :
    Cc.be.eval (Flags.sub .q v w f) = decide (v.toNat ≤ w.toNat) := by
  change (Cc.b.eval (Flags.sub .q v w f) || (Flags.sub .q v w f).zf) = _
  have z : (Flags.sub .q v w f).zf = decide (v.toNat = w.toNat) := by
    have zv : (Flags.sub .q v w f).zf = (v - w == 0) := by
      simp [Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q]
    rw [zv]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,wordDiff,← BitVec.toNat_inj,decide_eq_true_eq]
  rw [z,carryFlag]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem viewPointer (ha : admitted e m a) {i : Nat} (p : At e s i) : get s .rdi = addr a.view :=
  (p.frame.regs _ (Or.inr (Or.inr (Or.inl rfl)))).trans (ha.2.argValues 0 (by simp [argsList]))

def readAt (a : Args) (d : Nat) : DataAccess := ⟨false,addr (a.view+d),8⟩

theorem loadField (he : Entry m a) (ha : admitted e m a) {i : Nat} (p : At e s i)
    (d : Nat) (r : GPR) (k : Nat) (code : instrAt a.preset i = some (load r (addr d) k))
    (fits : i+k ≤ 289) (hw : d+8 ≤ 24) (dead : ¬kept r) :
    At e (next (put s r (addr (u64At m (a.view+d)))) k) (i+k) ∧
    Fragment a.preset e s (next (put s r (addr (u64At m (a.view+d)))) k) [i] [readAt a d] := by
  have ptr := viewPointer ha p
  refine ⟨(p.write dead _).next _,single ha p code fits ?_ ?_ ⟨rfl,rfl⟩⟩
  · rw [loadStep _ _ _ _ p.frame.live,viewWord ha p.frame ptr d (headerFit he hw)]
  · rw [viewRead,ptr,← show addr (a.view+d) = addr a.view + addr d from BitVec.ofNat_add ..];rfl

private theorem readSize_d_lt (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 4) :
    (mem.readSize .d (addr a)).toNat < 2 ^ 32 := by
  have h1 := readN_toNat_eq_readLE mem m a 4 hm hfit (by decide)
  have h2 := Helpers.Mem.readLE_lt m a 4
  have hpow : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  change (mem.readN (addr a) 4).toNat = readLE m a 4 at h1
  change (mem.readN (addr a) 4).toNat < 2 ^ 32
  omega

private theorem trunc_d_of_lt (v : Val) (hlt : v.toNat < 2 ^ 32) : Value.trunc .d v = v := by
  apply BitVec.eq_of_toNat_eq
  unfold Value.trunc Size.mask
  rw [BitVec.toNat_and]
  change v.toNat &&& (2 ^ 32 - 1) = v.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

theorem moveBad (s : Cpu) (h : Live s) :
    step bad s = next (put s .rax (addr failure)) 7 := by
  rw [step_mov_reg_imm .q .rax _ h];rfl

theorem cmpImm (k : Nat) (s : Cpu) (n : Word) (h : Live s) :
    step (immediate .cmp .r8 n k) s = next {s with flags := Flags.sub .q (get s .r8) n s.flags} k := by
  rw [step_cmp_reg_imm _ _ _ h,getReg_q,trunc_q]

theorem cmpReg (x y : GPR) (s : Cpu) (h : Live s) :
    step (binReg .cmp x y) s =
      next {s with flags := Flags.sub .q (get s x) (get s y) s.flags} 3 := by
  rw [step_cmp_reg_reg _ _ _ h,getReg_q,getReg_q]

def read4 (p : Nat) : DataAccess := ⟨false,addr p,4⟩

theorem loadOffset (ha : admitted e m a) {i : Nat} (p : At e s i)
    (r : GPR) (dead : ¬kept r) (d base k : Nat) (code : instrAt a.preset i = some (load32 r (addr d) k))
    (fits : i+k ≤ 289) (loc : get s .r10 + addr d = addr base) (hf : Fits base 4) :
    At e (next (put s r (addr (offset m base))) k) (i+k) ∧
    Fragment a.preset e s (next (put s r (addr (offset m base))) k) [i] [read4 base] := by
  refine ⟨(p.write (d := r) dead _).next _,single ha p code fits ?_ ?_ ⟨rfl,rfl⟩⟩
  · have value : s.mem.readSize .d (addr base) = addr (offset m base) := by
      rw [p.frame.memory]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt ..) (by decide)),offset_eq]
      exact readN_toNat_eq_readLE _ _ _ 4 ha.2.memory hf (by decide)
    rw [load32,step_mov_reg_mem .d r _ p.frame.live rfl]
    have lt := readSize_d_lt s.mem m base (by rw [p.frame.memory];exact ha.2.memory) hf
    simp only [Ea.addr,Ea.offset,Option.getD_some,Value.writeView,← show get s .r10 = s.regs.get .r10 from rfl,
      Bool.false_eq_true,ite_false,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,loc,trunc_d_of_lt _ lt]
    rw [value]
    <;> rfl
  · simp [accessOf,dataAccesses,operandAccess,load32,Ea.addr,Ea.offset,get,Size.bytes,read4]
    exact loc
theorem diff {x y : Nat} (hx : x < 2^64) (le : y ≤ x) :
    addr x - addr y = addr (x-y) := by
  have a : (addr x).toNat = x := Nat.mod_eq_of_lt hx
  have b : (addr y).toNat = y := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by change (addr y).toNat ≤ (addr x).toNat;omega),a,b,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]


def compared (s : Cpu) (f : Flags) (k : Nat) := next {s with flags := f} k
theorem readCompared (s : Cpu) (f : Flags) (k : Nat) (r : GPR) :
    get (compared s f k) r = get s r := rfl

def shifted (s : Cpu) : Cpu :=
  let v := get s .r11 >>> (2 : Nat)
  next {put s .r11 v with
    flags := Flags.shiftFlags .shr .q (get s .r11) v 2
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
      (s.oracle.bits (s.oracle.cursor+2)) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+3}} 4

theorem scaleStep (s : Cpu) (h : Live s) : step shrink s = shifted s := by
  rw [step_shift_reg_nonzero _ _ _ _ h (by decide)]
  simp [shifted,get,getReg_q,Value.writeView,trunc_q,show Flags.shiftCount .q 2#8 = 2 by decide]

theorem At.scale {i : Nat} (p : At e s i) : At e (shifted s) (i+4) :=
  (((p.write (d := .r11) (by simp [kept,sysvCalleeSaved]) (get s .r11 >>> (2:Nat))).flags
    (f := Flags.shiftFlags .shr .q (get s .r11) (get s .r11 >>> (2:Nat)) 2
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
      (s.oracle.bits (s.oracle.cursor+2)) s.flags) rfl).oracle
        {s.oracle with cursor := s.oracle.cursor+3}).next 4

theorem getShift (s : Cpu) (g : GPR) :
    get (shifted s) g = get (put s .r11 (get s .r11 >>> (2:Nat))) g := rfl

theorem subImmStep (s : Cpu) (d : GPR) (k : Word) (h : Live s) :
    step (binImm .sub d k) s = subResult s d k 4 := by
  rw [step_sub_reg_imm _ _ _ h, getReg_q]
  simp [subResult, Flags.subResult, Value.writeView]

theorem addImmStep (s : Cpu) (d : GPR) (k : Word) (h : Live s) :
    step (binImm .add d k) s = addResult s d k 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, trunc_q,
    Value.writeView, Flags.addResult,addResult]

def tested (s : Cpu) (r : GPR) : Cpu :=
  next {s with
    flags := Flags.logic .q (s.regs.get r) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3

theorem doTest (s : Cpu) (r : GPR) (h : Live s) :
    step ⟨.bin .test .q (.reg r) (.reg r),3⟩ s = tested s r := by
  rw [step_test_reg_reg _ _ _ h]
  simp [tested, getReg_q, trunc_q, BitVec.and_self]

theorem testFlag (s : Cpu) (r : GPR) :
    Cc.e.eval (tested s r).flags = decide (s.regs.get r = 0) := by
  simp only [tested, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, trunc_q]
  by_cases h : s.regs.get r = 0
  · simp [h]
  · exact (beq_false_of_ne (show s.regs.get r ≠ 0#64 from h)).trans
      (decide_eq_false (show s.regs.get r ≠ 0#64 from h)).symm


theorem branchLong {e : Env} {m : Memory} {a : Args} {s : Cpu} {off target : Nat}
    (ha : admitted e m a) (pos : At e s off) (k : Nat) {c : Cc} (delta : Word)
    (distance : addr off + addr k + delta = addr target) (within : target < 289) :
    step (condJump c delta k) s = {s with rip := if c.eval s.flags then e.base + addr target else s.rip + addr k} := by
  have loaded : bytesLoaded (bytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have loc : s.rip + addr k + delta = e.base + addr target := by
    rw [pos.pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (addr off), distance]
  rw [step_jcc c delta pos.frame.live (fun _ => by rw [loc]; exact bytesLoaded_canonical_at loaded _ (by rw [size];exact within))]
  rw [loc]

theorem At.testedAt {i : Nat} (p : At e s i) (r : GPR) : At e (tested s r) (i+3) :=
  ((p.flags (f := Flags.logic .q (get s r) (s.oracle.bits s.oracle.cursor) s.flags) rfl).oracle
    {s.oracle with cursor := s.oracle.cursor+1}).next 3

theorem queryLoad (he : Entry m a) (ha : admitted e m a) {i : Nat} (p : At e s i)
    (ptr : get s .rsi = addr a.query) (d k : Nat)
    (code : instrAt a.preset i = some (queryWord (addr d) k))
    (fits : i+k ≤ 289) (hw : d+8 ≤ 16) :
    At e (next (put s .rcx (addr (u64At m (a.query+d)))) k) (i+k) ∧
    Fragment a.preset e s (next (put s .rcx (addr (u64At m (a.query+d)))) k) [i]
      [⟨false,addr (a.query+d),8⟩] := by
  have fit : Fits (a.query+d) 8 := by have := he.queryFits;unfold Fits at *;omega
  refine ⟨(p.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next _,single ha p code fits ?_ ?_ ⟨rfl,rfl⟩⟩
  · rw [queryWord, step_mov_reg_mem .q .rcx _ p.frame.live rfl]
    have h : s.mem.readSize .q (get s .rsi + addr d) = addr (u64At m (a.query+d)) := by
      rw [ptr,addrPlus,p.frame.memory]
      exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit
    simp only [Ea.addr,Ea.offset,Option.getD_some,Value.writeView,← show get s .rsi = s.regs.get .rsi from rfl,
      Bool.false_eq_true,ite_false,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,h]
    <;> rfl
  · simp [accessOf,dataAccesses,operandAccess,queryWord,Ea.addr,Ea.offset,Size.bytes]
    change get s .rsi + addr d = _
    rw [ptr,addrPlus]

end Lantern.Proofs.X86_64.lantern_node_body_item
