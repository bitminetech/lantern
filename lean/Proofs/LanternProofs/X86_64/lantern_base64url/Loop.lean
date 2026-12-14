import LanternProofs.X86_64.lantern_base64url.Steps

/-!
Symbolic execution, loop invariant, and tail execution for `lantern_base64url` on x86-64.
-/
namespace Lantern.Proofs.X86_64.lantern_base64url

open X86
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.Base64Url

def stepCount (n : Nat) : Nat :=
  1 + 30 * (n / 3) + (if n % 3 = 0 then 5 else if n % 3 = 1 then 21 else 29)

theorem run_step_at {base : Val} {s out : Cpu} {off : Nat} {i : Instr}
    {tr : List (Val × Instr)}
    (live : s.ms = none) (hvalid : validBase base) (hload : loaded base s.mem)
    (hrip : s.rip = base + BitVec.ofNat 64 off)
    (hoff : off < codeSize) (hdec : decodeAt codeBytes off = some i)
    (hfit : off + i.len ≤ codeSize)
    (rest : Run (fetch base) (X86.step i s) tr out) :
    Run (fetch base) s ((s.rip, i) :: tr) out :=
  .step live (fetch_at hvalid hload hrip hoff hdec hfit) rest

/-! ## Memory & 32-bit operation helpers -/

theorem writeSize_b_eq (m : Mem) (a v : Val) :
    m.writeSize .b a v = m.write a (v.setWidth 8) := rfl

theorem setWidth8_setWidth64 (b : BitVec 8) : (b.setWidth 64).setWidth 8 = b := by
  ext i hi; simp

theorem ea_base0 (s : Cpu) (r : GPR) (nr : Val) :
    Ea.addr { base := some r } s nr = s.regs.get r := by
  simp [Ea.addr, Ea.offset]

theorem ea_base_disp (s : Cpu) (r : GPR) (d nr : Val) :
    Ea.addr { base := some r, disp := d } s nr = s.regs.get r + d := by
  simp [Ea.addr, Ea.offset]

theorem ea_sib1 (s : Cpu) (b idx : GPR) (nr : Val) :
    Ea.addr { base := some b, index := some idx, scale := .s1 } s nr =
      s.regs.get b + s.regs.get idx := by
  have h1 : Scale.s1.toVal = 1#64 := rfl
  simp [Ea.addr, Ea.offset, h1]

private theorem mask32_bit : ∀ i : Fin 64, (Size.mask .d)[i.val] = decide (i.val < 32) := by
  decide

private theorem mask64_eq : Size.mask .q = BitVec.allOnes 64 := rfl

theorem trunc_q_eq (x : Val) : Value.trunc .q x = x := by
  simp only [Value.trunc, mask64_eq, BitVec.and_allOnes]

theorem writeView_q_eq (old x : Val) : Value.writeView .q old x = x := by
  simp only [Value.writeView]

theorem writeView_d_of_trunc (old x : Val) :
    Value.writeView .d old (Value.trunc .d x) = (x.setWidth 32).setWidth 64 := by
  ext i hi
  have hm := mask32_bit ⟨i, hi⟩
  simp only [Value.writeView, Value.trunc]
  rw [BitVec.getElem_and, BitVec.getElem_and, hm, BitVec.getElem_setWidth]
  by_cases h32 : i < 32
  · simp [h32, BitVec.getLsbD_eq_getElem hi]
  · simp [h32]

theorem trunc_d_setWidth64 (w : BitVec 32) : Value.trunc .d (w.setWidth 64) = w.setWidth 64 := by
  ext i hi
  have hm := mask32_bit ⟨i, hi⟩
  simp only [Value.trunc]
  rw [BitVec.getElem_and, hm, BitVec.getElem_setWidth]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, BitVec.getLsbD_of_ge w i (by omega)]

theorem getReg_d_setWidth64 (s : Cpu) (r : GPR) (w : BitVec 32)
    (h : s.regs.get r = w.setWidth 64) : s.getReg .d r = w.setWidth 64 := by
  simp [Cpu.getReg, h, trunc_d_setWidth64]

theorem cmp_q_cf_lt (a : Val) (b : Nat) (hb : b < 2 ^ 64) (fl : Flags) :
    (Flags.sub .q a (Value.trunc .q (BitVec.ofNat 64 b)) fl).cf = decide (a.toNat < b) := by
  simp only [Flags.sub, Flags.subCF, Value.uval, trunc_q_eq]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

theorem test_q_zf (a : Val) (ob : Bool) (fl : Flags) :
    (Flags.logic .q (Value.trunc .q (a &&& a)) ob fl).zf = decide (a = 0#64) := by
  simp only [Flags.logic, Flags.fromResult, trunc_q_eq, BitVec.and_self, Value.isZero]
  rfl

theorem shl_d_16 : ∀ b : BitVec 8,
    Value.writeView .d (b.setWidth 64)
      (Value.trunc .d (Value.trunc .d (b.setWidth 64) <<< 16)) =
      (b.setWidth 32 <<< 16).setWidth 64 := by
  decide

theorem shl_d_8 : ∀ b : BitVec 8,
    Value.writeView .d (b.setWidth 64)
      (Value.trunc .d (Value.trunc .d (b.setWidth 64) <<< 8)) =
      (b.setWidth 32 <<< 8).setWidth 64 := by
  decide

theorem or_d_setWidth (x y : BitVec 32) :
    Value.writeView .d (x.setWidth 64) (Value.trunc .d (x.setWidth 64 ||| y.setWidth 64)) =
      (x ||| y).setWidth 64 := by
  rw [writeView_d_of_trunc]
  ext i hi
  simp only [BitVec.getElem_setWidth]
  by_cases h32 : i < 32 <;> simp [h32]

theorem shr_d_val (w : BitVec 32) (k : Nat) :
    Value.writeView .d (w.setWidth 64) ((Value.trunc .d (w.setWidth 64)) >>> k) =
      (w >>> k).setWidth 64 := by
  rw [trunc_d_setWidth64]
  ext i hi
  have hm := mask32_bit ⟨i, hi⟩
  simp only [Value.writeView, Value.trunc]
  rw [BitVec.getElem_and, hm, BitVec.getElem_setWidth]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.and_true, BitVec.getElem_ushiftRight]
    by_cases hlt : k + i < 32
    · have hk : k + i < 64 := by omega
      simp [hlt, hk]
    · simp [BitVec.getLsbD_of_ge w (k + i) (by omega)]
  · simp [h32, BitVec.getLsbD_of_ge w (k + i) (by omega)]

theorem and_d_63 (w : BitVec 32) :
    Value.writeView .d (w.setWidth 64) (Value.trunc .d (w.setWidth 64 &&& Value.trunc .d 63#64)) =
      (w &&& 63#32).setWidth 64 := by
  rw [writeView_d_of_trunc]
  have ht : Value.trunc .d 63#64 = 63#64 := rfl
  rw [ht]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  have hw := w.isLt
  have h1 : w.toNat % 2 ^ 64 = w.toNat := Nat.mod_eq_of_lt (by omega)
  have h2 : (63#64 : BitVec 64).toNat = 63 := rfl
  have h3 : (63#32 : BitVec 32).toNat = 63 := rfl
  rw [h1, h2, h3]
  change ((w.toNat &&& (2 ^ 6 - 1)) % 2 ^ 32) % 2 ^ 64 = (w.toNat &&& (2 ^ 6 - 1)) % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have hm : w.toNat % 2 ^ 6 < 64 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem add_q_imm_val (a : Val) (c : Nat) :
    Value.writeView .q a (Flags.addResult .q a (Value.trunc .q (BitVec.ofNat 64 c))) =
      a + BitVec.ofNat 64 c := by
  simp [Flags.addResult]

theorem sub_q_imm_val (a : Val) (c : Nat) :
    Value.writeView .q a (Flags.subResult .q a (Value.trunc .q (BitVec.ofNat 64 c))) =
      a - BitVec.ofNat 64 c := by
  simp [Flags.subResult]

theorem loaded_write_ne {base : Val} {mem : Mem} (hload : loaded base mem)
    (a : Val) (v : BitVec 8) (ha : ∀ off < textSize, a ≠ base + BitVec.ofNat 64 off) :
    loaded base (mem.write a v) := by
  have hct : codeSize ≤ textSize := by decide
  have hrt : rodataOff + 64 ≤ textSize := by decide
  refine ⟨fun j hj => ?_, fun k hk => ?_⟩
  · rw [Mem.read_write_ne _ _ _ _ (ha j (by omega)).symm]
    exact hload.1 j hj
  · rw [Mem.read_write_ne _ _ _ _ (ha (rodataOff + k) (by omega)).symm]
    exact hload.2 k hk

/-! ## Step 0 (`lea`) -/

theorem step_lea_r9 (e : Lantern.Proofs.X86_64.Contract.Env) (s : Cpu) (live : s.ms = none)
    (hrip : s.rip = e.base) :
    X86.step i00 s =
      { s with
        regs := s.regs.set .r9 (e.base + 192#64),
        rip := e.base + 7#64 } := by
  have h1 := X86.step_lea (len := 7) .q .r9 { ripRel := true, disp := 185 } live rfl
  rw [show i00 = ⟨.lea .q .r9 { ripRel := true, disp := 185 }, 7⟩ from rfl, h1]
  simp only [writeView_q_eq, Ea.offset, hrip, ite_true]
  have h192 : e.base + BitVec.ofNat 64 7 + 185 = e.base + 192#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h192]

/-! ## Alphabet lookup & byte-store helpers -/

theorem loaded_alphabet_at {base : Val} {mem : Mem} (hload : loaded base mem)
    {k : Nat} (hk : k < 64) :
    mem.read (base + 192#64 + BitVec.ofNat 64 k) = (sextetByte k).toBitVec := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := hload.2 k hk
  rw [show rodataOff + k = 192 + k by rfl] at h
  rw [h, sextetByte_eq k hk]

private theorem get_b_zext8 : ∀ v : BitVec 8,
    (if false = true then Value.readHigh8 (v.setWidth 64) else (v.setWidth 64) &&& Size.b.mask) =
      v.setWidth 64 := by
  decide

theorem mov_b_mem_reg_step (s : Cpu) (live : s.ms = none) (disp : Val) (len : Nat) (v : BitVec 8)
    (hr8 : s.regs.get .r8 = v.setWidth 64) :
    X86.step ⟨.mov .b (.mem { base := some .rdx, disp := disp }) (.reg .r8), len⟩ s =
      { s with
        mem := s.mem.write (s.regs.get .rdx + disp) v,
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h1 := X86.step_mov_mem_reg (len := len) .b { base := some .rdx, disp := disp } .r8 live rfl
  rw [h1]
  have hget : s.getReg .b .r8 = v.setWidth 64 := by
    simp only [Cpu.getReg, hr8, Value.trunc]
    exact get_b_zext8 v
  simp only [ea_base_disp, hget, writeSize_b_eq, setWidth8_setWidth64]

theorem reg_setWidth64_of_lt {s : BitVec 32} :
    s.setWidth 64 = BitVec.ofNat 64 s.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

theorem dataAccess_movzx_base (s : Cpu) (r : GPR) (base : GPR) (disp : Val) (len : Nat) :
    dataAccesses ⟨.movx .zero .d .b r (.mem { base := some base, disp := disp }), len⟩ s =
      some [⟨false, s.regs.get base + disp, 1⟩] := by
  simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem dataAccess_movzx_sib1 (s : Cpu) (r : GPR) (b idx : GPR) (len : Nat) :
    dataAccesses ⟨.movx .zero .d .b r (.mem { base := some b, index := some idx, scale := .s1 }), len⟩ s =
      some [⟨false, s.regs.get b + s.regs.get idx, 1⟩] := by
  have h1 : Scale.s1.toVal = 1#64 := rfl
  simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, h1, Size.bytes]

theorem dataAccess_mov_b_store (s : Cpu) (disp : Val) (r : GPR) (len : Nat) :
    dataAccesses ⟨.mov .b (.mem { base := some .rdx, disp := disp }) (.reg r), len⟩ s =
      some [⟨true, s.regs.get .rdx + disp, 1⟩] := by
  simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

/-! ## Sequential byte-writer abstraction (`writeBytes`) -/

def writeBytes (mem : Mem) (dst : Nat) : List UInt8 → Mem
  | [] => mem
  | b :: rest => writeBytes (mem.write (BitVec.ofNat 64 dst) b.toBitVec) (dst + 1) rest

theorem writeBytes_append (mem : Mem) (dst : Nat) (bs1 bs2 : List UInt8) :
    writeBytes mem dst (bs1 ++ bs2) = writeBytes (writeBytes mem dst bs1) (dst + bs1.length) bs2 := by
  induction bs1 generalizing mem dst with
  | nil => simp [writeBytes]
  | cons b bs1 ih =>
    simp only [List.cons_append, writeBytes, List.length_cons]
    rw [ih, Nat.add_assoc, Nat.add_comm 1 bs1.length]

theorem writeBytes_read_outside (mem : Mem) (dst : Nat) (bs : List UInt8)
    (hfit : Fits dst bs.length) (p : Val) (hp : ¬Within dst bs.length p) :
    (writeBytes mem dst bs).read p = mem.read p := by
  induction bs generalizing mem dst with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons] at hfit hp
    have hrest : Fits (dst + 1) rest.length := by unfold Fits at hfit ⊢; omega
    have hpre : ¬Within (dst + 1) rest.length p := by
      intro hw; apply hp; unfold Within at hw ⊢; omega
    rw [writeBytes, ih _ _ hrest hpre, Mem.read_write_ne]
    intro he
    apply hp
    rw [he, Within, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    omega

theorem writeBytes_read_at (mem : Mem) (dst : Nat) (bs : List UInt8)
    (hfit : Fits dst bs.length) (j : Nat) (hj : j < bs.length) :
    (writeBytes mem dst bs).read (BitVec.ofNat 64 (dst + j)) = bs[j].toBitVec := by
  induction bs generalizing mem dst j with
  | nil => simp at hj
  | cons b rest ih =>
    simp only [List.length_cons] at hfit hj
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero, writeBytes]
      have hout : ¬Within (dst + 1) rest.length (BitVec.ofNat 64 dst) := by
        intro hw
        unfold Within at hw
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)] at hw
        omega
      rw [writeBytes_read_outside _ _ _ (by unfold Fits at hfit ⊢; omega) _ hout]
      exact Mem.read_write_same _ _ _
    | succ k =>
      simp only [List.getElem_cons_succ, writeBytes]
      rw [show dst + (k + 1) = (dst + 1) + k by omega]
      exact ih _ _ (by unfold Fits at hfit ⊢; omega) k (by omega)


/-! ## Trace, `observe`, `dataBytes`, and `closes` helpers -/

open Lantern.Proofs.X86_64.Contract in
theorem observe_append (s : Cpu) (l1 l2 : List Instr) :
    observe s (l1 ++ l2) = observe s l1 ++ observe (l1.foldl (fun st i => X86.step i st) s) l2 := by
  induction l1 generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, observe, List.foldl_cons, ih]

theorem run_end_state {fetch : Cpu → Option Instr} {s f : Cpu} {tr : List (Val × Instr)}
    (h : Run fetch s tr f) :
    (tr.map Prod.snd).foldl (fun st i => X86.step i st) s = f := by
  induction h with
  | nil => rfl
  | step _ _ _ ih => simp [List.map_cons, List.foldl_cons, ih]

theorem run_append_left {fetch : Cpu → Option Instr} {a b c : Cpu}
    {x y : List (Val × Instr)} (hx : Run fetch a x b) (hy : Run fetch b y c) :
    Run fetch a (x ++ y) c :=
  Run.append hx hy

open Lantern.Proofs.X86_64.Contract in
theorem dataBytes_append (e : Env) (w : Bool) (o1 o2 : List (Cpu × Instr)) :
    dataBytes e w (o1 ++ o2) = dataBytes e w o1 ++ dataBytes e w o2 := by
  simp [dataBytes, accessList, List.flatMap_append, List.filter_append]

open Lantern.Proofs.X86_64.Contract in
theorem calls_append (e : Env) (o1 o2 : List (Cpu × Instr)) :
    calls e (o1 ++ o2) = calls e o1 ++ calls e o2 := by
  simp [calls, List.filterMap_append]

open Lantern.Proofs.X86_64.Contract in
theorem closes_append_nonret (d : Nat) {tr1 tr2 : List (Val × Instr)}
    (hnr : ∀ x ∈ tr1, isCall x.2 = false ∧ isReturn x.2 = false) :
    closes d (tr1 ++ tr2) = closes d tr2 := by
  induction tr1 with
  | nil => rfl
  | cons x rest ih =>
    have ⟨hc, hr⟩ := hnr x (by simp)
    simp only [List.cons_append, closes, hr, hc, Bool.false_eq_true, ↓reduceIte]
    exact ih fun y hy => hnr y (by simp [hy])

/-! ## Loop body execution (29 steps) -/

theorem writeBytes_eq_writes4 (mem : Mem) (dst : Nat) (c0 c1 c2 c3 : UInt8) :
    (((mem.write (BitVec.ofNat 64 dst) c0.toBitVec).write
      (BitVec.ofNat 64 dst + 1#64) c1.toBitVec).write
      (BitVec.ofNat 64 dst + 2#64) c2.toBitVec).write
      (BitVec.ofNat 64 dst + 3#64) c3.toBitVec =
    writeBytes mem dst [c0, c1, c2, c3] := by
  simp only [writeBytes]
  rw [show BitVec.ofNat 64 (dst + 1) = BitVec.ofNat 64 dst + 1#64 by rw [BitVec.ofNat_add]]
  rw [show BitVec.ofNat 64 (dst + 1 + 1) = BitVec.ofNat 64 dst + 2#64 by
    rw [show dst + 1 + 1 = dst + 2 by omega, BitVec.ofNat_add]]
  rw [show BitVec.ofNat 64 (dst + 1 + 1 + 1) = BitVec.ofNat 64 dst + 3#64 by
    rw [show dst + 1 + 1 + 1 = dst + 3 by omega, BitVec.ofNat_add]]

theorem writeBytes_eq_writes2 (mem : Mem) (dst : Nat) (c0 c1 : UInt8) :
    (mem.write (BitVec.ofNat 64 dst) c0.toBitVec).write
      (BitVec.ofNat 64 dst + 1#64) c1.toBitVec =
    writeBytes mem dst [c0, c1] := by
  simp only [writeBytes]
  rw [show BitVec.ofNat 64 (dst + 1) = BitVec.ofNat 64 dst + 1#64 by rw [BitVec.ofNat_add]]

theorem writeBytes_eq_writes3 (mem : Mem) (dst : Nat) (c0 c1 c2 : UInt8) :
    ((mem.write (BitVec.ofNat 64 dst) c0.toBitVec).write
      (BitVec.ofNat 64 dst + 1#64) c1.toBitVec).write
      (BitVec.ofNat 64 dst + 2#64) c2.toBitVec =
    writeBytes mem dst [c0, c1, c2] := by
  simp only [writeBytes]
  rw [show BitVec.ofNat 64 (dst + 1) = BitVec.ofNat 64 dst + 1#64 by rw [BitVec.ofNat_add]]
  rw [show BitVec.ofNat 64 (dst + 1 + 1) = BitVec.ofNat 64 dst + 2#64 by
    rw [show dst + 1 + 1 = dst + 2 by omega, BitVec.ofNat_add]]


theorem writeView_d_setWidth64 (old : Val) (w : BitVec 32) :
    Value.writeView .d old (w.setWidth 64) = w.setWidth 64 := by
  ext i hi
  have hm := mask32_bit ⟨i, hi⟩
  simp only [Value.writeView, Value.trunc]
  rw [BitVec.getElem_and, hm, BitVec.getElem_setWidth]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, BitVec.getLsbD_of_ge w i (by omega)]

theorem getReg_q_eq (s : Cpu) (r : GPR) : s.getReg .q r = s.regs.get r := by
  simp [Cpu.getReg]

theorem flags_df_sub (sz : Size) (a b : Val) (fl : Flags) :
    (Flags.sub sz a b fl).df = fl.df := rfl

theorem flags_df_add (sz : Size) (a b : Val) (fl : Flags) :
    (Flags.add sz a b fl).df = fl.df := rfl

theorem flags_df_logic (sz : Size) (r : Val) (ob : Bool) (fl : Flags) :
    (Flags.logic sz r ob fl).df = fl.df := rfl

theorem flags_df_inc (sz : Size) (a : Val) (fl : Flags) :
    (Flags.inc sz a fl).df = fl.df := rfl

theorem flags_df_shift (k : ShiftKind) (sz : Size) (a res : Val) (n : Nat) (o1 o2 o3 : Bool) (fl : Flags) :
    (Flags.shiftFlags k sz a res n o1 o2 o3 fl).df = fl.df := by
  cases k <;> rfl

theorem shiftCount_d_lt32 {c : BitVec 8} (hc : c.toNat < 32) (hpos : 0 < c.toNat) :
    Flags.shiftCount .d c = c.toNat ∧ Flags.shiftCount .d c ≠ 0 := by
  have h0 : Flags.shiftCount .d c = c.toNat % 32 := rfl
  rw [h0, Nat.mod_eq_of_lt hc]
  exact ⟨rfl, by omega⟩

theorem toNat_setWidth64_lt64 {w : BitVec 32} (_hw : w.toNat < 64) :
    (w.setWidth 64) = BitVec.ofNat 64 w.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

theorem sextet0_step (s : Cpu) (r : GPR) (b0 b1 b2 : BitVec 8)
    (hr : s.regs.get r = (((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32).setWidth 64) :
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat
    (Value.writeView .d (s.regs.get r) ((Value.trunc .d (s.getReg .d r)) >>> 18)) =
      BitVec.ofNat 64 (n3 / 2 ^ 18) ∧ n3 / 2 ^ 18 < 64 := by
  intro n3
  let w : BitVec 32 := (b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b2.setWidth 32
  have hw_eq : s.regs.get r = w.setWidth 64 := hr
  have hg : s.getReg .d r = w.setWidth 64 := getReg_d_setWidth64 s r w hw_eq
  rw [hg, hw_eq, shr_d_val]
  have hlt : w.toNat < 2 ^ 24 := pack24_lt b0 b1 b2
  have ⟨hdiv, _⟩ := sextet0_toNat w hlt
  have hn3 : w.toNat = n3 := pack24_toNat b0 b1 b2
  rw [← hn3, ← hdiv]
  exact ⟨toNat_setWidth64_lt64 (by omega), by omega⟩

theorem sextet1_step (b0 b1 b2 : BitVec 8) :
    let w : BitVec 32 := (b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b2.setWidth 32
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat
    Value.writeView .d ((w >>> 12).setWidth 64)
      (Value.trunc .d (((w >>> 12).setWidth 64) &&& Value.trunc .d 63#64)) =
      BitVec.ofNat 64 (n3 / 2 ^ 12 % 64) ∧ n3 / 2 ^ 12 % 64 < 64 := by
  intro w n3
  rw [and_d_63 (w >>> 12)]
  have ⟨hmod, h64⟩ := sextet1_toNat w
  have hn3 : w.toNat = n3 := pack24_toNat b0 b1 b2
  have hsh : ((w >>> 12) &&& 63#32).toNat = n3 / 2 ^ 12 % 64 := by
    rw [← hn3, hmod]
  refine ⟨?_, by rw [hsh] at h64; exact h64⟩
  rw [toNat_setWidth64_lt64 h64, hsh]

theorem sextet2_step (b0 b1 b2 : BitVec 8) :
    let w : BitVec 32 := (b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b2.setWidth 32
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat
    Value.writeView .d ((w >>> 6).setWidth 64)
      (Value.trunc .d (((w >>> 6).setWidth 64) &&& Value.trunc .d 63#64)) =
      BitVec.ofNat 64 (n3 / 2 ^ 6 % 64) ∧ n3 / 2 ^ 6 % 64 < 64 := by
  intro w n3
  rw [and_d_63 (w >>> 6)]
  have ⟨hmod, h64⟩ := sextet2_toNat w
  have hn3 : w.toNat = n3 := pack24_toNat b0 b1 b2
  have hsh : ((w >>> 6) &&& 63#32).toNat = n3 / 2 ^ 6 % 64 := by
    rw [← hn3, hmod]
  refine ⟨?_, by rw [hsh] at h64; exact h64⟩
  rw [toNat_setWidth64_lt64 h64, hsh]

theorem sextet3_step (b0 b1 b2 : BitVec 8) :
    let w : BitVec 32 := (b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b2.setWidth 32
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat
    Value.writeView .d (w.setWidth 64)
      (Value.trunc .d ((w.setWidth 64) &&& Value.trunc .d 63#64)) =
      BitVec.ofNat 64 (n3 % 64) ∧ n3 % 64 < 64 := by
  intro w n3
  rw [and_d_63 w]
  have ⟨hmod, h64⟩ := sextet3_toNat w
  have hn3 : w.toNat = n3 := pack24_toNat b0 b1 b2
  have hsh : (w &&& 63#32).toNat = n3 % 64 := by rw [← hn3, hmod]
  refine ⟨?_, by rw [hsh] at h64; exact h64⟩
  rw [toNat_setWidth64_lt64 h64, hsh]

/-! ## Instruction sequences -/

def body3Instrs : List Instr :=
  [i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26, i2a, i2c, i2f, i34,
   i37, i39, i3c, i3f, i44, i48, i4a, i4d, i50, i55, i59, i5c, i61, i65, i69]

def tail0Instrs : List Instr := [i07, i0b, i6b, i6e, ibe]

def tail1Instrs : List Instr :=
  [i07, i0b, i6b, i6e, i70, i73, i76, i7a, i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7, iab, ibe]

def tail2Instrs : List Instr :=
  [i07, i0b, i6b, i6e, i70, i73, i76, i7a, i7c, i80, i83, i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7, iab, iad, ib0, ib3, ib8, ibb, ibe]

def loopInstrs : Nat → List Instr
  | 0 => []
  | k + 1 => body3Instrs ++ loopInstrs k

def fullInstrs (n : Nat) : List Instr :=
  i00 :: loopInstrs (n / 3) ++
    (if n % 3 = 0 then tail0Instrs else if n % 3 = 1 then tail1Instrs else tail2Instrs)

theorem fullInstrs_length (n : Nat) : (fullInstrs n).length = stepCount n := by
  unfold fullInstrs stepCount
  have hloop : ∀ k, (loopInstrs k).length = 30 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [loopInstrs, List.length_append, ih]
      have hb : body3Instrs.length = 30 := rfl
      omega
  simp only [List.length_cons, List.length_append, hloop]
  by_cases h0 : n % 3 = 0
  · simp [h0, tail0Instrs]; omega
  · by_cases h1 : n % 3 = 1
    · simp [h1, tail1Instrs]; omega
    · simp [h0, h1, tail2Instrs]; omega

private theorem body3_nonret : ∀ i ∈ body3Instrs, isCall i = false ∧ isReturn i = false := by
  decide

private theorem tail0_init_nonret : ∀ i ∈ [i07, i0b, i6b, i6e], isCall i = false ∧ isReturn i = false := by
  decide

private theorem tail1_init_nonret :
    ∀ i ∈ [i07, i0b, i6b, i6e, i70, i73, i76, i7a, i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7, iab],
      isCall i = false ∧ isReturn i = false := by
  decide

private theorem tail2_init_nonret :
    ∀ i ∈ [i07, i0b, i6b, i6e, i70, i73, i76, i7a, i7c, i80, i83, i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7, iab, iad, ib0, ib3, ib8, ibb],
      isCall i = false ∧ isReturn i = false := by
  decide

theorem fullInstrs_closes {tr : List (Val × Instr)} (n : Nat) (h : tr.map Prod.snd = fullInstrs n) :
    Lantern.Proofs.X86_64.Contract.closes 0 tr = true := by
  have hcl : ∀ (l : List (Val × Instr)) (init : List Instr),
      l.map Prod.snd = init ++ [ibe] →
      (∀ i ∈ init, isCall i = false ∧ isReturn i = false) →
      Lantern.Proofs.X86_64.Contract.closes 0 l = true := by
    intro l init hm hnr
    induction l generalizing init with
    | nil => cases init <;> simp at hm
    | cons x rest ih =>
      cases init with
      | nil =>
        simp only [List.nil_append, List.map_cons, List.cons.injEq] at hm
        have hret : isReturn x.2 = true := by rw [hm.1]; rfl
        have hem : rest = [] := by
          cases rest with
          | nil => rfl
          | cons _ _ => simp at hm
        simp [Lantern.Proofs.X86_64.Contract.closes, hret, hem]
      | cons j jrest =>
        simp only [List.cons_append, List.map_cons, List.cons.injEq] at hm
        have ⟨hc, hr⟩ := hnr j (by simp)
        rw [← hm.1] at hc hr
        simp only [Lantern.Proofs.X86_64.Contract.closes, hr, hc, Bool.false_eq_true, ↓reduceIte]
        exact ih jrest hm.2 fun k hk => hnr k (by simp [hk])
  have hloop_nr : ∀ k i, i ∈ loopInstrs k → isCall i = false ∧ isReturn i = false := by
    intro k
    induction k with
    | zero => simp [loopInstrs]
    | succ k ih =>
      intro i hi
      simp only [loopInstrs, List.mem_append] at hi
      rcases hi with h1 | h2
      · exact body3_nonret i h1
      · exact ih i h2
  have hi00 : isCall i00 = false ∧ isReturn i00 = false := by decide
  unfold fullInstrs at h
  by_cases h0 : n % 3 = 0
  · simp only [h0, ↓reduceIte] at h
    refine hcl tr (i00 :: loopInstrs (n / 3) ++ [i07, i0b, i6b, i6e]) ?_ ?_
    · simpa [tail0Instrs, List.append_assoc] using h
    · intro i hi
      rw [List.mem_append] at hi
      rcases hi with ha | hb
      · rw [List.mem_cons] at ha
        rcases ha with rfl | hmem
        · exact hi00
        · exact hloop_nr _ i hmem
      · exact tail0_init_nonret i hb
  · by_cases h1 : n % 3 = 1
    · simp only [↓reduceIte, h1] at h
      refine hcl tr (i00 :: loopInstrs (n / 3) ++ [i07, i0b, i6b, i6e, i70, i73, i76, i7a, i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7, iab]) ?_ ?_
      · simpa [tail1Instrs, List.append_assoc] using h
      · intro i hi
        rw [List.mem_append] at hi
        rcases hi with ha | hb
        · rw [List.mem_cons] at ha
          rcases ha with rfl | hmem
          · exact hi00
          · exact hloop_nr _ i hmem
        · exact tail1_init_nonret i hb
    · simp only [h0, ↓reduceIte, h1] at h
      refine hcl tr (i00 :: loopInstrs (n / 3) ++ [i07, i0b, i6b, i6e, i70, i73, i76, i7a, i7c, i80, i83, i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7, iab, iad, ib0, ib3, ib8, ibb]) ?_ ?_
      · simpa [tail2Instrs, List.append_assoc] using h
      · intro i hi
        rw [List.mem_append] at hi
        rcases hi with ha | hb
        · rw [List.mem_cons] at ha
          rcases ha with rfl | hmem
          · exact hi00
          · exact hloop_nr _ i hmem
        · exact tail2_init_nonret i hb

theorem run_closes_unique {fetch : Cpu → Option Instr} :
    ∀ {tr1 tr2 : List (Val × Instr)} {s f1 f2 : Cpu} {d : Nat},
      Run fetch s tr1 f1 → Run fetch s tr2 f2 →
      Lantern.Proofs.X86_64.Contract.closes d tr1 = true →
      Lantern.Proofs.X86_64.Contract.closes d tr2 = true →
      tr1 = tr2 ∧ f1 = f2
  | [], _, _, _, _, _, _, _, hc1, _ => by simp [Lantern.Proofs.X86_64.Contract.closes] at hc1
  | _, [], _, _, _, _, _, _, _, hc2 => by simp [Lantern.Proofs.X86_64.Contract.closes] at hc2
  | (_, i1) :: rest1, (_, i2) :: rest2, s, f1, f2, d,
    .step _ hf1 rrest1, .step _ hf2 rrest2, hc1, hc2 => by
      have hi : i1 = i2 := Option.some.inj (hf1.symm.trans hf2)
      subst hi
      simp only [Lantern.Proofs.X86_64.Contract.closes] at hc1 hc2
      by_cases hret : isReturn i1 = true
      · simp only [hret, ↓reduceIte] at hc1 hc2
        cases d with
        | zero =>
          simp only [List.isEmpty_iff] at hc1 hc2
          subst hc1; subst hc2
          cases rrest1; cases rrest2
          exact ⟨rfl, rfl⟩
        | succ d' =>
          have ⟨hr, hf⟩ := run_closes_unique rrest1 rrest2 hc1 hc2
          exact ⟨congrArg _ hr, hf⟩
      · have hretf : isReturn i1 = false := Bool.eq_false_iff.mpr hret
        simp only [hretf, Bool.false_eq_true, ↓reduceIte] at hc1 hc2
        by_cases hcall : isCall i1 = true
        · simp only [hcall, ↓reduceIte] at hc1 hc2
          have ⟨hr, hf⟩ := run_closes_unique rrest1 rrest2 hc1 hc2
          exact ⟨congrArg _ hr, hf⟩
        · have hcallf : isCall i1 = false := Bool.eq_false_iff.mpr hcall
          simp only [hcallf, Bool.false_eq_true, ↓reduceIte] at hc1 hc2
          have ⟨hr, hf⟩ := run_closes_unique rrest1 rrest2 hc1 hc2
          exact ⟨congrArg _ hr, hf⟩

/-! ## Abstract single-instruction step helpers -/

private theorem add_off (b : Val) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem add_ofNat_3 (x : Nat) : BitVec.ofNat 64 x + 3#64 = BitVec.ofNat 64 (x + 3) := by
  rw [← BitVec.ofNat_add]

private theorem add_ofNat_4 (x : Nat) : BitVec.ofNat 64 x + 4#64 = BitVec.ofNat 64 (x + 4) := by
  rw [← BitVec.ofNat_add]

private theorem add_ofNat_2 (x : Nat) : BitVec.ofNat 64 x + 2#64 = BitVec.ofNat 64 (x + 2) := by
  rw [← BitVec.ofNat_add]

private theorem add_ofNat_1 (x : Nat) : BitVec.ofNat 64 x + 1#64 = BitVec.ofNat 64 (x + 1) := by
  rw [← BitVec.ofNat_add]

private theorem sub_ofNat_3 (x : Nat) (hx : 3 ≤ x) (hlt : x < 2 ^ 64) :
    BitVec.ofNat 64 x - 3#64 = BitVec.ofNat 64 (x - 3) := by
  apply BitVec.eq_of_toNat_eq
  have h3 : (3#64 : Val).toNat = 3 := rfl
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, h3]
  rw [Nat.mod_eq_of_lt hlt]
  conv => rhs; rw [Nat.mod_eq_of_lt (by omega)]
  rw [show 2 ^ 64 - 3 + x = 2 ^ 64 + (x - 3) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem within_add_lt (dst len j : Nat) (hfit : Fits dst len) (hj : j < len) :
    Within dst len (BitVec.ofNat 64 dst + BitVec.ofNat 64 j) := by
  rw [← BitVec.ofNat_add]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem step_shl_d_16 (s : Cpu) (live : s.ms = none) (b0 : BitVec 8)
    (hrax : s.regs.get .rax = b0.setWidth 64) :
    ∃ fl orc, X86.step i10 s =
      { s with
        regs := s.regs.set .rax ((b0.setWidth 32 <<< 16).setWidth 64),
        flags := fl, oracle := orc, rip := s.rip + 3#64 } ∧ fl.df = s.flags.df := by
  have hsc : Flags.shiftCount .d 16 = 16 ∧ Flags.shiftCount .d 16 ≠ 0 :=
    shiftCount_d_lt32 (by decide) (by decide)
  have h := X86.step_shift_reg_nonzero (s := s) (len := 3) .shl .d .rax 16 live hsc.2
  rw [show i10 = ⟨.shift .shl .d (.reg .rax) (.imm8 16), 3⟩ from rfl, h]
  simp only [hsc.1, Cpu.getReg, Bool.false_eq_true, ↓reduceIte, hrax, shl_d_16]
  exact ⟨_, _, rfl, flags_df_shift _ _ _ _ _ _ _ _ _⟩

private theorem step_shl_d_8 (s : Cpu) (live : s.ms = none) (b1 : BitVec 8)
    (hrcx : s.regs.get .rcx = b1.setWidth 64) :
    ∃ fl orc, X86.step i17 s =
      { s with
        regs := s.regs.set .rcx ((b1.setWidth 32 <<< 8).setWidth 64),
        flags := fl, oracle := orc, rip := s.rip + 3#64 } ∧ fl.df = s.flags.df := by
  have hsc : Flags.shiftCount .d 8 = 8 ∧ Flags.shiftCount .d 8 ≠ 0 :=
    shiftCount_d_lt32 (by decide) (by decide)
  have h := X86.step_shift_reg_nonzero (s := s) (len := 3) .shl .d .rcx 8 live hsc.2
  rw [show i17 = ⟨.shift .shl .d (.reg .rcx) (.imm8 8), 3⟩ from rfl, h]
  simp only [hsc.1, Cpu.getReg, Bool.false_eq_true, ↓reduceIte, hrcx, shl_d_8]
  exact ⟨_, _, rfl, flags_df_shift _ _ _ _ _ _ _ _ _⟩

private theorem step_or_d_rax_rcx (s : Cpu) (live : s.ms = none) (w1 w2 : BitVec 32)
    (hrax : s.regs.get .rax = w1.setWidth 64) (hrcx : s.regs.get .rcx = w2.setWidth 64) :
    ∃ fl orc, X86.step i1a s =
      { s with
        regs := s.regs.set .rax ((w1 ||| w2).setWidth 64),
        flags := fl, oracle := orc, rip := s.rip + 2#64 } ∧ fl.df = s.flags.df := by
  have h := X86.step_or_reg_reg (s := s) (len := 2) .d .rax .rcx live
  rw [show i1a = ⟨.bin .or .d (.reg .rax) (.reg .rcx), 2⟩ from rfl, h]
  simp only [Cpu.getReg, Bool.false_eq_true, ↓reduceIte, hrax, hrcx, trunc_d_setWidth64, or_d_setWidth]
  exact ⟨_, _, rfl, flags_df_logic _ _ _ _⟩

private theorem step_mov_d_rcx_rax (s : Cpu) (live : s.ms = none) (len : Nat) (w : BitVec 32)
    (hrax : s.regs.get .rax = w.setWidth 64) :
    X86.step ⟨.mov .d (.reg .rcx) (.reg .rax), len⟩ s =
      { s with regs := s.regs.set .rcx (w.setWidth 64), rip := s.rip + BitVec.ofNat 64 len } := by
  have h := X86.step_mov_reg_reg (s := s) (len := len) .d .rcx .rax live
  rw [h, getReg_d_setWidth64 s .rax w hrax, writeView_d_setWidth64]

private theorem step_shr_d_rcx (s : Cpu) (live : s.ms = none) (c : BitVec 8) (len : Nat)
    (hc1 : c.toNat < 32) (hc2 : 0 < c.toNat) (w : BitVec 32)
    (hrcx : s.regs.get .rcx = w.setWidth 64) :
    ∃ fl orc, X86.step ⟨.shift .shr .d (.reg .rcx) (.imm8 c), len⟩ s =
      { s with
        regs := s.regs.set .rcx ((w >>> c.toNat).setWidth 64),
        flags := fl, oracle := orc, rip := s.rip + BitVec.ofNat 64 len } ∧ fl.df = s.flags.df := by
  have hsc := shiftCount_d_lt32 hc1 hc2
  have h := X86.step_shift_reg_nonzero (s := s) (len := len) .shr .d .rcx c live hsc.2
  rw [h]
  simp only [hsc.1, getReg_d_setWidth64 s .rcx w hrcx, hrcx, shr_d_val]
  exact ⟨_, _, rfl, flags_df_shift _ _ _ _ _ _ _ _ _⟩

private theorem step_shr_d_rax (s : Cpu) (live : s.ms = none) (c : BitVec 8) (len : Nat)
    (hc1 : c.toNat < 32) (hc2 : 0 < c.toNat) (w : BitVec 32)
    (hrax : s.regs.get .rax = w.setWidth 64) :
    ∃ fl orc, X86.step ⟨.shift .shr .d (.reg .rax) (.imm8 c), len⟩ s =
      { s with
        regs := s.regs.set .rax ((w >>> c.toNat).setWidth 64),
        flags := fl, oracle := orc, rip := s.rip + BitVec.ofNat 64 len } ∧ fl.df = s.flags.df := by
  have hsc := shiftCount_d_lt32 hc1 hc2
  have h := X86.step_shift_reg_nonzero (s := s) (len := len) .shr .d .rax c live hsc.2
  rw [h]
  simp only [hsc.1, getReg_d_setWidth64 s .rax w hrax, hrax, shr_d_val]
  exact ⟨_, _, rfl, flags_df_shift _ _ _ _ _ _ _ _ _⟩

private theorem step_and_d_63 (s : Cpu) (live : s.ms = none) (r : GPR) (len : Nat) (w : BitVec 32)
    (hr : s.regs.get r = w.setWidth 64) :
    ∃ fl orc, X86.step ⟨.bin .and .d (.reg r) (.imm 63), len⟩ s =
      { s with
        regs := s.regs.set r ((w &&& 63#32).setWidth 64),
        flags := fl, oracle := orc, rip := s.rip + BitVec.ofNat 64 len } ∧ fl.df = s.flags.df := by
  have h := X86.step_and_reg_op (s := s) (len := len) .d r false (.imm 63) live (by decide)
  rw [h]
  have h63 : (63 : Val) = 63#64 := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, X86.Cpu.readOperand, Cpu.getReg, hr, trunc_d_setWidth64, h63, and_d_63]
  exact ⟨_, _, rfl, flags_df_logic _ _ _ _⟩

private theorem step_movzx_d_b_base0 {s : Cpu} (live : s.ms = none) (r base : GPR) (len : Nat) :
    X86.step ⟨.movx .zero .d .b r (.mem { base := some base }), len⟩ s =
      { s with
        regs := s.regs.set r ((s.mem.read (s.regs.get base)).setWidth 64),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_movzx_d_b s live r { base := some base } len rfl
  rw [h, ea_base0]

private theorem step_movzx_d_b_base_disp {s : Cpu} (live : s.ms = none)
    (r base : GPR) (disp : Val) (len : Nat) :
    X86.step ⟨.movx .zero .d .b r (.mem { base := some base, disp := disp }), len⟩ s =
      { s with
        regs := s.regs.set r ((s.mem.read (s.regs.get base + disp)).setWidth 64),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_movzx_d_b s live r { base := some base, disp := disp } len rfl
  rw [h, ea_base_disp]

private theorem step_lookup_r8 (s : Cpu) (live : s.ms = none) {base : Val} (hload : loaded base s.mem)
    (idx : GPR) (k : Nat) (hk : k < 64)
    (hr9 : s.regs.get .r9 = base + 192#64) (hidx : s.regs.get idx = BitVec.ofNat 64 k) :
    X86.step ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some idx, scale := .s1 }), 5⟩ s =
      { s with regs := s.regs.set .r8 ((sextetByte k).toBitVec.setWidth 64), rip := s.rip + 5#64 } := by
  have h := step_movzx_d_b s live .r8 { base := some .r9, index := some idx, scale := .s1 } 5 rfl
  rw [h, ea_sib1, hr9, hidx, loaded_alphabet_at hload hk]

private theorem step_add_q_reg_imm (s : Cpu) (live : s.ms = none) (r : GPR) (c : Nat) (x : Nat)
    (hr : s.regs.get r = BitVec.ofNat 64 x) :
    ∃ fl, X86.step ⟨.bin .add .q (.reg r) (.imm (BitVec.ofNat 64 c)), 4⟩ s =
      { s with
        regs := s.regs.set r (BitVec.ofNat 64 (x + c)),
        flags := fl, rip := s.rip + 4#64 } ∧ fl.df = s.flags.df := by
  have h := step_add_reg_imm (s := s) (len := 4) .q r (BitVec.ofNat 64 c) live
  rw [h]
  simp only [getReg_q_eq, hr, add_q_imm_val, ← BitVec.ofNat_add]
  exact ⟨_, rfl, flags_df_add _ _ _ _⟩

private theorem step_sub_q_rsi_3 (s : Cpu) (live : s.ms = none) (x : Nat) (hx : 3 ≤ x) (hlt : x < 2 ^ 64)
    (hr : s.regs.get .rsi = BitVec.ofNat 64 x) :
    ∃ fl, X86.step i26 s =
      { s with
        regs := s.regs.set .rsi (BitVec.ofNat 64 (x - 3)),
        flags := fl, rip := s.rip + 4#64 } ∧ fl.df = s.flags.df := by
  have h := X86.step_sub_reg_imm (s := s) (len := 4) .q .rsi 3 live
  rw [show i26 = ⟨.bin .sub .q (.reg .rsi) (.imm 3), 4⟩ from rfl, h]
  have h3 : (3 : Val) = BitVec.ofNat 64 3 := rfl
  simp only [getReg_q_eq, hr, h3, sub_q_imm_val, sub_ofNat_3 _ hx hlt]
  exact ⟨_, rfl, flags_df_sub _ _ _ _⟩

private theorem step_jmp_rel_canon (s : Cpu) (live : s.ms = none) (d : Val) (len : Nat)
    (hc : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    X86.step ⟨.jmp (.rel d), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + d } :=
  X86.step_jmp_rel d live hc

private theorem dataBytes_step (e : Lantern.Proofs.X86_64.Contract.Env) (w : Bool)
    (s : Cpu) (i : Instr) (rest : List (Cpu × Instr)) :
    Lantern.Proofs.X86_64.Contract.dataBytes e w ((s, i) :: rest) =
      Lantern.Proofs.X86_64.Contract.dataBytes e w [(s, i)] ++
      Lantern.Proofs.X86_64.Contract.dataBytes e w rest := by
  simpa using dataBytes_append e w [(s, i)] rest

private theorem dataBytes_nil_access (e : Lantern.Proofs.X86_64.Contract.Env) (w : Bool)
    (s : Cpu) (i : Instr) (h : dataAccesses i s = some []) :
    Lantern.Proofs.X86_64.Contract.dataBytes e w [(s, i)] = [] := by
  simp [Lantern.Proofs.X86_64.Contract.dataBytes, Lantern.Proofs.X86_64.Contract.accessList,
    Lantern.Proofs.X86_64.Contract.accessOf, h]

private theorem dataBytes_read1 (e : Lantern.Proofs.X86_64.Contract.Env)
    (s : Cpu) (i : Instr) (p : Val) (h : dataAccesses i s = some [⟨false, p, 1⟩]) :
    Lantern.Proofs.X86_64.Contract.dataBytes e false [(s, i)] =
      ([p].filter fun q => !decide (Lantern.Proofs.X86_64.Contract.stack e q) &&
        !decide (Lantern.Proofs.X86_64.Contract.code e q)) ∧
    Lantern.Proofs.X86_64.Contract.dataBytes e true [(s, i)] = [] := by
  simp [Lantern.Proofs.X86_64.Contract.dataBytes, Lantern.Proofs.X86_64.Contract.accessList,
    Lantern.Proofs.X86_64.Contract.accessOf, h, DataAccess.addresses]

private theorem dataBytes_write1 (e : Lantern.Proofs.X86_64.Contract.Env)
    (s : Cpu) (i : Instr) (p : Val) (h : dataAccesses i s = some [⟨true, p, 1⟩]) :
    Lantern.Proofs.X86_64.Contract.dataBytes e false [(s, i)] = [] ∧
    Lantern.Proofs.X86_64.Contract.dataBytes e true [(s, i)] =
      ([p].filter fun q => !decide (Lantern.Proofs.X86_64.Contract.stack e q) &&
        !decide (Lantern.Proofs.X86_64.Contract.code e q)) := by
  simp [Lantern.Proofs.X86_64.Contract.dataBytes, Lantern.Proofs.X86_64.Contract.accessList,
    Lantern.Proofs.X86_64.Contract.accessOf, h, DataAccess.addresses]

private theorem code_alphabet_at (e : Lantern.Proofs.X86_64.Contract.Env)
    (htext : e.textSize = textSize) (k : Nat) (hk : k < 64) :
    Lantern.Proofs.X86_64.Contract.code e (e.base + 192#64 + BitVec.ofNat 64 k) := by
  unfold Lantern.Proofs.X86_64.Contract.code
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [BitVec.add_comm e.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), htext]
  have h256 : textSize = 256 := rfl
  omega

private theorem dataBytes_rodata_read (e : Lantern.Proofs.X86_64.Contract.Env)
    (htext : e.textSize = textSize) (s : Cpu) (i : Instr) (k : Nat) (hk : k < 64)
    (h : dataAccesses i s = some [⟨false, e.base + 192#64 + BitVec.ofNat 64 k, 1⟩]) :
    Lantern.Proofs.X86_64.Contract.dataBytes e false [(s, i)] = [] ∧
    Lantern.Proofs.X86_64.Contract.dataBytes e true [(s, i)] = [] := by
  have ⟨hr, hw⟩ := dataBytes_read1 e s i _ h
  have hc := code_alphabet_at e htext k hk
  refine ⟨?_, hw⟩
  simp only [hr, List.filter_cons, decide_eq_true hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil]

private theorem body3_pack (e : Lantern.Proofs.X86_64.Contract.Env) (m : Memory) (s : Cpu)
    (src rem dst : Nat)
    (hrem : 3 ≤ rem) (hrem64 : rem < 2 ^ 64)
    (live : s.ms = none) (hvalid : validBase e.base) (hload : loaded e.base s.mem)
    (hrip : s.rip = e.base + 7#64)
    (hrdi : s.regs.get .rdi = BitVec.ofNat 64 src)
    (hrsi : s.regs.get .rsi = BitVec.ofNat 64 rem)
    (hrdx : s.regs.get .rdx = BitVec.ofNat 64 dst)
    (hr9 : s.regs.get .r9 = e.base + 192#64)
    (hm0 : s.mem.read (BitVec.ofNat 64 src) = (byteAt m src).toBitVec)
    (hm1 : s.mem.read (BitVec.ofNat 64 (src + 1)) = (byteAt m (src + 1)).toBitVec)
    (hm2 : s.mem.read (BitVec.ofNat 64 (src + 2)) = (byteAt m (src + 2)).toBitVec) :
    let b0 := (byteAt m src).toBitVec
    let b1 := (byteAt m (src + 1)).toBitVec
    let b2 := (byteAt m (src + 2)).toBitVec
    let w : BitVec 32 := (b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b2.setWidth 32
    let s1 := ([i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26].foldl (fun st i => X86.step i st) s)
    ∃ tr, Run (fetch e.base) s tr s1 ∧
      tr.map Prod.snd = [i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26] ∧
      s1.ms = none ∧ s1.mem = s.mem ∧ s1.rip = e.base + 0x2a#64 ∧
      s1.flags.df = s.flags.df ∧
      s1.regs.get .rax = w.setWidth 64 ∧
      s1.regs.get .rdi = BitVec.ofNat 64 (src + 3) ∧
      s1.regs.get .rsi = BitVec.ofNat 64 (rem - 3) ∧
      s1.regs.get .rdx = BitVec.ofNat 64 dst ∧
      s1.regs.get .r9 = e.base + 192#64 ∧
      s1.regs.get .rsp = s.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s1.regs.get g = s.regs.get g) ∧
      (∀ x ∈ Lantern.Proofs.X86_64.Contract.observe s [i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26],
        x.1.regs.get .rsp = s.regs.get .rsp) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e false
        (Lantern.Proofs.X86_64.Contract.observe s [i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26]) =
        ([BitVec.ofNat 64 src, BitVec.ofNat 64 (src + 1), BitVec.ofNat 64 (src + 2)].filter fun q =>
          !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e true
        (Lantern.Proofs.X86_64.Contract.observe s [i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26]) = [] := by
  intro b0 b1 b2 w s1
  -- 1. i07
  have hs0 : X86.step i07 s = { s with flags := Flags.sub .q (s.regs.get .rsi) (Value.trunc .q 3#64) s.flags, rip := e.base + 0x0b#64 } := by
    have h := X86.step_cmp_reg_imm (s := s) (len := 4) .q .rsi 3 live
    rw [show i07 = ⟨.bin .cmp .q (.reg .rsi) (.imm 3), 4⟩ from rfl, h, getReg_q_eq, hrip, add_off]; rfl
  -- 2. i0b
  have hcf0 : (Flags.sub .q (s.regs.get .rsi) (Value.trunc .q 3#64) s.flags).cf = false := by
    rw [hrsi, cmp_q_cf_lt _ 3 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem64, decide_eq_false_iff_not]; omega
  have hs1 : X86.step i0b (X86.step i07 s) = { X86.step i07 s with rip := e.base + 0x0d#64 } := by
    rw [hs0]
    have hc : Cc.b.eval ({ s with flags := Flags.sub .q (s.regs.get .rsi) (Value.trunc .q 3#64) s.flags, rip := e.base + 0x0b#64 } : Cpu).flags = false := by
      simp only [Cc.eval]; exact hcf0
    have h := X86.step_jcc (s := { s with flags := Flags.sub .q (s.regs.get .rsi) (Value.trunc .q 3#64) s.flags, rip := e.base + 0x0b#64 })
      (len := 2) .b 0x5e live (by intro ht; rw [hc] at ht; contradiction)
    rw [show i0b = ⟨.jcc .b 0x5e, 2⟩ from rfl, h, hc]; simp [add_off]
  -- 3. i0d
  have hs2 : X86.step i0d (X86.step i0b (X86.step i07 s)) =
      { s with
        regs := s.regs.set .rax (b0.setWidth 64),
        flags := Flags.sub .q (s.regs.get .rsi) (Value.trunc .q 3#64) s.flags,
        rip := e.base + 0x10#64 } := by
    have h := step_movzx_d_b_base0 (s := X86.step i0b (X86.step i07 s)) (by rw [hs1, hs0]; exact live) .rax .rdi 3
    rw [show i0d = ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩ from rfl, h, hs1, hs0]
    simp [hrdi, hm0, add_off]; rfl
  -- 4. i10
  have ⟨fl3, orc3, hs3, hdf3⟩ := step_shl_d_16 (X86.step i0d (X86.step i0b (X86.step i07 s)))
    (by rw [hs2]; exact live) b0 (by rw [hs2]; simp)
  have hs3' : X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s))) =
      { s with regs := s.regs.set .rax ((b0.setWidth 32 <<< 16).setWidth 64), flags := fl3, oracle := orc3, rip := e.base + 0x13#64 } := by
    rw [hs3, hs2]; simp [add_off]
  -- 5. i13
  have hs4 : X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))) =
      { s with regs := (s.regs.set .rax ((b0.setWidth 32 <<< 16).setWidth 64)).set .rcx (b1.setWidth 64), flags := fl3, oracle := orc3, rip := e.base + 0x17#64 } := by
    have h := step_movzx_d_b_base_disp (s := X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s))))
      (by rw [hs3']; exact live) .rcx .rdi 1 4
    rw [show i13 = ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 1 }), 4⟩ from rfl, h, hs3']
    simp [hrdi, ← BitVec.ofNat_add, hm1, add_off]; rfl
  -- 6. i17
  have ⟨fl5, orc5, hs5, hdf5⟩ := step_shl_d_8 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))))
    (by rw [hs4]; exact live) b1 (by rw [hs4]; simp)
  have hs5' : X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s))))) =
      { s with regs := (s.regs.set .rax ((b0.setWidth 32 <<< 16).setWidth 64)).set .rcx ((b1.setWidth 32 <<< 8).setWidth 64), flags := fl5, oracle := orc5, rip := e.base + 0x1a#64 } := by
    rw [hs5, hs4]; simp [add_off]
  -- 7. i1a
  have ⟨fl6, orc6, hs6, hdf6⟩ := step_or_d_rax_rcx (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))))) (by rw [hs5']; exact live) (b0.setWidth 32 <<< 16) (b1.setWidth 32 <<< 8)
    (by rw [hs5']; simp) (by rw [hs5']; simp)
  have hs6' : X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))))) =
      { s with regs := ((s.regs.set .rax ((b0.setWidth 32 <<< 16).setWidth 64)).set .rcx ((b1.setWidth 32 <<< 8).setWidth 64)).set .rax (((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)).setWidth 64), flags := fl6, oracle := orc6, rip := e.base + 0x1c#64 } := by
    rw [hs6, hs5']; simp [add_off]
  -- 8. i1c
  have hs7 : X86.step i1c (X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s))))))) =
      { s with regs := (((s.regs.set .rax ((b0.setWidth 32 <<< 16).setWidth 64)).set .rcx ((b1.setWidth 32 <<< 8).setWidth 64)).set .rax (((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)).setWidth 64)).set .rcx (b2.setWidth 64), flags := fl6, oracle := orc6, rip := e.base + 0x20#64 } := by
    have h := step_movzx_d_b_base_disp (s := X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))))))
      (by rw [hs6']; exact live) .rcx .rdi 2 4
    rw [show i1c = ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 2 }), 4⟩ from rfl, h, hs6']
    simp [hrdi, ← BitVec.ofNat_add, hm2, add_off]; rfl
  -- 9. i20
  have ⟨fl8, orc8, hs8, hdf8⟩ := step_or_d_rax_rcx (X86.step i1c (X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))))))) (by rw [hs7]; exact live) ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) (b2.setWidth 32)
    (by rw [hs7]; simp) (by rw [hs7]; simp)
  have hs8' : X86.step i20 (X86.step i1c (X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))))))) =
      { s with regs := ((((s.regs.set .rax ((b0.setWidth 32 <<< 16).setWidth 64)).set .rcx ((b1.setWidth 32 <<< 8).setWidth 64)).set .rax (((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)).setWidth 64)).set .rcx (b2.setWidth 64)).set .rax (w.setWidth 64), flags := fl8, oracle := orc8, rip := e.base + 0x22#64 } := by
    have hi20 : i20 = i1a := rfl
    rw [hi20, hs8, hs7]; simp [w, add_off]
  -- 10. i22
  have ⟨fl9, hs9, hdf9⟩ := step_add_q_reg_imm (X86.step i20 (X86.step i1c (X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s))))))))) (by rw [hs8']; exact live) .rdi 3 src (by rw [hs8']; simp [hrdi])
  have hs9' : X86.step i22 (X86.step i20 (X86.step i1c (X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s))))))))) =
      { s with regs := (((((s.regs.set .rax ((b0.setWidth 32 <<< 16).setWidth 64)).set .rcx ((b1.setWidth 32 <<< 8).setWidth 64)).set .rax (((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)).setWidth 64)).set .rcx (b2.setWidth 64)).set .rax (w.setWidth 64)).set .rdi (BitVec.ofNat 64 (src + 3)), flags := fl9, oracle := orc8, rip := e.base + 0x26#64 } := by
    have hi22 : i22 = ⟨.bin .add .q (.reg .rdi) (.imm (BitVec.ofNat 64 3)), 4⟩ := rfl
    rw [hi22, hs9, hs8']; simp [add_off]
  -- 11. i26
  have ⟨fl10, hs10, hdf10⟩ := step_sub_q_rsi_3 (X86.step i22 (X86.step i20 (X86.step i1c (X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))))))))) (by rw [hs9']; exact live) rem hrem hrem64 (by rw [hs9']; simp [hrsi])
  have hs10' : s1 = { s with regs := ((((((s.regs.set .rax ((b0.setWidth 32 <<< 16).setWidth 64)).set .rcx ((b1.setWidth 32 <<< 8).setWidth 64)).set .rax (((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)).setWidth 64)).set .rcx (b2.setWidth 64)).set .rax (w.setWidth 64)).set .rdi (BitVec.ofNat 64 (src + 3))).set .rsi (BitVec.ofNat 64 (rem - 3)), flags := fl10, oracle := orc8, rip := e.base + 0x2a#64 } := by
    change X86.step i26 _ = _
    rw [hs10, hs9']; simp [add_off]
  have hdf : fl10.df = s.flags.df := by
    rw [hdf10, hs9']; rw [hdf9, hs8']; rw [hdf8, hs7]; rw [hdf6, hs5']; rw [hdf5, hs4]; rw [hdf3, hs2]; rfl
  -- Data access proofs
  have hobs0 : dataAccesses i07 s = some [] := rfl
  have hobs1 : dataAccesses i0b (X86.step i07 s) = some [] := rfl
  have hobs2 : dataAccesses i0d (X86.step i0b (X86.step i07 s)) = some [⟨false, BitVec.ofNat 64 src, 1⟩] := by
    rw [show i0d = ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩ from rfl, dataAccess_movzx_base, hs1, hs0]
    simp [hrdi]
  have hobs3 : dataAccesses i10 (X86.step i0d (X86.step i0b (X86.step i07 s))) = some [] := rfl
  have hobs4 : dataAccesses i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))) = some [⟨false, BitVec.ofNat 64 (src + 1), 1⟩] := by
    rw [show i13 = ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 1 }), 4⟩ from rfl, dataAccess_movzx_base, hs3']
    simp [hrdi, ← BitVec.ofNat_add]
  have hobs5 : dataAccesses i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s))))) = some [] := rfl
  have hobs6 : dataAccesses i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))))) = some [] := rfl
  have hobs7 : dataAccesses i1c (X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s))))))) = some [⟨false, BitVec.ofNat 64 (src + 2), 1⟩] := by
    rw [show i1c = ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 2 }), 4⟩ from rfl, dataAccess_movzx_base, hs6']
    simp [hrdi, ← BitVec.ofNat_add]
  have hobs8 : dataAccesses i20 (X86.step i1c (X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))))))) = some [] := rfl
  have hobs9 : dataAccesses i22 (X86.step i20 (X86.step i1c (X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s))))))))) = some [] := rfl
  have hobs10 : dataAccesses i26 (X86.step i22 (X86.step i20 (X86.step i1c (X86.step i1a (X86.step i17 (X86.step i13 (X86.step i10 (X86.step i0d (X86.step i0b (X86.step i07 s)))))))))) = some [] := rfl
  have ⟨tr, hrun, hmap⟩ : ∃ tr, Run (fetch e.base) s tr s1 ∧
      tr.map Prod.snd = [i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26] := by
    constructor
    constructor
    · exact run_step_at live hvalid hload hrip (by decide) d07 (by decide) <|
      run_step_at (by rw [hs0]; exact live) hvalid (by rw [hs0]; exact hload) (by rw [hs0]) (by decide) d0b (by decide) <|
      run_step_at (by rw [hs1, hs0]; exact live) hvalid (by rw [hs1, hs0]; exact hload) (by rw [hs1]) (by decide) d0d (by decide) <|
      run_step_at (by rw [hs2]; exact live) hvalid (by rw [hs2]; exact hload) (by rw [hs2]) (by decide) d10 (by decide) <|
      run_step_at (by rw [hs3']; exact live) hvalid (by rw [hs3']; exact hload) (by rw [hs3']) (by decide) d13 (by decide) <|
      run_step_at (by rw [hs4]; exact live) hvalid (by rw [hs4]; exact hload) (by rw [hs4]) (by decide) d17 (by decide) <|
      run_step_at (by rw [hs5']; exact live) hvalid (by rw [hs5']; exact hload) (by rw [hs5']) (by decide) d1a (by decide) <|
      run_step_at (by rw [hs6']; exact live) hvalid (by rw [hs6']; exact hload) (by rw [hs6']) (by decide) d1c (by decide) <|
      run_step_at (by rw [hs7]; exact live) hvalid (by rw [hs7]; exact hload) (by rw [hs7]) (by decide) d20 (by decide) <|
      run_step_at (by rw [hs8']; exact live) hvalid (by rw [hs8']; exact hload) (by rw [hs8']) (by decide) d22 (by decide) <|
      run_step_at (by rw [hs9']; exact live) hvalid (by rw [hs9']; exact hload) (by rw [hs9']) (by decide) d26 (by decide)
        (Run.nil _)
    · rfl
  refine ⟨tr, hrun, hmap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs10']; exact live
  · rw [hs10']
  · rw [hs10']
  · rw [hs10']; exact hdf
  · rw [hs10']; simp
  · rw [hs10']; simp
  · rw [hs10']; simp
  · rw [hs10']; simp [hrdx]
  · rw [hs10']; simp [hr9]
  · rw [hs10']; simp
  · intro g hg; rw [hs10']; simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x hx
    simp only [Lantern.Proofs.X86_64.Contract.observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [hs0]
    · rw [hs1, hs0]
    · rw [hs2]; simp
    · rw [hs3']; simp
    · rw [hs4]; simp
    · rw [hs5']; simp
    · rw [hs6']; simp
    · rw [hs7]; simp
    · rw [hs8']; simp
    · rw [hs9']; simp
  · simp only [Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ hobs0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ hobs1, List.nil_append]
    rw [dataBytes_step, (dataBytes_read1 e _ _ _ hobs2).1]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ hobs3, List.nil_append]
    rw [dataBytes_step, (dataBytes_read1 e _ _ _ hobs4).1]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ hobs5, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ hobs6, List.nil_append]
    rw [dataBytes_step, (dataBytes_read1 e _ _ _ hobs7).1]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ hobs8, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ hobs9, List.nil_append]
    rw [dataBytes_nil_access e false _ _ hobs10, List.append_nil]
    simp [← List.filter_append]
  · simp only [Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ hobs0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ hobs1, List.nil_append]
    rw [dataBytes_step, (dataBytes_read1 e _ _ _ hobs2).2, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ hobs3, List.nil_append]
    rw [dataBytes_step, (dataBytes_read1 e _ _ _ hobs4).2, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ hobs5, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ hobs6, List.nil_append]
    rw [dataBytes_step, (dataBytes_read1 e _ _ _ hobs7).2, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ hobs8, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ hobs9, List.nil_append]
    rw [dataBytes_nil_access e true _ _ hobs10]


private theorem step_mov_b_rdx (s : Cpu) (live : s.ms = none) (disp : Val) (len : Nat) (v : BitVec 8)
    (hr8 : s.regs.get .r8 = v.setWidth 64) :
    X86.step ⟨.mov .b (.mem { base := some .rdx, disp := disp }) (.reg .r8), len⟩ s =
      { s with mem := s.mem.write (s.regs.get .rdx + disp) v, rip := s.rip + BitVec.ofNat 64 len } :=
  mov_b_mem_reg_step s live disp len v hr8

private theorem dataAccess_mov_rdx (s : Cpu) (disp : Val) (len : Nat) :
    dataAccesses ⟨.mov .b (.mem { base := some .rdx, disp := disp }) (.reg .r8), len⟩ s =
      some [⟨true, s.regs.get .rdx + disp, 1⟩] := by
  simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

private theorem dataAccess_lookup_r8 (s : Cpu) (idx : GPR) :
    dataAccesses ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some idx, scale := .s1 }), 5⟩ s =
      some [⟨false, s.regs.get .r9 + s.regs.get idx, 1⟩] :=
  dataAccess_movzx_sib1 s .r8 .r9 idx 5

private theorem body3_emit01 (e : Lantern.Proofs.X86_64.Contract.Env) (s : Cpu)
    (src_next rem_next dst : Nat) (b0 b1 b2 : BitVec 8)
    (htext : e.textSize = textSize)
    (live : s.ms = none) (hvalid : validBase e.base) (hload : loaded e.base s.mem)
    (hrip : s.rip = e.base + 0x2a#64)
    (hrax : s.regs.get .rax = (((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32).setWidth 64)
    (hrdi : s.regs.get .rdi = BitVec.ofNat 64 src_next)
    (hrsi : s.regs.get .rsi = BitVec.ofNat 64 rem_next)
    (hrdx : s.regs.get .rdx = BitVec.ofNat 64 dst)
    (hr9 : s.regs.get .r9 = e.base + 192#64)
    (hd0 : ∀ off < textSize, BitVec.ofNat 64 dst ≠ e.base + BitVec.ofNat 64 off)
    (hd1 : ∀ off < textSize, BitVec.ofNat 64 dst + 1#64 ≠ e.base + BitVec.ofNat 64 off) :
    let w : BitVec 32 := (b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b2.setWidth 32
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat
    let c0 := sextetByte (n3 / 2 ^ 18)
    let c1 := sextetByte (n3 / 2 ^ 12 % 64)
    let ins := [i2a, i2c, i2f, i34, i37, i39, i3c, i3f, i44]
    let s1 := ins.foldl (fun st i => X86.step i st) s
    ∃ tr, Run (fetch e.base) s tr s1 ∧
      tr.map Prod.snd = ins ∧
      s1.ms = none ∧
      s1.mem = (s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec).write (BitVec.ofNat 64 dst + 1#64) c1.toBitVec ∧
      loaded e.base s1.mem ∧
      s1.rip = e.base + 0x48#64 ∧
      s1.flags.df = s.flags.df ∧
      s1.regs.get .rax = w.setWidth 64 ∧
      s1.regs.get .rdi = BitVec.ofNat 64 src_next ∧
      s1.regs.get .rsi = BitVec.ofNat 64 rem_next ∧
      s1.regs.get .rdx = BitVec.ofNat 64 dst ∧
      s1.regs.get .r9 = e.base + 192#64 ∧
      s1.regs.get .rsp = s.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s1.regs.get g = s.regs.get g) ∧
      (∀ x ∈ Lantern.Proofs.X86_64.Contract.observe s ins, x.1.regs.get .rsp = s.regs.get .rsp) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e false (Lantern.Proofs.X86_64.Contract.observe s ins) = [] ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e true (Lantern.Proofs.X86_64.Contract.observe s ins) =
        ([BitVec.ofNat 64 dst, BitVec.ofNat 64 dst + 1#64].filter fun q =>
          !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) := by
  intro w n3 c0 c1 ins s1
  -- i2a: mov ecx, eax
  have hs0 : X86.step i2a s = { s with regs := s.regs.set .rcx (w.setWidth 64), rip := e.base + 0x2c#64 } := by
    have h := step_mov_d_rcx_rax s live 2 w hrax
    rw [show i2a = ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩ from rfl, h, hrip, add_off]
  -- i2c: shr ecx, 18
  have ⟨fl1, orc1, hs1, hdf1⟩ := step_shr_d_rcx (X86.step i2a s) (by rw [hs0]; exact live) 18 3 (by decide) (by decide) w (by rw [hs0]; simp)
  have hk0 : (w >>> 18).toNat = n3 / 2 ^ 18 ∧ (w >>> 18).toNat < 64 := by
    have ⟨hd, hl⟩ := sextet0_toNat w (pack24_lt b0 b1 b2)
    rw [pack24_toNat] at hd; exact ⟨hd, hl⟩
  have hrcx1 : (w >>> 18).setWidth 64 = BitVec.ofNat 64 (n3 / 2 ^ 18) := by
    rw [toNat_setWidth64_lt64 hk0.2, hk0.1]
  have h18n : BitVec.toNat (18 : BitVec 8) = 18 := rfl
  have hs1' : X86.step i2c (X86.step i2a s) =
      { s with regs := (s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18)), flags := fl1, oracle := orc1, rip := e.base + 0x2f#64 } := by
    rw [show i2c = ⟨.shift .shr .d (.reg .rcx) (.imm8 18), 3⟩ from rfl, hs1, hs0, h18n, hrcx1, add_off]
  -- i2f: movzx r8d, [r9 + rcx]
  have hs2 : X86.step i2f (X86.step i2c (X86.step i2a s)) =
      { s with regs := ((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64), flags := fl1, oracle := orc1, rip := e.base + 0x34#64 } := by
    have h := step_lookup_r8 (X86.step i2c (X86.step i2a s)) (by rw [hs1']; exact live) (by rw [hs1']; exact hload) .rcx (n3 / 2 ^ 18) (by rw [← hk0.1]; exact hk0.2) (by rw [hs1']; simp [hr9]) (by rw [hs1']; simp)
    rw [show i2f = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩ from rfl, h, hs1']
    simp [c0, add_off]
  -- i34: mov [rdx], r8b
  have hs3 : X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s))) =
      { s with
        regs := ((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64),
        mem := s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec,
        flags := fl1, oracle := orc1, rip := e.base + 0x37#64 } := by
    have h := step_mov_b_rdx (X86.step i2f (X86.step i2c (X86.step i2a s))) (by rw [hs2]; exact live) 0 3 c0.toBitVec (by rw [hs2]; simp)
    rw [show i34 = ⟨.mov .b (.mem { base := some .rdx }) (.reg .r8), 3⟩ from rfl, h, hs2]
    simp [hrdx, BitVec.add_zero, add_off]
  have hload3 : loaded e.base (s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec) := loaded_write_ne hload _ _ hd0
  -- i37: mov ecx, eax
  have hs4 : X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s)))) =
      { s with
        regs := (((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64),
        mem := s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec,
        flags := fl1, oracle := orc1, rip := e.base + 0x39#64 } := by
    have h := step_mov_d_rcx_rax (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s)))) (by rw [hs3]; exact live) 2 w (by rw [hs3]; simp; exact hrax)
    rw [show i37 = ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩ from rfl, h, hs3]; simp [add_off]
  -- i39: shr ecx, 12
  have ⟨fl5, orc5, hs5, hdf5⟩ := step_shr_d_rcx (X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s))))) (by rw [hs4]; exact live) 12 3 (by decide) (by decide) w (by rw [hs4]; simp)
  have hs5' : X86.step i39 (X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s))))) =
      { s with
        regs := ((((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64)).set .rcx ((w >>> 12).setWidth 64),
        mem := s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec,
        flags := fl5, oracle := orc5, rip := e.base + 0x3c#64 } := by
    have h12n : BitVec.toNat (12 : BitVec 8) = 12 := rfl
    rw [show i39 = ⟨.shift .shr .d (.reg .rcx) (.imm8 12), 3⟩ from rfl, hs5, hs4, h12n, add_off]
  -- i3c: and ecx, 63
  have ⟨fl6, orc6, hs6, hdf6⟩ := step_and_d_63 (X86.step i39 (X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s)))))) (by rw [hs5']; exact live) .rcx 3 (w >>> 12) (by rw [hs5']; simp)
  have hk1 : ((w >>> 12) &&& 63#32).toNat = n3 / 2 ^ 12 % 64 ∧ ((w >>> 12) &&& 63#32).toNat < 64 := by
    have ⟨hm, hl⟩ := sextet1_toNat w
    rw [pack24_toNat] at hm; exact ⟨hm, hl⟩
  have hrcx6 : ((w >>> 12) &&& 63#32).setWidth 64 = BitVec.ofNat 64 (n3 / 2 ^ 12 % 64) := by
    rw [toNat_setWidth64_lt64 hk1.2, hk1.1]
  have hs6' : X86.step i3c (X86.step i39 (X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s)))))) =
      { s with
        regs := (((((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64)).set .rcx ((w >>> 12).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 12 % 64)),
        mem := s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec,
        flags := fl6, oracle := orc6, rip := e.base + 0x3f#64 } := by
    rw [show i3c = ⟨.bin .and .d (.reg .rcx) (.imm 63), 3⟩ from rfl, hs6, hs5', hrcx6, add_off]
  -- i3f: movzx r8d, [r9 + rcx]
  have hs7 : X86.step i3f (X86.step i3c (X86.step i39 (X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s))))))) =
      { s with
        regs := ((((((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64)).set .rcx ((w >>> 12).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 12 % 64))).set .r8 (c1.toBitVec.setWidth 64),
        mem := s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec,
        flags := fl6, oracle := orc6, rip := e.base + 0x44#64 } := by
    have h := step_lookup_r8 (X86.step i3c (X86.step i39 (X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s))))))) (by rw [hs6']; exact live) (by rw [hs6']; exact hload3) .rcx (n3 / 2 ^ 12 % 64) (by rw [← hk1.1]; exact hk1.2) (by rw [hs6']; simp [hr9]) (by rw [hs6']; simp)
    rw [show i3f = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩ from rfl, h, hs6']
    simp [c1, add_off]
  -- i44: mov [rdx + 1], r8b
  have hs8 : s1 =
      { s with
        regs := ((((((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64)).set .rcx ((w >>> 12).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 12 % 64))).set .r8 (c1.toBitVec.setWidth 64),
        mem := (s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec).write (BitVec.ofNat 64 dst + 1#64) c1.toBitVec,
        flags := fl6, oracle := orc6, rip := e.base + 0x48#64 } := by
    have h := step_mov_b_rdx (X86.step i3f (X86.step i3c (X86.step i39 (X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s)))))))) (by rw [hs7]; exact live) 1 4 c1.toBitVec (by rw [hs7]; simp)
    change X86.step i44 _ = _
    rw [show i44 = ⟨.mov .b (.mem { base := some .rdx, disp := 1 }) (.reg .r8), 4⟩ from rfl, h, hs7]
    simp [hrdx, add_off]
  have hdf : fl6.df = s.flags.df := by
    rw [hdf6, hs5']; rw [hdf5, hs4]; rw [hdf1, hs0]
  -- Data access proofs
  have ha0 : dataAccesses i2a s = some [] := rfl
  have ha1 : dataAccesses i2c (X86.step i2a s) = some [] := rfl
  have ha2 : dataAccesses i2f (X86.step i2c (X86.step i2a s)) =
      some [⟨false, e.base + 192#64 + BitVec.ofNat 64 (n3 / 2 ^ 18), 1⟩] := by
    rw [show i2f = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩ from rfl, dataAccess_lookup_r8, hs1']
    simp [hr9]
  have ha3 : dataAccesses i34 (X86.step i2f (X86.step i2c (X86.step i2a s))) =
      some [⟨true, BitVec.ofNat 64 dst, 1⟩] := by
    rw [show i34 = ⟨.mov .b (.mem { base := some .rdx }) (.reg .r8), 3⟩ from rfl, dataAccess_mov_rdx, hs2]
    simp [hrdx, BitVec.add_zero]
  have ha4 : dataAccesses i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s)))) = some [] := rfl
  have ha5 : dataAccesses i39 (X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s))))) = some [] := rfl
  have ha6 : dataAccesses i3c (X86.step i39 (X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s)))))) = some [] := rfl
  have ha7 : dataAccesses i3f (X86.step i3c (X86.step i39 (X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s))))))) =
      some [⟨false, e.base + 192#64 + BitVec.ofNat 64 (n3 / 2 ^ 12 % 64), 1⟩] := by
    rw [show i3f = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩ from rfl, dataAccess_lookup_r8, hs6']
    simp [hr9]
  have ha8 : dataAccesses i44 (X86.step i3f (X86.step i3c (X86.step i39 (X86.step i37 (X86.step i34 (X86.step i2f (X86.step i2c (X86.step i2a s)))))))) =
      some [⟨true, BitVec.ofNat 64 dst + 1#64, 1⟩] := by
    rw [show i44 = ⟨.mov .b (.mem { base := some .rdx, disp := 1 }) (.reg .r8), 4⟩ from rfl, dataAccess_mov_rdx, hs7]
    simp [hrdx]
  have ⟨tr, hrun, hmap⟩ : ∃ tr, Run (fetch e.base) s tr s1 ∧ tr.map Prod.snd = ins := by
    constructor
    constructor
    · exact run_step_at live hvalid hload hrip (by decide) d2a (by decide) <|
      run_step_at (by rw [hs0]; exact live) hvalid (by rw [hs0]; exact hload) (by rw [hs0]) (by decide) d2c (by decide) <|
      run_step_at (by rw [hs1']; exact live) hvalid (by rw [hs1']; exact hload) (by rw [hs1']) (by decide) d2f (by decide) <|
      run_step_at (by rw [hs2]; exact live) hvalid (by rw [hs2]; exact hload) (by rw [hs2]) (by decide) d34 (by decide) <|
      run_step_at (by rw [hs3]; exact live) hvalid (by rw [hs3]; exact hload3) (by rw [hs3]) (by decide) d37 (by decide) <|
      run_step_at (by rw [hs4]; exact live) hvalid (by rw [hs4]; exact hload3) (by rw [hs4]) (by decide) d39 (by decide) <|
      run_step_at (by rw [hs5']; exact live) hvalid (by rw [hs5']; exact hload3) (by rw [hs5']) (by decide) d3c (by decide) <|
      run_step_at (by rw [hs6']; exact live) hvalid (by rw [hs6']; exact hload3) (by rw [hs6']) (by decide) d3f (by decide) <|
      run_step_at (by rw [hs7]; exact live) hvalid (by rw [hs7]; exact hload3) (by rw [hs7]) (by decide) d44 (by decide)
        (Run.nil _)
    · rfl
  refine ⟨tr, hrun, hmap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs8]; exact live
  · rw [hs8]
  · rw [hs8]; exact loaded_write_ne hload3 _ _ hd1
  · rw [hs8]
  · rw [hs8]; exact hdf
  · rw [hs8]; simp; exact hrax
  · rw [hs8]; simp [hrdi]
  · rw [hs8]; simp [hrsi]
  · rw [hs8]; simp [hrdx]
  · rw [hs8]; simp [hr9]
  · rw [hs8]; simp
  · intro g hg; rw [hs8]; simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x hx
    simp only [ins, Lantern.Proofs.X86_64.Contract.observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [hs0]; simp
    · rw [hs1']; simp
    · rw [hs2]; simp
    · rw [hs3]; simp
    · rw [hs4]; simp
    · rw [hs5']; simp
    · rw [hs6']; simp
    · rw [hs7]; simp
  · simp only [ins, Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha1, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk0.1]; exact hk0.2) ha2).1, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha3).1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha4, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha5, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha6, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk1.1]; exact hk1.2) ha7).1, List.nil_append]
    rw [(dataBytes_write1 e _ _ _ ha8).1]
  · simp only [ins, Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha1, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk0.1]; exact hk0.2) ha2).2, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha3).2]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha4, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha5, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha6, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk1.1]; exact hk1.2) ha7).2, List.nil_append]
    rw [(dataBytes_write1 e _ _ _ ha8).2]
    simp [← List.filter_append]


private theorem body3_emit23 (e : Lantern.Proofs.X86_64.Contract.Env) (s : Cpu)
    (src_next rem_next dst : Nat) (b0 b1 b2 : BitVec 8)
    (htext : e.textSize = textSize)
    (live : s.ms = none) (hvalid : validBase e.base) (hload : loaded e.base s.mem)
    (hrip : s.rip = e.base + 0x48#64)
    (hrax : s.regs.get .rax = (((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) ||| b2.setWidth 32).setWidth 64)
    (hrdi : s.regs.get .rdi = BitVec.ofNat 64 src_next)
    (hrsi : s.regs.get .rsi = BitVec.ofNat 64 rem_next)
    (hrdx : s.regs.get .rdx = BitVec.ofNat 64 dst)
    (hr9 : s.regs.get .r9 = e.base + 192#64)
    (hd2 : ∀ off < textSize, BitVec.ofNat 64 dst + 2#64 ≠ e.base + BitVec.ofNat 64 off)
    (hd3 : ∀ off < textSize, BitVec.ofNat 64 dst + 3#64 ≠ e.base + BitVec.ofNat 64 off) :
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat
    let c2 := sextetByte (n3 / 2 ^ 6 % 64)
    let c3 := sextetByte (n3 % 64)
    let ins := [i48, i4a, i4d, i50, i55, i59, i5c, i61, i65, i69]
    let s1 := ins.foldl (fun st i => X86.step i st) s
    ∃ tr, Run (fetch e.base) s tr s1 ∧
      tr.map Prod.snd = ins ∧
      s1.ms = none ∧
      s1.mem = (s.mem.write (BitVec.ofNat 64 dst + 2#64) c2.toBitVec).write (BitVec.ofNat 64 dst + 3#64) c3.toBitVec ∧
      loaded e.base s1.mem ∧
      s1.rip = e.base + 7#64 ∧
      s1.flags.df = s.flags.df ∧
      s1.regs.get .rdi = BitVec.ofNat 64 src_next ∧
      s1.regs.get .rsi = BitVec.ofNat 64 rem_next ∧
      s1.regs.get .rdx = BitVec.ofNat 64 (dst + 4) ∧
      s1.regs.get .r9 = e.base + 192#64 ∧
      s1.regs.get .rsp = s.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s1.regs.get g = s.regs.get g) ∧
      (∀ x ∈ Lantern.Proofs.X86_64.Contract.observe s ins, x.1.regs.get .rsp = s.regs.get .rsp) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e false (Lantern.Proofs.X86_64.Contract.observe s ins) = [] ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e true (Lantern.Proofs.X86_64.Contract.observe s ins) =
        ([BitVec.ofNat 64 dst + 2#64, BitVec.ofNat 64 dst + 3#64].filter fun q =>
          !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) := by
  intro n3 c2 c3 ins s1
  let w : BitVec 32 := (b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b2.setWidth 32
  -- i48: mov ecx, eax
  have hs0 : X86.step i48 s = { s with regs := s.regs.set .rcx (w.setWidth 64), rip := e.base + 0x4a#64 } := by
    have h := step_mov_d_rcx_rax s live 2 w hrax
    rw [show i48 = ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩ from rfl, h, hrip, add_off]
  -- i4a: shr ecx, 6
  have ⟨fl1, orc1, hs1, hdf1⟩ := step_shr_d_rcx (X86.step i48 s) (by rw [hs0]; exact live) 6 3 (by decide) (by decide) w (by rw [hs0]; simp)
  have h6n : BitVec.toNat (6 : BitVec 8) = 6 := rfl
  have hs1' : X86.step i4a (X86.step i48 s) =
      { s with regs := (s.regs.set .rcx (w.setWidth 64)).set .rcx ((w >>> 6).setWidth 64), flags := fl1, oracle := orc1, rip := e.base + 0x4d#64 } := by
    rw [show i4a = ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩ from rfl, hs1, hs0, h6n, add_off]
  -- i4d: and ecx, 63
  have ⟨fl2, orc2, hs2, hdf2⟩ := step_and_d_63 (X86.step i4a (X86.step i48 s)) (by rw [hs1']; exact live) .rcx 3 (w >>> 6) (by rw [hs1']; simp)
  have hk2 : ((w >>> 6) &&& 63#32).toNat = n3 / 2 ^ 6 % 64 ∧ ((w >>> 6) &&& 63#32).toNat < 64 := by
    have ⟨hm, hl⟩ := sextet2_toNat w
    rw [pack24_toNat] at hm; exact ⟨hm, hl⟩
  have hrcx2 : ((w >>> 6) &&& 63#32).setWidth 64 = BitVec.ofNat 64 (n3 / 2 ^ 6 % 64) := by
    rw [toNat_setWidth64_lt64 hk2.2, hk2.1]
  have hs2' : X86.step i4d (X86.step i4a (X86.step i48 s)) =
      { s with regs := ((s.regs.set .rcx (w.setWidth 64)).set .rcx ((w >>> 6).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 6 % 64)), flags := fl2, oracle := orc2, rip := e.base + 0x50#64 } := by
    rw [show i4d = ⟨.bin .and .d (.reg .rcx) (.imm 63), 3⟩ from rfl, hs2, hs1', hrcx2, add_off]
  -- i50: movzx r8d, [r9 + rcx]
  have hs3 : X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s))) =
      { s with regs := (((s.regs.set .rcx (w.setWidth 64)).set .rcx ((w >>> 6).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 6 % 64))).set .r8 (c2.toBitVec.setWidth 64), flags := fl2, oracle := orc2, rip := e.base + 0x55#64 } := by
    have h := step_lookup_r8 (X86.step i4d (X86.step i4a (X86.step i48 s))) (by rw [hs2']; exact live) (by rw [hs2']; exact hload) .rcx (n3 / 2 ^ 6 % 64) (by rw [← hk2.1]; exact hk2.2) (by rw [hs2']; simp [hr9]) (by rw [hs2']; simp)
    rw [show i50 = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩ from rfl, h, hs2']
    simp [c2, add_off]
  -- i55: mov [rdx + 2], r8b
  have hs4 : X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s)))) =
      { s with
        regs := (((s.regs.set .rcx (w.setWidth 64)).set .rcx ((w >>> 6).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 6 % 64))).set .r8 (c2.toBitVec.setWidth 64),
        mem := s.mem.write (BitVec.ofNat 64 dst + 2#64) c2.toBitVec,
        flags := fl2, oracle := orc2, rip := e.base + 0x59#64 } := by
    have h := step_mov_b_rdx (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s)))) (by rw [hs3]; exact live) 2 4 c2.toBitVec (by rw [hs3]; simp)
    rw [show i55 = ⟨.mov .b (.mem { base := some .rdx, disp := 2 }) (.reg .r8), 4⟩ from rfl, h, hs3]
    simp [hrdx, add_off]
  have hload4 : loaded e.base (s.mem.write (BitVec.ofNat 64 dst + 2#64) c2.toBitVec) := loaded_write_ne hload _ _ hd2
  -- i59: and eax, 63
  have ⟨fl5, orc5, hs5, hdf5⟩ := step_and_d_63 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s))))) (by rw [hs4]; exact live) .rax 3 w (by rw [hs4]; simp; exact hrax)
  have hk3 : (w &&& 63#32).toNat = n3 % 64 ∧ (w &&& 63#32).toNat < 64 := by
    have ⟨hm, hl⟩ := sextet3_toNat w
    rw [pack24_toNat] at hm; exact ⟨hm, hl⟩
  have hrax5 : (w &&& 63#32).setWidth 64 = BitVec.ofNat 64 (n3 % 64) := by
    rw [toNat_setWidth64_lt64 hk3.2, hk3.1]
  have hs5' : X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s))))) =
      { s with
        regs := ((((s.regs.set .rcx (w.setWidth 64)).set .rcx ((w >>> 6).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 6 % 64))).set .r8 (c2.toBitVec.setWidth 64)).set .rax (BitVec.ofNat 64 (n3 % 64)),
        mem := s.mem.write (BitVec.ofNat 64 dst + 2#64) c2.toBitVec,
        flags := fl5, oracle := orc5, rip := e.base + 0x5c#64 } := by
    rw [show i59 = ⟨.bin .and .d (.reg .rax) (.imm 63), 3⟩ from rfl, hs5, hs4, hrax5, add_off]
  -- i5c: movzx r8d, [r9 + rax]
  have hs6 : X86.step i5c (X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s)))))) =
      { s with
        regs := (((((s.regs.set .rcx (w.setWidth 64)).set .rcx ((w >>> 6).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 6 % 64))).set .r8 (c2.toBitVec.setWidth 64)).set .rax (BitVec.ofNat 64 (n3 % 64))).set .r8 (c3.toBitVec.setWidth 64),
        mem := s.mem.write (BitVec.ofNat 64 dst + 2#64) c2.toBitVec,
        flags := fl5, oracle := orc5, rip := e.base + 0x61#64 } := by
    have h := step_lookup_r8 (X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s)))))) (by rw [hs5']; exact live) (by rw [hs5']; exact hload4) .rax (n3 % 64) (by rw [← hk3.1]; exact hk3.2) (by rw [hs5']; simp [hr9]) (by rw [hs5']; simp)
    rw [show i5c = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rax, scale := .s1 }), 5⟩ from rfl, h, hs5']
    simp [c3, add_off]
  -- i61: mov [rdx + 3], r8b
  have hs7 : X86.step i61 (X86.step i5c (X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s))))))) =
      { s with
        regs := (((((s.regs.set .rcx (w.setWidth 64)).set .rcx ((w >>> 6).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 6 % 64))).set .r8 (c2.toBitVec.setWidth 64)).set .rax (BitVec.ofNat 64 (n3 % 64))).set .r8 (c3.toBitVec.setWidth 64),
        mem := (s.mem.write (BitVec.ofNat 64 dst + 2#64) c2.toBitVec).write (BitVec.ofNat 64 dst + 3#64) c3.toBitVec,
        flags := fl5, oracle := orc5, rip := e.base + 0x65#64 } := by
    have h := step_mov_b_rdx (X86.step i5c (X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s))))))) (by rw [hs6]; exact live) 3 4 c3.toBitVec (by rw [hs6]; simp)
    rw [show i61 = ⟨.mov .b (.mem { base := some .rdx, disp := 3 }) (.reg .r8), 4⟩ from rfl, h, hs6]
    simp [hrdx, add_off]
  have hload7 : loaded e.base ((s.mem.write (BitVec.ofNat 64 dst + 2#64) c2.toBitVec).write (BitVec.ofNat 64 dst + 3#64) c3.toBitVec) :=
    loaded_write_ne hload4 _ _ hd3
  -- i65: add rdx, 4
  have ⟨fl8, hs8, hdf8⟩ := step_add_q_reg_imm (X86.step i61 (X86.step i5c (X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s)))))))) (by rw [hs7]; exact live) .rdx 4 dst (by rw [hs7]; simp [hrdx])
  have hs8' : X86.step i65 (X86.step i61 (X86.step i5c (X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s)))))))) =
      { s with
        regs := ((((((s.regs.set .rcx (w.setWidth 64)).set .rcx ((w >>> 6).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 6 % 64))).set .r8 (c2.toBitVec.setWidth 64)).set .rax (BitVec.ofNat 64 (n3 % 64))).set .r8 (c3.toBitVec.setWidth 64)).set .rdx (BitVec.ofNat 64 (dst + 4)),
        mem := (s.mem.write (BitVec.ofNat 64 dst + 2#64) c2.toBitVec).write (BitVec.ofNat 64 dst + 3#64) c3.toBitVec,
        flags := fl8, oracle := orc5, rip := e.base + 0x69#64 } := by
    rw [show i65 = ⟨.bin .add .q (.reg .rdx) (.imm (BitVec.ofNat 64 4)), 4⟩ from rfl, hs8, hs7]; simp [add_off]
  -- i69: jmp -100
  have htarget : e.base + 0x69#64 + 2#64 + 0xffffffffffffff9c#64 = e.base + BitVec.ofNat 64 7 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hc9 : canonical (e.base + 0x69#64 + 2#64 + 0xffffffffffffff9c#64) = true := by
    rw [htarget]; exact hvalid.2 7 (by decide)
  have hs9 : s1 =
      { s with
        regs := ((((((s.regs.set .rcx (w.setWidth 64)).set .rcx ((w >>> 6).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 6 % 64))).set .r8 (c2.toBitVec.setWidth 64)).set .rax (BitVec.ofNat 64 (n3 % 64))).set .r8 (c3.toBitVec.setWidth 64)).set .rdx (BitVec.ofNat 64 (dst + 4)),
        mem := (s.mem.write (BitVec.ofNat 64 dst + 2#64) c2.toBitVec).write (BitVec.ofNat 64 dst + 3#64) c3.toBitVec,
        flags := fl8, oracle := orc5, rip := e.base + 7#64 } := by
    have h := step_jmp_rel_canon (X86.step i65 (X86.step i61 (X86.step i5c (X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s)))))))))
      (by rw [hs8']; exact live) 0xffffffffffffff9c#64 2 (by rw [hs8']; exact hc9)
    change X86.step i69 _ = _
    rw [show i69 = ⟨.jmp (.rel 0xffffffffffffff9c#64), 2⟩ from rfl, h, hs8']
    simp only [htarget]
  have hdf : fl8.df = s.flags.df := by
    rw [hdf8, hs7]; rw [hdf5, hs4]; rw [hdf2, hs1']; rw [hdf1, hs0]
  -- Data access proofs
  have ha0 : dataAccesses i48 s = some [] := rfl
  have ha1 : dataAccesses i4a (X86.step i48 s) = some [] := rfl
  have ha2 : dataAccesses i4d (X86.step i4a (X86.step i48 s)) = some [] := rfl
  have ha3 : dataAccesses i50 (X86.step i4d (X86.step i4a (X86.step i48 s))) =
      some [⟨false, e.base + 192#64 + BitVec.ofNat 64 (n3 / 2 ^ 6 % 64), 1⟩] := by
    rw [show i50 = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩ from rfl, dataAccess_lookup_r8, hs2']
    simp [hr9]
  have ha4 : dataAccesses i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s)))) =
      some [⟨true, BitVec.ofNat 64 dst + 2#64, 1⟩] := by
    rw [show i55 = ⟨.mov .b (.mem { base := some .rdx, disp := 2 }) (.reg .r8), 4⟩ from rfl, dataAccess_mov_rdx, hs3]
    simp [hrdx]
  have ha5 : dataAccesses i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s))))) = some [] := rfl
  have ha6 : dataAccesses i5c (X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s)))))) =
      some [⟨false, e.base + 192#64 + BitVec.ofNat 64 (n3 % 64), 1⟩] := by
    rw [show i5c = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rax, scale := .s1 }), 5⟩ from rfl, dataAccess_lookup_r8, hs5']
    simp [hr9]
  have ha7 : dataAccesses i61 (X86.step i5c (X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s))))))) =
      some [⟨true, BitVec.ofNat 64 dst + 3#64, 1⟩] := by
    rw [show i61 = ⟨.mov .b (.mem { base := some .rdx, disp := 3 }) (.reg .r8), 4⟩ from rfl, dataAccess_mov_rdx, hs6]
    simp [hrdx]
  have ha8 : dataAccesses i65 (X86.step i61 (X86.step i5c (X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s)))))))) = some [] := rfl
  have ha9 : dataAccesses i69 (X86.step i65 (X86.step i61 (X86.step i5c (X86.step i59 (X86.step i55 (X86.step i50 (X86.step i4d (X86.step i4a (X86.step i48 s))))))))) = some [] := rfl
  have ⟨tr, hrun, hmap⟩ : ∃ tr, Run (fetch e.base) s tr s1 ∧ tr.map Prod.snd = ins := by
    constructor
    constructor
    · exact run_step_at live hvalid hload hrip (by decide) d48 (by decide) <|
      run_step_at (by rw [hs0]; exact live) hvalid (by rw [hs0]; exact hload) (by rw [hs0]) (by decide) d4a (by decide) <|
      run_step_at (by rw [hs1']; exact live) hvalid (by rw [hs1']; exact hload) (by rw [hs1']) (by decide) d4d (by decide) <|
      run_step_at (by rw [hs2']; exact live) hvalid (by rw [hs2']; exact hload) (by rw [hs2']) (by decide) d50 (by decide) <|
      run_step_at (by rw [hs3]; exact live) hvalid (by rw [hs3]; exact hload) (by rw [hs3]) (by decide) d55 (by decide) <|
      run_step_at (by rw [hs4]; exact live) hvalid (by rw [hs4]; exact hload4) (by rw [hs4]) (by decide) d59 (by decide) <|
      run_step_at (by rw [hs5']; exact live) hvalid (by rw [hs5']; exact hload4) (by rw [hs5']) (by decide) d5c (by decide) <|
      run_step_at (by rw [hs6]; exact live) hvalid (by rw [hs6]; exact hload4) (by rw [hs6]) (by decide) d61 (by decide) <|
      run_step_at (by rw [hs7]; exact live) hvalid (by rw [hs7]; exact hload7) (by rw [hs7]) (by decide) d65 (by decide) <|
      run_step_at (by rw [hs8']; exact live) hvalid (by rw [hs8']; exact hload7) (by rw [hs8']) (by decide) d69 (by decide)
        (Run.nil _)
    · rfl
  refine ⟨tr, hrun, hmap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs9]; exact live
  · rw [hs9]
  · rw [hs9]; exact hload7
  · rw [hs9]
  · rw [hs9]; exact hdf
  · rw [hs9]; simp [hrdi]
  · rw [hs9]; simp [hrsi]
  · rw [hs9]; simp
  · rw [hs9]; simp [hr9]
  · rw [hs9]; simp
  · intro g hg; rw [hs9]; simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x hx
    simp only [ins, Lantern.Proofs.X86_64.Contract.observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [hs0]; simp
    · rw [hs1']; simp
    · rw [hs2']; simp
    · rw [hs3]; simp
    · rw [hs4]; simp
    · rw [hs5']; simp
    · rw [hs6]; simp
    · rw [hs7]; simp
    · rw [hs8']; simp
  · simp only [ins, Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha2, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk2.1]; exact hk2.2) ha3).1, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha4).1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha5, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk3.1]; exact hk3.2) ha6).1, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha7).1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha8, List.nil_append]
    rw [dataBytes_nil_access e false _ _ ha9]
  · simp only [ins, Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha2, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk2.1]; exact hk2.2) ha3).2, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha4).2]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha5, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk3.1]; exact hk3.2) ha6).2, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha7).2]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha8, List.nil_append]
    rw [dataBytes_nil_access e true _ _ ha9, List.append_nil]
    simp [← List.filter_append]


theorem exec_body3 (e : Lantern.Proofs.X86_64.Contract.Env) (m : Memory) (s : Cpu)
    (src rem dst : Nat)
    (htext : e.textSize = textSize)
    (hrem : 3 ≤ rem) (hrem64 : rem < 2 ^ 64)
    (live : s.ms = none) (hvalid : validBase e.base) (hload : loaded e.base s.mem)
    (hrip : s.rip = e.base + 7#64)
    (hrdi : s.regs.get .rdi = BitVec.ofNat 64 src)
    (hrsi : s.regs.get .rsi = BitVec.ofNat 64 rem)
    (hrdx : s.regs.get .rdx = BitVec.ofNat 64 dst)
    (hr9 : s.regs.get .r9 = e.base + 192#64)
    (hfits_d : Fits dst 4)
    (hcode : ∀ p, Within dst 4 p → ∀ off < textSize, p ≠ e.base + BitVec.ofNat 64 off)
    (hm0 : s.mem.read (BitVec.ofNat 64 src) = (byteAt m src).toBitVec)
    (hm1 : s.mem.read (BitVec.ofNat 64 (src + 1)) = (byteAt m (src + 1)).toBitVec)
    (hm2 : s.mem.read (BitVec.ofNat 64 (src + 2)) = (byteAt m (src + 2)).toBitVec) :
    let n3 := (byteAt m src).toNat * 2 ^ 16 + (byteAt m (src + 1)).toNat * 2 ^ 8 + (byteAt m (src + 2)).toNat
    let c0 := sextetByte (n3 / 2 ^ 18)
    let c1 := sextetByte (n3 / 2 ^ 12 % 64)
    let c2 := sextetByte (n3 / 2 ^ 6 % 64)
    let c3 := sextetByte (n3 % 64)
    let s3 := body3Instrs.foldl (fun st i => X86.step i st) s
    ∃ tr, Run (fetch e.base) s tr s3 ∧
      tr.map Prod.snd = body3Instrs ∧
      s3.ms = none ∧
      s3.mem = writeBytes s.mem dst [c0, c1, c2, c3] ∧
      loaded e.base s3.mem ∧
      s3.rip = e.base + 7#64 ∧
      s3.flags.df = s.flags.df ∧
      s3.regs.get .rdi = BitVec.ofNat 64 (src + 3) ∧
      s3.regs.get .rsi = BitVec.ofNat 64 (rem - 3) ∧
      s3.regs.get .rdx = BitVec.ofNat 64 (dst + 4) ∧
      s3.regs.get .r9 = e.base + 192#64 ∧
      s3.regs.get .rsp = s.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s3.regs.get g = s.regs.get g) ∧
      (∀ x ∈ Lantern.Proofs.X86_64.Contract.observe s body3Instrs, x.1.regs.get .rsp = s.regs.get .rsp) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e false (Lantern.Proofs.X86_64.Contract.observe s body3Instrs) =
        ([BitVec.ofNat 64 src, BitVec.ofNat 64 (src + 1), BitVec.ofNat 64 (src + 2)].filter fun q =>
          !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e true (Lantern.Proofs.X86_64.Contract.observe s body3Instrs) =
        ([BitVec.ofNat 64 dst, BitVec.ofNat 64 (dst + 1), BitVec.ofNat 64 (dst + 2), BitVec.ofNat 64 (dst + 3)].filter fun q =>
          !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) := by
  intro n3 c0 c1 c2 c3 s3
  have hd0 : ∀ off < textSize, BitVec.ofNat 64 dst ≠ e.base + BitVec.ofNat 64 off :=
    hcode _ (by simpa using within_add_lt dst 4 0 hfits_d (by decide))
  have hd1 : ∀ off < textSize, BitVec.ofNat 64 dst + 1#64 ≠ e.base + BitVec.ofNat 64 off :=
    hcode _ (within_add_lt dst 4 1 hfits_d (by decide))
  have hd2 : ∀ off < textSize, BitVec.ofNat 64 dst + 2#64 ≠ e.base + BitVec.ofNat 64 off :=
    hcode _ (within_add_lt dst 4 2 hfits_d (by decide))
  have hd3 : ∀ off < textSize, BitVec.ofNat 64 dst + 3#64 ≠ e.base + BitVec.ofNat 64 off :=
    hcode _ (within_add_lt dst 4 3 hfits_d (by decide))
  have ⟨tr1, hrun1, hm1', hlive1, hmem1, hrip1, hdf1, hrax1, hrdi1, hrsi1, hrdx1, hr91, hrsp1, hcs1, hobs1, hdr1, hdw1⟩ :=
    body3_pack e m s src rem dst hrem hrem64 live hvalid hload hrip hrdi hrsi hrdx hr9 hm0 hm1 hm2
  have ⟨tr2, hrun2, hm2', hlive2, hmem2, hload2, hrip2, hdf2, hrax2, hrdi2, hrsi2, hrdx2, hr92, hrsp2, hcs2, hobs2, hdr2, hdw2⟩ :=
    body3_emit01 e _ (src + 3) (rem - 3) dst (byteAt m src).toBitVec (byteAt m (src + 1)).toBitVec (byteAt m (src + 2)).toBitVec
      htext hlive1 hvalid (hmem1 ▸ hload) hrip1 hrax1 hrdi1 hrsi1 hrdx1 hr91 hd0 hd1
  have ⟨tr3, hrun3, hm3', hlive3, hmem3, hload3, hrip3, hdf3, hrdi3, hrsi3, hrdx3, hr93, hrsp3, hcs3, hobs3, hdr3, hdw3⟩ :=
    body3_emit23 e _ (src + 3) (rem - 3) dst (byteAt m src).toBitVec (byteAt m (src + 1)).toBitVec (byteAt m (src + 2)).toBitVec
      htext hlive2 hvalid hload2 hrip2 hrax2 hrdi2 hrsi2 hrdx2 hr92 hd2 hd3
  have hs3_eq : s3 = [i48, i4a, i4d, i50, i55, i59, i5c, i61, i65, i69].foldl (fun st i => X86.step i st)
      ([i2a, i2c, i2f, i34, i37, i39, i3c, i3f, i44].foldl (fun st i => X86.step i st)
        ([i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26].foldl (fun st i => X86.step i st) s)) := by
    simp only [s3, body3Instrs]
    rfl
  have hmem3_eq : s3.mem = writeBytes s.mem dst [c0, c1, c2, c3] := by
    rw [hs3_eq, hmem3, hmem2, hmem1]
    exact writeBytes_eq_writes4 s.mem dst c0 c1 c2 c3
  have hobs_eq : Lantern.Proofs.X86_64.Contract.observe s body3Instrs =
      Lantern.Proofs.X86_64.Contract.observe s [i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26] ++
      Lantern.Proofs.X86_64.Contract.observe ([i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26].foldl (fun st i => X86.step i st) s) [i2a, i2c, i2f, i34, i37, i39, i3c, i3f, i44] ++
      Lantern.Proofs.X86_64.Contract.observe ([i2a, i2c, i2f, i34, i37, i39, i3c, i3f, i44].foldl (fun st i => X86.step i st) ([i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26].foldl (fun st i => X86.step i st) s)) [i48, i4a, i4d, i50, i55, i59, i5c, i61, i65, i69] := by
    have hb : body3Instrs = [i07, i0b, i0d, i10, i13, i17, i1a, i1c, i20, i22, i26] ++
        ([i2a, i2c, i2f, i34, i37, i39, i3c, i3f, i44] ++ [i48, i4a, i4d, i50, i55, i59, i5c, i61, i65, i69]) := rfl
    rw [hb, observe_append, observe_append, List.append_assoc]
  refine ⟨tr1 ++ tr2 ++ tr3, ?_, ?_, ?_, hmem3_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs3_eq]
    exact Run.append (Run.append hrun1 hrun2) hrun3
  · simp [List.map_append, hm1', hm2', hm3', body3Instrs]
  · rw [hs3_eq]; exact hlive3
  · rw [hs3_eq]; exact hload3
  · rw [hs3_eq]; exact hrip3
  · rw [hs3_eq, hdf3, hdf2, hdf1]
  · rw [hs3_eq]; exact hrdi3
  · rw [hs3_eq]; exact hrsi3
  · rw [hs3_eq]; exact hrdx3
  · rw [hs3_eq]; exact hr93
  · rw [hs3_eq, hrsp3, hrsp2, hrsp1]
  · intro g hg; rw [hs3_eq, hcs3 g hg, hcs2 g hg, hcs1 g hg]
  · intro x hx
    rw [hobs_eq, List.mem_append, List.mem_append] at hx
    rcases hx with (h | h) | h
    · exact hobs1 x h
    · rw [hobs2 x h, hrsp1]
    · rw [hobs3 x h, hrsp2, hrsp1]
  · rw [hobs_eq, dataBytes_append, dataBytes_append, hdr1, hdr2, hdr3, List.append_nil, List.append_nil]
  · rw [hobs_eq, dataBytes_append, dataBytes_append, hdw1, hdw2, hdw3, List.nil_append]
    simp [← List.filter_append, ← BitVec.ofNat_add]


/-! ## Tail execution (`tail_head`, `tail_mid`, `tail0`, `tail1`, `tail2`) -/

private theorem step_test_q_rsi (s : Cpu) (live : s.ms = none) :
    ∃ fl orc, X86.step i6b s =
      { s with flags := fl, oracle := orc, rip := s.rip + 3#64 } ∧
      fl.zf = decide (s.regs.get .rsi = 0#64) ∧ fl.df = s.flags.df := by
  have h := X86.step_test_reg_reg (s := s) (len := 3) .q .rsi .rsi live
  rw [show i6b = ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩ from rfl, h]
  simp only [getReg_q_eq]
  exact ⟨_, _, rfl, test_q_zf (s.regs.get .rsi) _ s.flags, flags_df_logic _ _ _ _⟩

private theorem step_inc_q_rdx (s : Cpu) (live : s.ms = none) (x : Nat)
    (hrdx : s.regs.get .rdx = BitVec.ofNat 64 x) :
    ∃ fl, X86.step ibb s =
      { s with regs := s.regs.set .rdx (BitVec.ofNat 64 (x + 1)), flags := fl, rip := s.rip + 3#64 } ∧
      fl.df = s.flags.df := by
  have h := X86.step_inc_reg (s := s) (len := 3) .q .rdx live
  rw [show ibb = ⟨.un .inc .q (.reg .rdx), 3⟩ from rfl, h, getReg_q_eq, hrdx]
  have hadd : Value.writeView .q (BitVec.ofNat 64 x) (Flags.addResult .q (BitVec.ofNat 64 x) 1) = BitVec.ofNat 64 (x + 1) := by
    have h1 : (1 : Val) = Value.trunc .q (BitVec.ofNat 64 1) := rfl
    rw [h1, add_q_imm_val, ← BitVec.ofNat_add]
  rw [hadd]
  exact ⟨_, rfl, flags_df_inc _ _ _⟩

private theorem tail_head (e : Lantern.Proofs.X86_64.Contract.Env) (m : Memory) (s : Cpu)
    (src rem dst : Nat)
    (hrem_pos : 0 < rem) (hrem_lt : rem < 3)
    (live : s.ms = none) (hvalid : validBase e.base) (hload : loaded e.base s.mem)
    (hrip : s.rip = e.base + 7#64)
    (hrdi : s.regs.get .rdi = BitVec.ofNat 64 src)
    (hrsi : s.regs.get .rsi = BitVec.ofNat 64 rem)
    (hrdx : s.regs.get .rdx = BitVec.ofNat 64 dst)
    (hr9 : s.regs.get .r9 = e.base + 192#64)
    (hm0 : s.mem.read (BitVec.ofNat 64 src) = (byteAt m src).toBitVec) :
    let b0 := (byteAt m src).toBitVec
    let ins := [i07, i0b, i6b, i6e, i70, i73, i76]
    let s1 := ins.foldl (fun st i => X86.step i st) s
    ∃ tr, Run (fetch e.base) s tr s1 ∧
      tr.map Prod.snd = ins ∧
      s1.ms = none ∧ s1.mem = s.mem ∧ s1.rip = e.base + 0x7a#64 ∧
      s1.flags.df = s.flags.df ∧
      s1.flags.cf = decide (rem < 2) ∧
      s1.regs.get .rax = (b0.setWidth 32 <<< 16).setWidth 64 ∧
      s1.regs.get .rdi = BitVec.ofNat 64 src ∧
      s1.regs.get .rsi = BitVec.ofNat 64 rem ∧
      s1.regs.get .rdx = BitVec.ofNat 64 dst ∧
      s1.regs.get .r9 = e.base + 192#64 ∧
      s1.regs.get .rsp = s.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s1.regs.get g = s.regs.get g) ∧
      (∀ x ∈ Lantern.Proofs.X86_64.Contract.observe s ins, x.1.regs.get .rsp = s.regs.get .rsp) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e false (Lantern.Proofs.X86_64.Contract.observe s ins) =
        ([BitVec.ofNat 64 src].filter fun q =>
          !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e true (Lantern.Proofs.X86_64.Contract.observe s ins) = [] := by
  intro b0 ins s1
  -- i07: cmp rsi, 3
  have hs0 : X86.step i07 s = { s with flags := Flags.sub .q (s.regs.get .rsi) (Value.trunc .q 3#64) s.flags, rip := e.base + 0x0b#64 } := by
    have h := X86.step_cmp_reg_imm (s := s) (len := 4) .q .rsi 3 live
    rw [show i07 = ⟨.bin .cmp .q (.reg .rsi) (.imm 3), 4⟩ from rfl, h, getReg_q_eq, hrip, add_off]; rfl
  -- i0b: jb +0x5e (taken -> 0x6b)
  have hcf0 : (Flags.sub .q (s.regs.get .rsi) (Value.trunc .q 3#64) s.flags).cf = true := by
    rw [hrsi, cmp_q_cf_lt _ 3 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]; omega
  have hc0b : canonical (e.base + 0x0b#64 + 2#64 + 0x5e#64) = true := by
    rw [show e.base + 0x0b#64 + 2#64 + 0x5e#64 = e.base + BitVec.ofNat 64 0x6b by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    exact hvalid.2 0x6b (by decide)
  have hs1 : X86.step i0b (X86.step i07 s) = { X86.step i07 s with rip := e.base + 0x6b#64 } := by
    rw [hs0]
    have hc : Cc.b.eval (Flags.sub .q (s.regs.get .rsi) (Value.trunc .q 3#64) s.flags) = true := by
      simp only [Cc.eval]; exact hcf0
    have h := X86.step_jcc (s := { s with flags := Flags.sub .q (s.regs.get .rsi) (Value.trunc .q 3#64) s.flags, rip := e.base + 0x0b#64 })
      (len := 2) .b 0x5e live (by intro _; exact hc0b)
    rw [show i0b = ⟨.jcc .b 0x5e, 2⟩ from rfl, h, hc]
    simp only [↓reduceIte, BitVec.add_assoc]
    rfl
  -- i6b: test rsi, rsi
  have ⟨fl2, orc2, hs2, hzf2, hdf2⟩ := step_test_q_rsi (X86.step i0b (X86.step i07 s)) (by rw [hs1, hs0]; exact live)
  have hzf_f : fl2.zf = false := by
    rw [hzf2, hs1, hs0]; simp only [hrsi, decide_eq_false_iff_not]
    intro he; have ht := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)] at ht
    omega
  have hs2' : X86.step i6b (X86.step i0b (X86.step i07 s)) =
      { s with flags := fl2, oracle := orc2, rip := e.base + 0x6e#64 } := by
    rw [hs2, hs1, hs0]; simp [add_off]
  -- i6e: je +0x4e (not taken -> 0x70)
  have hs3 : X86.step i6e (X86.step i6b (X86.step i0b (X86.step i07 s))) =
      { s with flags := fl2, oracle := orc2, rip := e.base + 0x70#64 } := by
    rw [hs2']
    have hc : Cc.e.eval fl2 = false := by simp only [Cc.eval]; exact hzf_f
    have h := X86.step_jcc (s := { s with flags := fl2, oracle := orc2, rip := e.base + 0x6e#64 })
      (len := 2) .e 0x4e live (by intro ht; rw [hc] at ht; contradiction)
    rw [show i6e = ⟨.jcc .e 0x4e, 2⟩ from rfl, h, hc]; simp [add_off]
  -- i70: movzx eax, [rdi]
  have hs4 : X86.step i70 (X86.step i6e (X86.step i6b (X86.step i0b (X86.step i07 s)))) =
      { s with regs := s.regs.set .rax (b0.setWidth 64), flags := fl2, oracle := orc2, rip := e.base + 0x73#64 } := by
    have h := step_movzx_d_b_base0 (s := X86.step i6e (X86.step i6b (X86.step i0b (X86.step i07 s))))
      (by rw [hs3]; exact live) .rax .rdi 3
    rw [show i70 = ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩ from rfl, h, hs3]
    simp [hrdi, hm0, add_off]; rfl
  -- i73: shl eax, 16
  have ⟨fl5, orc5, hs5, hdf5⟩ := step_shl_d_16 (X86.step i70 (X86.step i6e (X86.step i6b (X86.step i0b (X86.step i07 s)))))
    (by rw [hs4]; exact live) b0 (by rw [hs4]; simp)
  have hs5' : X86.step i73 (X86.step i70 (X86.step i6e (X86.step i6b (X86.step i0b (X86.step i07 s))))) =
      { s with regs := s.regs.set .rax ((b0.setWidth 32 <<< 16).setWidth 64), flags := fl5, oracle := orc5, rip := e.base + 0x76#64 } := by
    rw [show i73 = i10 from rfl, hs5, hs4]; simp [add_off]
  -- i76: cmp rsi, 2
  have hs6 : s1 =
      { s with
        regs := s.regs.set .rax ((b0.setWidth 32 <<< 16).setWidth 64),
        flags := Flags.sub .q (BitVec.ofNat 64 rem) (Value.trunc .q 2#64) fl5,
        oracle := orc5, rip := e.base + 0x7a#64 } := by
    have h := X86.step_cmp_reg_imm (s := X86.step i73 (X86.step i70 (X86.step i6e (X86.step i6b (X86.step i0b (X86.step i07 s))))))
      (len := 4) .q .rsi 2 (by rw [hs5']; exact live)
    change X86.step i76 _ = _
    rw [show i76 = ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩ from rfl, h, hs5']
    simp [getReg_q_eq, hrsi, add_off]
  have hcf6 : (Flags.sub .q (BitVec.ofNat 64 rem) (Value.trunc .q 2#64) fl5).cf = decide (rem < 2) := by
    rw [cmp_q_cf_lt _ 2 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdf : (Flags.sub .q (BitVec.ofNat 64 rem) (Value.trunc .q 2#64) fl5).df = s.flags.df := by
    rw [flags_df_sub, hdf5, hs4, hdf2, hs1, hs0, flags_df_sub]
  have ha0 : dataAccesses i07 s = some [] := rfl
  have ha1 : dataAccesses i0b (X86.step i07 s) = some [] := rfl
  have ha2 : dataAccesses i6b (X86.step i0b (X86.step i07 s)) = some [] := rfl
  have ha3 : dataAccesses i6e (X86.step i6b (X86.step i0b (X86.step i07 s))) = some [] := rfl
  have ha4 : dataAccesses i70 (X86.step i6e (X86.step i6b (X86.step i0b (X86.step i07 s)))) =
      some [⟨false, BitVec.ofNat 64 src, 1⟩] := by
    rw [show i70 = ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩ from rfl, dataAccess_movzx_base, hs3]
    simp [hrdi]
  have ha5 : dataAccesses i73 (X86.step i70 (X86.step i6e (X86.step i6b (X86.step i0b (X86.step i07 s))))) = some [] := rfl
  have ha6 : dataAccesses i76 (X86.step i73 (X86.step i70 (X86.step i6e (X86.step i6b (X86.step i0b (X86.step i07 s)))))) = some [] := rfl
  have ⟨tr, hrun, hmap⟩ : ∃ tr, Run (fetch e.base) s tr s1 ∧ tr.map Prod.snd = ins := by
    constructor
    constructor
    · exact run_step_at live hvalid hload hrip (by decide) d07 (by decide) <|
      run_step_at (by rw [hs0]; exact live) hvalid (by rw [hs0]; exact hload) (by rw [hs0]) (by decide) d0b (by decide) <|
      run_step_at (by rw [hs1, hs0]; exact live) hvalid (by rw [hs1, hs0]; exact hload) (by rw [hs1]) (by decide) d6b (by decide) <|
      run_step_at (by rw [hs2']; exact live) hvalid (by rw [hs2']; exact hload) (by rw [hs2']) (by decide) d6e (by decide) <|
      run_step_at (by rw [hs3]; exact live) hvalid (by rw [hs3]; exact hload) (by rw [hs3]) (by decide) d70 (by decide) <|
      run_step_at (by rw [hs4]; exact live) hvalid (by rw [hs4]; exact hload) (by rw [hs4]) (by decide) d73 (by decide) <|
      run_step_at (by rw [hs5']; exact live) hvalid (by rw [hs5']; exact hload) (by rw [hs5']) (by decide) d76 (by decide)
        (Run.nil _)
    · rfl
  refine ⟨tr, hrun, hmap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs6]; exact live
  · rw [hs6]
  · rw [hs6]
  · rw [hs6]; exact hdf
  · rw [hs6]; exact hcf6
  · rw [hs6]; simp
  · rw [hs6]; simp [hrdi]
  · rw [hs6]; simp [hrsi]
  · rw [hs6]; simp [hrdx]
  · rw [hs6]; simp [hr9]
  · rw [hs6]; simp
  · intro g hg; rw [hs6]; simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x hx
    simp only [ins, Lantern.Proofs.X86_64.Contract.observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [hs0]
    · rw [hs1, hs0]
    · rw [hs2']
    · rw [hs3]
    · rw [hs4]; simp
    · rw [hs5']; simp
  · simp only [ins, Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha2, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha3, List.nil_append]
    rw [dataBytes_step, (dataBytes_read1 e _ _ _ ha4).1]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha5, List.nil_append]
    rw [dataBytes_nil_access e false _ _ ha6, List.append_nil]
  · simp only [ins, Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha2, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha3, List.nil_append]
    rw [dataBytes_step, (dataBytes_read1 e _ _ _ ha4).2, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha5, List.nil_append]
    rw [dataBytes_nil_access e true _ _ ha6]

private theorem tail_mid (e : Lantern.Proofs.X86_64.Contract.Env) (s : Cpu)
    (src rem dst : Nat) (b0 b1 : BitVec 8)
    (htext : e.textSize = textSize) (hrem_lt : rem < 3)
    (live : s.ms = none) (hvalid : validBase e.base) (hload : loaded e.base s.mem)
    (hrip : s.rip = e.base + 0x85#64)
    (hrax : s.regs.get .rax = ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)).setWidth 64)
    (hrdi : s.regs.get .rdi = BitVec.ofNat 64 src)
    (hrsi : s.regs.get .rsi = BitVec.ofNat 64 rem)
    (hrdx : s.regs.get .rdx = BitVec.ofNat 64 dst)
    (hr9 : s.regs.get .r9 = e.base + 192#64)
    (hd0 : ∀ off < textSize, BitVec.ofNat 64 dst ≠ e.base + BitVec.ofNat 64 off)
    (hd1 : ∀ off < textSize, BitVec.ofNat 64 dst + 1#64 ≠ e.base + BitVec.ofNat 64 off) :
    let w : BitVec 32 := (b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| (0#8 : BitVec 8).setWidth 32
    let n3 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8
    let c0 := sextetByte (n3 / 2 ^ 18)
    let c1 := sextetByte (n3 / 2 ^ 12 % 64)
    let ins := [i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7]
    let s1 := ins.foldl (fun st i => X86.step i st) s
    ∃ tr, Run (fetch e.base) s tr s1 ∧
      tr.map Prod.snd = ins ∧
      s1.ms = none ∧
      s1.mem = writeBytes s.mem dst [c0, c1] ∧
      loaded e.base s1.mem ∧
      s1.rip = e.base + 0xab#64 ∧
      s1.flags.df = s.flags.df ∧
      s1.flags.cf = decide (rem < 2) ∧
      s1.regs.get .rax = w.setWidth 64 ∧
      s1.regs.get .rdi = BitVec.ofNat 64 src ∧
      s1.regs.get .rsi = BitVec.ofNat 64 rem ∧
      s1.regs.get .rdx = BitVec.ofNat 64 (dst + 2) ∧
      s1.regs.get .r9 = e.base + 192#64 ∧
      s1.regs.get .rsp = s.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s1.regs.get g = s.regs.get g) ∧
      (∀ x ∈ Lantern.Proofs.X86_64.Contract.observe s ins, x.1.regs.get .rsp = s.regs.get .rsp) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e false (Lantern.Proofs.X86_64.Contract.observe s ins) = [] ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e true (Lantern.Proofs.X86_64.Contract.observe s ins) =
        ([BitVec.ofNat 64 dst, BitVec.ofNat 64 (dst + 1)].filter fun q =>
          !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) := by
  intro w n3 c0 c1 ins s1
  have hw_eq : w = ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) := by
    simp [w]
  have hn3_eq : n3 = b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + (0#8 : BitVec 8).toNat := by simp [n3]
  have hrax' : s.regs.get .rax = w.setWidth 64 := by rw [hw_eq]; exact hrax
  -- i85: mov ecx, eax
  have hs0 : X86.step i85 s = { s with regs := s.regs.set .rcx (w.setWidth 64), rip := e.base + 0x87#64 } := by
    have h := step_mov_d_rcx_rax s live 2 w hrax'
    rw [show i85 = ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩ from rfl, h, hrip, add_off]
  -- i87: shr ecx, 18
  have ⟨fl1, orc1, hs1, hdf1⟩ := step_shr_d_rcx (X86.step i85 s) (by rw [hs0]; exact live) 18 3 (by decide) (by decide) w (by rw [hs0]; simp)
  have hk0 : (w >>> 18).toNat = n3 / 2 ^ 18 ∧ (w >>> 18).toNat < 64 := by
    have ⟨hd, hl⟩ := sextet0_toNat w (pack24_lt b0 b1 0#8)
    rw [pack24_toNat] at hd; rw [hn3_eq]; exact ⟨hd, hl⟩
  have hrcx1 : (w >>> 18).setWidth 64 = BitVec.ofNat 64 (n3 / 2 ^ 18) := by
    rw [toNat_setWidth64_lt64 hk0.2, hk0.1]
  have h18n : BitVec.toNat (18 : BitVec 8) = 18 := rfl
  have hs1' : X86.step i87 (X86.step i85 s) =
      { s with regs := (s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18)), flags := fl1, oracle := orc1, rip := e.base + 0x8a#64 } := by
    rw [show i87 = ⟨.shift .shr .d (.reg .rcx) (.imm8 18), 3⟩ from rfl, hs1, hs0, h18n, hrcx1, add_off]
  -- i8a: movzx r8d, [r9 + rcx]
  have hs2 : X86.step i8a (X86.step i87 (X86.step i85 s)) =
      { s with regs := ((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64), flags := fl1, oracle := orc1, rip := e.base + 0x8f#64 } := by
    have h := step_lookup_r8 (X86.step i87 (X86.step i85 s)) (by rw [hs1']; exact live) (by rw [hs1']; exact hload) .rcx (n3 / 2 ^ 18) (by rw [← hk0.1]; exact hk0.2) (by rw [hs1']; simp [hr9]) (by rw [hs1']; simp)
    rw [show i8a = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩ from rfl, h, hs1']
    simp [c0, add_off]
  -- i8f: mov [rdx], r8b
  have hs3 : X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s))) =
      { s with
        regs := ((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64),
        mem := s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec,
        flags := fl1, oracle := orc1, rip := e.base + 0x92#64 } := by
    have h := step_mov_b_rdx (X86.step i8a (X86.step i87 (X86.step i85 s))) (by rw [hs2]; exact live) 0 3 c0.toBitVec (by rw [hs2]; simp)
    rw [show i8f = ⟨.mov .b (.mem { base := some .rdx }) (.reg .r8), 3⟩ from rfl, h, hs2]
    simp [hrdx, BitVec.add_zero, add_off]
  have hload3 : loaded e.base (s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec) := loaded_write_ne hload _ _ hd0
  -- i92: mov ecx, eax
  have hs4 : X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s)))) =
      { s with
        regs := (((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64),
        mem := s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec,
        flags := fl1, oracle := orc1, rip := e.base + 0x94#64 } := by
    have h := step_mov_d_rcx_rax (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s)))) (by rw [hs3]; exact live) 2 w (by rw [hs3]; simp; exact hrax')
    rw [show i92 = ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩ from rfl, h, hs3]; simp [add_off]
  -- i94: shr ecx, 12
  have ⟨fl5, orc5, hs5, hdf5⟩ := step_shr_d_rcx (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s))))) (by rw [hs4]; exact live) 12 3 (by decide) (by decide) w (by rw [hs4]; simp)
  have h12n : BitVec.toNat (12 : BitVec 8) = 12 := rfl
  have hs5' : X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s))))) =
      { s with
        regs := ((((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64)).set .rcx ((w >>> 12).setWidth 64),
        mem := s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec,
        flags := fl5, oracle := orc5, rip := e.base + 0x97#64 } := by
    rw [show i94 = ⟨.shift .shr .d (.reg .rcx) (.imm8 12), 3⟩ from rfl, hs5, hs4, h12n, add_off]
  -- i97: and ecx, 63
  have ⟨fl6, orc6, hs6, hdf6⟩ := step_and_d_63 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s)))))) (by rw [hs5']; exact live) .rcx 3 (w >>> 12) (by rw [hs5']; simp)
  have hk1 : ((w >>> 12) &&& 63#32).toNat = n3 / 2 ^ 12 % 64 ∧ ((w >>> 12) &&& 63#32).toNat < 64 := by
    have ⟨hm, hl⟩ := sextet1_toNat w
    rw [pack24_toNat] at hm; rw [hn3_eq]; exact ⟨hm, hl⟩
  have hrcx6 : ((w >>> 12) &&& 63#32).setWidth 64 = BitVec.ofNat 64 (n3 / 2 ^ 12 % 64) := by
    rw [toNat_setWidth64_lt64 hk1.2, hk1.1]
  have hs6' : X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s)))))) =
      { s with
        regs := (((((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64)).set .rcx ((w >>> 12).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 12 % 64)),
        mem := s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec,
        flags := fl6, oracle := orc6, rip := e.base + 0x9a#64 } := by
    rw [show i97 = ⟨.bin .and .d (.reg .rcx) (.imm 63), 3⟩ from rfl, hs6, hs5', hrcx6, add_off]
  -- i9a: movzx r8d, [r9 + rcx]
  have hs7 : X86.step i9a (X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s))))))) =
      { s with
        regs := ((((((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64)).set .rcx ((w >>> 12).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 12 % 64))).set .r8 (c1.toBitVec.setWidth 64),
        mem := s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec,
        flags := fl6, oracle := orc6, rip := e.base + 0x9f#64 } := by
    have h := step_lookup_r8 (X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s))))))) (by rw [hs6']; exact live) (by rw [hs6']; exact hload3) .rcx (n3 / 2 ^ 12 % 64) (by rw [← hk1.1]; exact hk1.2) (by rw [hs6']; simp [hr9]) (by rw [hs6']; simp)
    rw [show i9a = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩ from rfl, h, hs6']
    simp [c1, add_off]
  -- i9f: mov [rdx + 1], r8b
  have hs8 : X86.step i9f (X86.step i9a (X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s)))))))) =
      { s with
        regs := ((((((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64)).set .rcx ((w >>> 12).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 12 % 64))).set .r8 (c1.toBitVec.setWidth 64),
        mem := (s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec).write (BitVec.ofNat 64 dst + 1#64) c1.toBitVec,
        flags := fl6, oracle := orc6, rip := e.base + 0xa3#64 } := by
    have h := step_mov_b_rdx (X86.step i9a (X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s)))))))) (by rw [hs7]; exact live) 1 4 c1.toBitVec (by rw [hs7]; simp)
    rw [show i9f = ⟨.mov .b (.mem { base := some .rdx, disp := 1 }) (.reg .r8), 4⟩ from rfl, h, hs7]
    simp [hrdx, add_off]
  have hload8 : loaded e.base ((s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec).write (BitVec.ofNat 64 dst + 1#64) c1.toBitVec) :=
    loaded_write_ne hload3 _ _ hd1
  -- ia3: add rdx, 2
  have ⟨fl9, hs9, hdf9⟩ := step_add_q_reg_imm (X86.step i9f (X86.step i9a (X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s))))))))) (by rw [hs8]; exact live) .rdx 2 dst (by rw [hs8]; simp [hrdx])
  have hs9' : X86.step ia3 (X86.step i9f (X86.step i9a (X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s))))))))) =
      { s with
        regs := (((((((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64)).set .rcx ((w >>> 12).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 12 % 64))).set .r8 (c1.toBitVec.setWidth 64)).set .rdx (BitVec.ofNat 64 (dst + 2)),
        mem := (s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec).write (BitVec.ofNat 64 dst + 1#64) c1.toBitVec,
        flags := fl9, oracle := orc6, rip := e.base + 0xa7#64 } := by
    rw [show ia3 = ⟨.bin .add .q (.reg .rdx) (.imm (BitVec.ofNat 64 2)), 4⟩ from rfl, hs9, hs8]; simp [add_off]
  -- ia7: cmp rsi, 2
  have hs10 : s1 =
      { s with
        regs := (((((((s.regs.set .rcx (w.setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 18))).set .r8 (c0.toBitVec.setWidth 64)).set .rcx (w.setWidth 64)).set .rcx ((w >>> 12).setWidth 64)).set .rcx (BitVec.ofNat 64 (n3 / 2 ^ 12 % 64))).set .r8 (c1.toBitVec.setWidth 64)).set .rdx (BitVec.ofNat 64 (dst + 2)),
        mem := (s.mem.write (BitVec.ofNat 64 dst) c0.toBitVec).write (BitVec.ofNat 64 dst + 1#64) c1.toBitVec,
        flags := Flags.sub .q (BitVec.ofNat 64 rem) (Value.trunc .q 2#64) fl9,
        oracle := orc6, rip := e.base + 0xab#64 } := by
    have h := X86.step_cmp_reg_imm (s := X86.step ia3 (X86.step i9f (X86.step i9a (X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s))))))))))
      (len := 4) .q .rsi 2 (by rw [hs9']; exact live)
    change X86.step ia7 _ = _
    rw [show ia7 = ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩ from rfl, h, hs9']
    simp [getReg_q_eq, hrsi, add_off]
  have hcf10 : (Flags.sub .q (BitVec.ofNat 64 rem) (Value.trunc .q 2#64) fl9).cf = decide (rem < 2) := by
    rw [cmp_q_cf_lt _ 2 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdf : (Flags.sub .q (BitVec.ofNat 64 rem) (Value.trunc .q 2#64) fl9).df = s.flags.df := by
    rw [flags_df_sub, hdf9, hs8, hdf6, hs5', hdf5, hs4, hdf1, hs0]
  have ha0 : dataAccesses i85 s = some [] := rfl
  have ha1 : dataAccesses i87 (X86.step i85 s) = some [] := rfl
  have ha2 : dataAccesses i8a (X86.step i87 (X86.step i85 s)) =
      some [⟨false, e.base + 192#64 + BitVec.ofNat 64 (n3 / 2 ^ 18), 1⟩] := by
    rw [show i8a = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩ from rfl, dataAccess_lookup_r8, hs1']
    simp [hr9]
  have ha3 : dataAccesses i8f (X86.step i8a (X86.step i87 (X86.step i85 s))) =
      some [⟨true, BitVec.ofNat 64 dst, 1⟩] := by
    rw [show i8f = ⟨.mov .b (.mem { base := some .rdx }) (.reg .r8), 3⟩ from rfl, dataAccess_mov_rdx, hs2]
    simp [hrdx, BitVec.add_zero]
  have ha4 : dataAccesses i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s)))) = some [] := rfl
  have ha5 : dataAccesses i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s))))) = some [] := rfl
  have ha6 : dataAccesses i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s)))))) = some [] := rfl
  have ha7 : dataAccesses i9a (X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s))))))) =
      some [⟨false, e.base + 192#64 + BitVec.ofNat 64 (n3 / 2 ^ 12 % 64), 1⟩] := by
    rw [show i9a = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩ from rfl, dataAccess_lookup_r8, hs6']
    simp [hr9]
  have ha8 : dataAccesses i9f (X86.step i9a (X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s)))))))) =
      some [⟨true, BitVec.ofNat 64 dst + 1#64, 1⟩] := by
    rw [show i9f = ⟨.mov .b (.mem { base := some .rdx, disp := 1 }) (.reg .r8), 4⟩ from rfl, dataAccess_mov_rdx, hs7]
    simp [hrdx]
  have ha9 : dataAccesses ia3 (X86.step i9f (X86.step i9a (X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s))))))))) = some [] := rfl
  have ha10 : dataAccesses ia7 (X86.step ia3 (X86.step i9f (X86.step i9a (X86.step i97 (X86.step i94 (X86.step i92 (X86.step i8f (X86.step i8a (X86.step i87 (X86.step i85 s)))))))))) = some [] := rfl
  have ⟨tr, hrun, hmap⟩ : ∃ tr, Run (fetch e.base) s tr s1 ∧ tr.map Prod.snd = ins := by
    constructor
    constructor
    · exact run_step_at live hvalid hload hrip (by decide) d85 (by decide) <|
      run_step_at (by rw [hs0]; exact live) hvalid (by rw [hs0]; exact hload) (by rw [hs0]) (by decide) d87 (by decide) <|
      run_step_at (by rw [hs1']; exact live) hvalid (by rw [hs1']; exact hload) (by rw [hs1']) (by decide) d8a (by decide) <|
      run_step_at (by rw [hs2]; exact live) hvalid (by rw [hs2]; exact hload) (by rw [hs2]) (by decide) d8f (by decide) <|
      run_step_at (by rw [hs3]; exact live) hvalid (by rw [hs3]; exact hload3) (by rw [hs3]) (by decide) d92 (by decide) <|
      run_step_at (by rw [hs4]; exact live) hvalid (by rw [hs4]; exact hload3) (by rw [hs4]) (by decide) d94 (by decide) <|
      run_step_at (by rw [hs5']; exact live) hvalid (by rw [hs5']; exact hload3) (by rw [hs5']) (by decide) d97 (by decide) <|
      run_step_at (by rw [hs6']; exact live) hvalid (by rw [hs6']; exact hload3) (by rw [hs6']) (by decide) d9a (by decide) <|
      run_step_at (by rw [hs7]; exact live) hvalid (by rw [hs7]; exact hload3) (by rw [hs7]) (by decide) d9f (by decide) <|
      run_step_at (by rw [hs8]; exact live) hvalid (by rw [hs8]; exact hload8) (by rw [hs8]) (by decide) da3 (by decide) <|
      run_step_at (by rw [hs9']; exact live) hvalid (by rw [hs9']; exact hload8) (by rw [hs9']) (by decide) da7 (by decide)
        (Run.nil _)
    · rfl
  refine ⟨tr, hrun, hmap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs10]; exact live
  · rw [hs10]; exact writeBytes_eq_writes2 s.mem dst c0 c1
  · rw [hs10]; exact hload8
  · rw [hs10]
  · rw [hs10]; exact hdf
  · rw [hs10]; exact hcf10
  · rw [hs10]; simp; exact hrax'
  · rw [hs10]; simp [hrdi]
  · rw [hs10]; simp [hrsi]
  · rw [hs10]; simp
  · rw [hs10]; simp [hr9]
  · rw [hs10]; simp
  · intro g hg; rw [hs10]; simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x hx
    simp only [ins, Lantern.Proofs.X86_64.Contract.observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [hs0]; simp
    · rw [hs1']; simp
    · rw [hs2]; simp
    · rw [hs3]; simp
    · rw [hs4]; simp
    · rw [hs5']; simp
    · rw [hs6']; simp
    · rw [hs7]; simp
    · rw [hs8]; simp
    · rw [hs9']; simp
  · simp only [ins, Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha1, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk0.1]; exact hk0.2) ha2).1, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha3).1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha4, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha5, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha6, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk1.1]; exact hk1.2) ha7).1, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha8).1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha9, List.nil_append]
    rw [dataBytes_nil_access e false _ _ ha10]
  · simp only [ins, Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha1, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk0.1]; exact hk0.2) ha2).2, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha3).2]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha4, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha5, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha6, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ (by rw [← hk1.1]; exact hk1.2) ha7).2, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha8).2]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha9, List.nil_append]
    rw [dataBytes_nil_access e true _ _ ha10, List.append_nil]
    simp [← List.filter_append, ← BitVec.ofNat_add]


private theorem dataBytes_ret_eq_nil (e : Lantern.Proofs.X86_64.Contract.Env)
    (w : Bool) (s : Cpu) (hbound : e.bound = 8)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    Lantern.Proofs.X86_64.Contract.dataBytes e w [(s, ibe)] = [] := by
  have hda : dataAccesses ibe s = some [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    simp [ibe, dataAccesses, hrsp]
  have hstack_all : ∀ q ∈ DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩,
      Lantern.Proofs.X86_64.Contract.stack e q := by
    intro q hq
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨k, hk, rfl⟩
    unfold Lantern.Proofs.X86_64.Contract.stack Lantern.Proofs.X86_64.Contract.stackLow
    rw [hbound]
    have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
      rw [show (8 : Val) = 8#64 from rfl, BitVec.add_sub_cancel]
    rw [hlow, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk
  cases w
  · simp only [Lantern.Proofs.X86_64.Contract.dataBytes, Lantern.Proofs.X86_64.Contract.accessList,
      Lantern.Proofs.X86_64.Contract.accessOf, hda, Option.getD_some,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte]
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    simp [hstack_all q hq]
  · simp [Lantern.Proofs.X86_64.Contract.dataBytes, Lantern.Proofs.X86_64.Contract.accessList,
      Lantern.Proofs.X86_64.Contract.accessOf, hda]

private theorem readN_writeBytes_eq (mem : Mem) (dst : Nat) (bs : List UInt8)
    (hfit : Fits dst bs.length) (a : Val) :
    ∀ n : Nat, (∀ k < n, ¬Within dst bs.length (a + BitVec.ofNat 64 k)) →
      (writeBytes mem dst bs).readN a n = mem.readN a n
  | 0, _ => rfl
  | n + 1, hdisj => by
    have ha0 : (writeBytes mem dst bs).read a = mem.read a := by
      apply writeBytes_read_outside _ _ _ hfit
      have := hdisj 0 (by omega)
      simpa [BitVec.add_zero] using this
    have ih : (writeBytes mem dst bs).readN (a + 1) n = mem.readN (a + 1) n := by
      apply readN_writeBytes_eq mem dst bs hfit (a + 1) n
      intro k hk
      rw [show (1 : Val) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
      exact hdisj (k + 1) (by omega)
    simp only [Mem.readN, ha0, ih]

private theorem readSize_q_writeBytes_eq (mem : Mem) (dst : Nat) (bs : List UInt8)
    (hfit : Fits dst bs.length) (a : Val)
    (hdisj : ∀ k < 8, ¬Within dst bs.length (a + BitVec.ofNat 64 k)) :
    (writeBytes mem dst bs).readSize .q a = mem.readSize .q a :=
  readN_writeBytes_eq mem dst bs hfit a 8 hdisj

theorem calls_eq_nil (e : Lantern.Proofs.X86_64.Contract.Env)
    (obs : List (Cpu × Instr)) (h : ∀ x ∈ obs, isCall x.2 = false) :
    Lantern.Proofs.X86_64.Contract.calls e obs = [] := by
  induction obs with
  | nil => rfl
  | cons x rest ih =>
    have hc : isCall x.2 = false := h x (by simp)
    have hnone : Lantern.Proofs.X86_64.Contract.callName e x.1 x.2 = none := by
      cases ho : x.2.op <;> simp [isCall, Lantern.Proofs.X86_64.Contract.callName, ho] at hc ⊢
    simp only [Lantern.Proofs.X86_64.Contract.calls, List.filterMap_cons, hnone]
    exact ih fun y hy => h y (by simp [hy])

theorem stackUse_eq_8 (e : Lantern.Proofs.X86_64.Contract.Env)
    (obs : List (Cpu × Instr)) (hne : obs ≠ [])
    (hrsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) :
    Lantern.Proofs.X86_64.Contract.stackUse e obs = 8 := by
  have hfold : ∀ (l : List (Cpu × Instr)) (acc : Nat),
      (∀ x ∈ l, x.1.regs.get .rsp = e.cpu.regs.get .rsp) →
      l.foldl (fun a x => max a (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) acc =
        if l.isEmpty then acc else max acc 8 := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons x rest ih =>
      intro acc hl
      have hx : x.1.regs.get .rsp = e.cpu.regs.get .rsp := hl x (by simp)
      have h8 : (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8 := by
        rw [hx, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
      simp only [List.foldl_cons, h8, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ih (max acc 8) fun y hy => hl y (by simp [hy])]
      cases rest <;> simp [Nat.max_assoc]
  unfold Lantern.Proofs.X86_64.Contract.stackUse
  rw [hfold obs 0 hrsp]
  cases obs with
  | nil => contradiction
  | cons _ _ => simp

private theorem exec_tail0 (e : Lantern.Proofs.X86_64.Contract.Env) (s : Cpu) (dst : Nat)
    (hbound : e.bound = 8)
    (live : s.ms = none) (hvalid : validBase e.base) (hload : loaded e.base s.mem)
    (hrip : s.rip = e.base + 7#64)
    (hrsi : s.regs.get .rsi = 0#64)
    (hrdx : s.regs.get .rdx = BitVec.ofNat 64 dst)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hrc : canonical (s.mem.readSize .q (e.cpu.regs.get .rsp)) = true) :
    let f := tail0Instrs.foldl (fun st i => X86.step i st) s
    ∃ tr, Run (fetch e.base) s tr f ∧
      tr.map Prod.snd = tail0Instrs ∧
      f.mem = s.mem ∧
      f.rip = s.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
      f.regs.get .rdx = BitVec.ofNat 64 dst ∧
      f.flags.df = s.flags.df ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = s.regs.get g) ∧
      (∀ x ∈ Lantern.Proofs.X86_64.Contract.observe s tail0Instrs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e false (Lantern.Proofs.X86_64.Contract.observe s tail0Instrs) = [] ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e true (Lantern.Proofs.X86_64.Contract.observe s tail0Instrs) = [] := by
  intro f
  -- i07: cmp rsi, 3
  have hs0 : X86.step i07 s =
      { s with flags := Flags.sub .q 0#64 (Value.trunc .q 3#64) s.flags, rip := e.base + 0x0b#64 } := by
    have h := X86.step_cmp_reg_imm (s := s) (len := 4) .q .rsi 3 live
    rw [show i07 = ⟨.bin .cmp .q (.reg .rsi) (.imm 3), 4⟩ from rfl, h, getReg_q_eq, hrsi, hrip, add_off]; rfl
  have hcf0 : (Flags.sub .q 0#64 (Value.trunc .q 3#64) s.flags).cf = true := by
    rw [cmp_q_cf_lt _ 3 (by decide)]; decide
  -- i0b: jb +0x5e (taken -> 0x6b)
  have hc0b : canonical (e.base + 0x0b#64 + 2#64 + 0x5e#64) = true := by
    rw [show e.base + 0x0b#64 + 2#64 + 0x5e#64 = e.base + BitVec.ofNat 64 0x6b by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    exact hvalid.2 0x6b (by decide)
  have hs1 : X86.step i0b (X86.step i07 s) = { X86.step i07 s with rip := e.base + 0x6b#64 } := by
    rw [hs0]
    have hc : Cc.b.eval (Flags.sub .q 0#64 (Value.trunc .q 3#64) s.flags) = true := by simp only [Cc.eval]; exact hcf0
    have h := X86.step_jcc (s := { s with flags := Flags.sub .q 0#64 (Value.trunc .q 3#64) s.flags, rip := e.base + 0x0b#64 })
      (len := 2) .b 0x5e live (by intro _; exact hc0b)
    rw [show i0b = ⟨.jcc .b 0x5e, 2⟩ from rfl, h, hc]
    simp only [↓reduceIte, BitVec.add_assoc]; rfl
  -- i6b: test rsi, rsi
  have ⟨fl2, orc2, hs2, hzf2, hdf2⟩ := step_test_q_rsi (X86.step i0b (X86.step i07 s)) (by rw [hs1, hs0]; exact live)
  have hzf_t : fl2.zf = true := by rw [hzf2, hs1, hs0]; simp [hrsi]
  have hs2' : X86.step i6b (X86.step i0b (X86.step i07 s)) =
      { s with flags := fl2, oracle := orc2, rip := e.base + 0x6e#64 } := by
    rw [hs2, hs1, hs0]; simp [add_off]
  -- i6e: je +0x4e (taken -> 0xbe)
  have hc6e : canonical (e.base + 0x6e#64 + 2#64 + 0x4e#64) = true := by
    rw [show e.base + 0x6e#64 + 2#64 + 0x4e#64 = e.base + BitVec.ofNat 64 0xbe by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    exact hvalid.2 0xbe (by decide)
  have hs3 : X86.step i6e (X86.step i6b (X86.step i0b (X86.step i07 s))) =
      { s with flags := fl2, oracle := orc2, rip := e.base + 0xbe#64 } := by
    rw [hs2']
    have hc : Cc.e.eval fl2 = true := by simp only [Cc.eval]; exact hzf_t
    have h := X86.step_jcc (s := { s with flags := fl2, oracle := orc2, rip := e.base + 0x6e#64 })
      (len := 2) .e 0x4e live (by intro _; exact hc6e)
    rw [show i6e = ⟨.jcc .e 0x4e, 2⟩ from rfl, h, hc]
    simp only [↓reduceIte, BitVec.add_assoc]; rfl
  -- ibe: ret
  have hs4 : f =
      { s with
        regs := s.regs.set .rsp (e.cpu.regs.get .rsp + 8),
        flags := fl2, oracle := orc2,
        rip := s.mem.readSize .q (e.cpu.regs.get .rsp) } := by
    change X86.step ibe _ = _
    have h := step_ret (s := X86.step i6e (X86.step i6b (X86.step i0b (X86.step i07 s)))) 1
      (by rw [hs3]; exact live) (by rw [hs3]; simp [hrsp]; exact hrc)
    rw [show ibe = ⟨.ret, 1⟩ from rfl, h, hs3]; simp [hrsp]
  have hdf : fl2.df = s.flags.df := by rw [hdf2, hs1, hs0]; exact flags_df_sub _ _ _ _
  have ha0 : dataAccesses i07 s = some [] := rfl
  have ha1 : dataAccesses i0b (X86.step i07 s) = some [] := rfl
  have ha2 : dataAccesses i6b (X86.step i0b (X86.step i07 s)) = some [] := rfl
  have ha3 : dataAccesses i6e (X86.step i6b (X86.step i0b (X86.step i07 s))) = some [] := rfl
  have ⟨tr, hrun, hmap⟩ : ∃ tr, Run (fetch e.base) s tr f ∧ tr.map Prod.snd = tail0Instrs := by
    constructor
    constructor
    · exact run_step_at live hvalid hload hrip (by decide) d07 (by decide) <|
      run_step_at (by rw [hs0]; exact live) hvalid (by rw [hs0]; exact hload) (by rw [hs0]) (by decide) d0b (by decide) <|
      run_step_at (by rw [hs1, hs0]; exact live) hvalid (by rw [hs1, hs0]; exact hload) (by rw [hs1]) (by decide) d6b (by decide) <|
      run_step_at (by rw [hs2']; exact live) hvalid (by rw [hs2']; exact hload) (by rw [hs2']) (by decide) d6e (by decide) <|
      run_step_at (by rw [hs3]; exact live) hvalid (by rw [hs3]; exact hload) (by rw [hs3]) (by decide) dbe (by decide) (Run.nil _)
    · rfl
  refine ⟨tr, hrun, hmap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs4]
  · rw [hs4]
  · rw [hs4]; simp
  · rw [hs4]; simp [hrdx]
  · rw [hs4]; exact hdf
  · intro g hg; rw [hs4]; simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x hx
    simp only [tail0Instrs, Lantern.Proofs.X86_64.Contract.observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hrsp
    · rw [hs0]; exact hrsp
    · rw [hs1, hs0]; exact hrsp
    · rw [hs2']; exact hrsp
    · rw [hs3]; exact hrsp
  · simp only [tail0Instrs, Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha2, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha3, List.nil_append]
    exact dataBytes_ret_eq_nil e false _ hbound (by rw [hs3]; exact hrsp)
  · simp only [tail0Instrs, Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha0, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha2, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha3, List.nil_append]
    exact dataBytes_ret_eq_nil e true _ hbound (by rw [hs3]; exact hrsp)

private theorem exec_tail1 (e : Lantern.Proofs.X86_64.Contract.Env) (m : Memory) (s : Cpu)
    (src dst : Nat)
    (htext : e.textSize = textSize) (hbound : e.bound = 8)
    (hcode : ∀ p, Within dst 2 p → ∀ off < textSize, p ≠ e.base + BitVec.ofNat 64 off)
    (live : s.ms = none) (hvalid : validBase e.base) (hload : loaded e.base s.mem)
    (hrip : s.rip = e.base + 7#64)
    (hrdi : s.regs.get .rdi = BitVec.ofNat 64 src)
    (hrsi : s.regs.get .rsi = 1#64)
    (hrdx : s.regs.get .rdx = BitVec.ofNat 64 dst)
    (hr9 : s.regs.get .r9 = e.base + 192#64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hm0 : s.mem.read (BitVec.ofNat 64 src) = (byteAt m src).toBitVec)
    (hfits_d : Fits dst 2)
    (hret_canon : canonical (s.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hret_apart : ∀ k < 8, ¬Within dst 2 (e.cpu.regs.get .rsp + BitVec.ofNat 64 k)) :
    let f := tail1Instrs.foldl (fun st i => X86.step i st) s
    ∃ tr, Run (fetch e.base) s tr f ∧
      tr.map Prod.snd = tail1Instrs ∧
      f.mem = writeBytes s.mem dst (encodeRange m src 1) ∧
      f.rip = s.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
      f.regs.get .rdx = BitVec.ofNat 64 (dst + encodedLen 1) ∧
      f.flags.df = s.flags.df ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = s.regs.get g) ∧
      (∀ x ∈ Lantern.Proofs.X86_64.Contract.observe s tail1Instrs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e false (Lantern.Proofs.X86_64.Contract.observe s tail1Instrs) =
        (((List.range 1).map fun j => BitVec.ofNat 64 (src + j)).filter fun q =>
          !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e true (Lantern.Proofs.X86_64.Contract.observe s tail1Instrs) =
        (((List.range (encodedLen 1)).map fun j => BitVec.ofNat 64 (dst + j)).filter fun q =>
          !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) := by
  intro f
  let b0 := (byteAt m src).toBitVec
  have hd0 : ∀ off < textSize, BitVec.ofNat 64 dst ≠ e.base + BitVec.ofNat 64 off := by
    simpa [BitVec.add_zero] using hcode _ (within_add_lt dst 2 0 hfits_d (by decide))
  have hd1 : ∀ off < textSize, BitVec.ofNat 64 dst + 1#64 ≠ e.base + BitVec.ofNat 64 off :=
    hcode _ (within_add_lt dst 2 1 hfits_d (by decide))
  have ⟨tr1, hrun1, hm1', hlive1, hmem1, hrip1, hdf1, hcf1, hrax1, hrdi1, hrsi1, hrdx1, hr91, hrsp1, hcs1, hobs1, hdr1, hdw1⟩ :=
    tail_head e m s src 1 dst (by omega) (by decide) live hvalid hload hrip hrdi hrsi hrdx hr9 hm0
  have hload1 : loaded e.base ([i07, i0b, i6b, i6e, i70, i73, i76].foldl (fun st i => X86.step i st) s).mem := by
    rw [hmem1]; exact hload
  let s1 := [i07, i0b, i6b, i6e, i70, i73, i76].foldl (fun st i => X86.step i st) s
  -- i7a: jb +0x09 (taken -> 0x85)
  have hcf1_t : s1.flags.cf = true := by rw [hcf1]; rfl
  have hc7a : canonical (e.base + 0x7a#64 + 2#64 + 0x09#64) = true := by
    rw [show e.base + 0x7a#64 + 2#64 + 0x09#64 = e.base + BitVec.ofNat 64 0x85 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    exact hvalid.2 0x85 (by decide)
  have hs_7a : X86.step i7a s1 = { s1 with rip := e.base + 0x85#64 } := by
    have hc : Cc.b.eval s1.flags = true := by simp only [Cc.eval]; exact hcf1_t
    have h := X86.step_jcc (s := s1) (len := 2) .b 0x09 hlive1 (by intro _; rw [hrip1]; exact hc7a)
    rw [show i7a = ⟨.jcc .b 0x09, 2⟩ from rfl, h, hc, hrip1]
    simp only [↓reduceIte, BitVec.add_assoc]; rfl
  have hrax_7a : (X86.step i7a s1).regs.get .rax =
      ((b0.setWidth 32 <<< 16) ||| ((0#8).setWidth 32 <<< 8)).setWidth 64 := by
    rw [hs_7a, hrax1]; simp [b0]
  have ⟨tr2, hrun2, hm2', hlive2, hmem2, hload2, hrip2, hdf2, hcf2, hrax2, hrdi2, hrsi2, hrdx2, hr92, hrsp2, hcs2, hobs2, hdr2, hdw2⟩ :=
    tail_mid e (X86.step i7a s1) src 1 dst b0 0#8 htext (by decide)
      (by rw [hs_7a]; exact hlive1) hvalid (by rw [hs_7a]; exact hload1)
      (by rw [hs_7a]) hrax_7a (by rw [hs_7a]; exact hrdi1) (by rw [hs_7a]; exact hrsi1)
      (by rw [hs_7a]; exact hrdx1) (by rw [hs_7a]; exact hr91) hd0 hd1
  let s2 := [i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7].foldl (fun st i => X86.step i st) (X86.step i7a s1)
  -- iab: jb +0x11 (taken -> 0xbe)
  have hcf2_t : s2.flags.cf = true := by rw [hcf2]; rfl
  have hcab : canonical (e.base + 0xab#64 + 2#64 + 0x11#64) = true := by
    rw [show e.base + 0xab#64 + 2#64 + 0x11#64 = e.base + BitVec.ofNat 64 0xbe by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    exact hvalid.2 0xbe (by decide)
  have hs_ab : X86.step iab s2 = { s2 with rip := e.base + 0xbe#64 } := by
    have hc : Cc.b.eval s2.flags = true := by simp only [Cc.eval]; exact hcf2_t
    have h := X86.step_jcc (s := s2) (len := 2) .b 0x11 hlive2 (by intro _; rw [hrip2]; exact hcab)
    rw [show iab = ⟨.jcc .b 0x11, 2⟩ from rfl, h, hc, hrip2]
    simp only [↓reduceIte, BitVec.add_assoc]; rfl
  have hmem_enc : s2.mem = writeBytes s.mem dst (encodeRange m src 1) := by
    rw [hmem2, hs_7a, hmem1, encodeRange_one]
    have h0 : (0#8 : BitVec 8).toNat = 0 := rfl
    have hb0n : b0.toNat = (byteAt m src).toNat := UInt8.toNat_toBitVec _
    simp only [h0, hb0n, Nat.zero_mul, Nat.add_zero]
  have hret_eq : s2.mem.readSize .q (e.cpu.regs.get .rsp) = s.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hmem_enc]
    have hlen1 : (encodeRange m src 1).length = 2 := by rw [encodeRange_length]; rfl
    apply readSize_q_writeBytes_eq s.mem dst (encodeRange m src 1)
    · rw [hlen1]; exact hfits_d
    · rw [hlen1]; exact hret_apart
  have hs_ret : f =
      { X86.step iab s2 with
        regs := (X86.step iab s2).regs.set .rsp (e.cpu.regs.get .rsp + 8),
        rip := s.mem.readSize .q (e.cpu.regs.get .rsp) } := by
    have hf_eq : f = X86.step ibe (X86.step iab s2) := rfl
    have hrsp_ab : (X86.step iab s2).regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs_ab, hrsp2, hs_7a, hrsp1, hrsp]
    have hrc_ab : canonical ((X86.step iab s2).mem.readSize .q ((X86.step iab s2).regs.get .rsp)) = true := by
      rw [hrsp_ab, hs_ab, hret_eq]; exact hret_canon
    have h := step_ret (s := X86.step iab s2) 1 (by rw [hs_ab]; exact hlive2) hrc_ab
    rw [hf_eq, show ibe = ⟨.ret, 1⟩ from rfl, h, hrsp_ab, hs_ab, hret_eq]
  have htr_ab_ret : ∃ tr3, Run (fetch e.base) s2 tr3 f ∧ tr3.map Prod.snd = [iab, ibe] := by
    constructor
    constructor
    · exact run_step_at hlive2 hvalid hload2 hrip2 (by decide) dab (by decide) <|
      run_step_at (by rw [hs_ab]; exact hlive2) hvalid (by rw [hs_ab]; exact hload2) (by rw [hs_ab]) (by decide) dbe (by decide)
        (Run.nil _)
    · rfl
  rcases htr_ab_ret with ⟨tr3, hrun3, hm3'⟩
  have hobs_eq : Lantern.Proofs.X86_64.Contract.observe s tail1Instrs =
      Lantern.Proofs.X86_64.Contract.observe s [i07, i0b, i6b, i6e, i70, i73, i76] ++
      ([(s1, i7a)] ++ (Lantern.Proofs.X86_64.Contract.observe (X86.step i7a s1) [i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7] ++
        [(s2, iab), (X86.step iab s2, ibe)])) := by
    have ht : tail1Instrs = [i07, i0b, i6b, i6e, i70, i73, i76] ++
        ([i7a] ++ ([i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7] ++ [iab, ibe])) := rfl
    rw [ht, observe_append, observe_append, observe_append]
    rfl
  have hrun12 : Run (fetch e.base) s1 ((s1.rip, i7a) :: tr2) s2 :=
    run_step_at hlive1 hvalid hload1 hrip1 (by decide) d7a (by decide) hrun2
  refine ⟨tr1 ++ ((s1.rip, i7a) :: tr2) ++ tr3, Run.append (Run.append hrun1 hrun12) hrun3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [List.map_append, hm1', hm2', hm3', tail1Instrs]
  · rw [hs_ret, hs_ab, hmem_enc]
  · rw [hs_ret]
  · rw [hs_ret]; simp
  · rw [hs_ret]; simp [hs_ab]; rw [hrdx2]; rfl
  · rw [hs_ret, hs_ab, hdf2, hs_7a, hdf1]
  · intro g hg
    rw [hs_ret]; simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hg' : s2.regs.get g = s.regs.get g := by
      have hmem : g ∈ sysvCalleeSaved := by simp [sysvCalleeSaved, hg]
      rw [hcs2 g hmem, hs_7a, hcs1 g hmem]
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs_ab, hg']
  · intro x hx
    rw [hobs_eq, List.mem_append, List.mem_append, List.mem_append] at hx
    rcases hx with h | h | h | h
    · rw [hobs1 x h, hrsp]
    · simp at h; rw [h, hrsp1, hrsp]
    · rw [hobs2 x h, hs_7a, hrsp1, hrsp]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rw [hrsp2, hs_7a, hrsp1, hrsp]
      · rw [hs_ab, hrsp2, hs_7a, hrsp1, hrsp]
  · have ha_7a : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s1, i7a)] = [] := dataBytes_nil_access e false _ _ rfl
    have ha_ab : dataAccesses iab s2 = some [] := rfl
    rw [hobs_eq, dataBytes_append, dataBytes_append, dataBytes_append, hdr1, ha_7a, hdr2]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha_ab, List.nil_append]
    rw [dataBytes_ret_eq_nil e false _ hbound (by rw [hs_ab, hrsp2, hs_7a, hrsp1, hrsp])]
    simp [List.range_succ]
  · have ha_7a : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s1, i7a)] = [] := dataBytes_nil_access e true _ _ rfl
    have ha_ab : dataAccesses iab s2 = some [] := rfl
    rw [hobs_eq, dataBytes_append, dataBytes_append, dataBytes_append, hdw1, ha_7a, hdw2]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha_ab, List.nil_append]
    rw [dataBytes_ret_eq_nil e true _ hbound (by rw [hs_ab, hrsp2, hs_7a, hrsp1, hrsp])]
    simp [encodedLen, List.range_succ]

private theorem exec_tail2 (e : Lantern.Proofs.X86_64.Contract.Env) (m : Memory) (s : Cpu)
    (src dst : Nat)
    (htext : e.textSize = textSize) (hbound : e.bound = 8)
    (hcode : ∀ p, Within dst 3 p → ∀ off < textSize, p ≠ e.base + BitVec.ofNat 64 off)
    (live : s.ms = none) (hvalid : validBase e.base) (hload : loaded e.base s.mem)
    (hrip : s.rip = e.base + 7#64)
    (hrdi : s.regs.get .rdi = BitVec.ofNat 64 src)
    (hrsi : s.regs.get .rsi = 2#64)
    (hrdx : s.regs.get .rdx = BitVec.ofNat 64 dst)
    (hr9 : s.regs.get .r9 = e.base + 192#64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hm0 : s.mem.read (BitVec.ofNat 64 src) = (byteAt m src).toBitVec)
    (hm1 : s.mem.read (BitVec.ofNat 64 (src + 1)) = (byteAt m (src + 1)).toBitVec)
    (hfits_d : Fits dst 3)
    (hret_canon : canonical (s.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hret_apart : ∀ k < 8, ¬Within dst 3 (e.cpu.regs.get .rsp + BitVec.ofNat 64 k)) :
    let f := tail2Instrs.foldl (fun st i => X86.step i st) s
    ∃ tr, Run (fetch e.base) s tr f ∧
      tr.map Prod.snd = tail2Instrs ∧
      f.mem = writeBytes s.mem dst (encodeRange m src 2) ∧
      f.rip = s.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
      f.regs.get .rdx = BitVec.ofNat 64 (dst + encodedLen 2) ∧
      f.flags.df = s.flags.df ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = s.regs.get g) ∧
      (∀ x ∈ Lantern.Proofs.X86_64.Contract.observe s tail2Instrs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e false (Lantern.Proofs.X86_64.Contract.observe s tail2Instrs) =
        (((List.range 2).map fun j => BitVec.ofNat 64 (src + j)).filter fun q =>
          !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e true (Lantern.Proofs.X86_64.Contract.observe s tail2Instrs) =
        (((List.range (encodedLen 2)).map fun j => BitVec.ofNat 64 (dst + j)).filter fun q =>
          !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) := by
  intro f
  let b0 := (byteAt m src).toBitVec
  let b1 := (byteAt m (src + 1)).toBitVec
  let w : BitVec 32 := (b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)
  let n2 := b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8
  let c2 := sextetByte (n2 / 2 ^ 6 % 64)
  have hd0 : ∀ off < textSize, BitVec.ofNat 64 dst ≠ e.base + BitVec.ofNat 64 off := by
    simpa [BitVec.add_zero] using hcode _ (within_add_lt dst 3 0 hfits_d (by decide))
  have hd1 : ∀ off < textSize, BitVec.ofNat 64 dst + 1#64 ≠ e.base + BitVec.ofNat 64 off :=
    hcode _ (within_add_lt dst 3 1 hfits_d (by decide))
  have hd2 : ∀ off < textSize, BitVec.ofNat 64 dst + 2#64 ≠ e.base + BitVec.ofNat 64 off :=
    hcode _ (within_add_lt dst 3 2 hfits_d (by decide))
  have ⟨tr1, hrun1, hm1', hlive1, hmem1, hrip1, hdf1, hcf1, hrax1, hrdi1, hrsi1, hrdx1, hr91, hrsp1, hcs1, hobs1, hdr1, hdw1⟩ :=
    tail_head e m s src 2 dst (by omega) (by decide) live hvalid hload hrip hrdi hrsi hrdx hr9 hm0
  have hload1 : loaded e.base ([i07, i0b, i6b, i6e, i70, i73, i76].foldl (fun st i => X86.step i st) s).mem := by
    rw [hmem1]; exact hload
  let s1 := [i07, i0b, i6b, i6e, i70, i73, i76].foldl (fun st i => X86.step i st) s
  -- i7a: jb +0x09 (not taken -> 0x7c)
  have hcf1_f : s1.flags.cf = false := by rw [hcf1]; rfl
  have hs_7a : X86.step i7a s1 = { s1 with rip := e.base + 0x7c#64 } := by
    have hc : Cc.b.eval s1.flags = false := by simp only [Cc.eval]; exact hcf1_f
    have h := X86.step_jcc (s := s1) (len := 2) .b 0x09 hlive1 (by intro ht; rw [hc] at ht; contradiction)
    rw [show i7a = ⟨.jcc .b 0x09, 2⟩ from rfl, h, hc, hrip1, add_off]; rfl
  -- i7c: movzx ecx, [rdi + 1]
  have hs_7c : X86.step i7c (X86.step i7a s1) =
      { s1 with regs := s1.regs.set .rcx (b1.setWidth 64), rip := e.base + 0x80#64 } := by
    have h := step_movzx_d_b_base_disp (s := X86.step i7a s1) (by rw [hs_7a]; exact hlive1) .rcx .rdi 1 4
    rw [show i7c = ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 1 }), 4⟩ from rfl, h, hs_7a, hrdi1, hmem1]
    have h1 : BitVec.ofNat 64 src + (1 : Val) = BitVec.ofNat 64 (src + 1) := by
      rw [show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    rw [h1, hm1, add_off]
  -- i80: shl ecx, 8
  have ⟨fl_80, orc_80, hs_80, hdf_80⟩ := step_shl_d_8 (X86.step i7c (X86.step i7a s1))
    (by rw [hs_7c]; exact hlive1) b1 (by rw [hs_7c]; simp)
  have hs_80' : X86.step i80 (X86.step i7c (X86.step i7a s1)) =
      { s1 with
        regs := (s1.regs.set .rcx (b1.setWidth 64)).set .rcx ((b1.setWidth 32 <<< 8).setWidth 64),
        flags := fl_80, oracle := orc_80, rip := e.base + 0x83#64 } := by
    rw [show i80 = i17 from rfl, hs_80, hs_7c]
    simp only [BitVec.add_assoc]
    rfl
  -- i83: or eax, ecx
  have ⟨fl_83, orc_83, hs_83, hdf_83⟩ := step_or_d_rax_rcx (X86.step i80 (X86.step i7c (X86.step i7a s1)))
    (by rw [hs_80']; exact hlive1) (b0.setWidth 32 <<< 16) (b1.setWidth 32 <<< 8)
    (by rw [hs_80']; simp; exact hrax1) (by rw [hs_80']; simp)
  have hs_83' : X86.step i83 (X86.step i80 (X86.step i7c (X86.step i7a s1))) =
      { s1 with
        regs := ((s1.regs.set .rcx (b1.setWidth 64)).set .rcx ((b1.setWidth 32 <<< 8).setWidth 64)).set .rax (w.setWidth 64),
        flags := fl_83, oracle := orc_83, rip := e.base + 0x85#64 } := by
    rw [show i83 = i1a from rfl, hs_83, hs_80']; simp [w, add_off]
  let sm := X86.step i83 (X86.step i80 (X86.step i7c (X86.step i7a s1)))
  have htr_m : ∃ trm, Run (fetch e.base) s1 trm sm ∧ trm.map Prod.snd = [i7a, i7c, i80, i83] := by
    constructor
    constructor
    · exact run_step_at hlive1 hvalid hload1 hrip1 (by decide) d7a (by decide) <|
      run_step_at (by rw [hs_7a]; exact hlive1) hvalid (by rw [hs_7a]; exact hload1) (by rw [hs_7a]) (by decide) d7c (by decide) <|
      run_step_at (by rw [hs_7c]; exact hlive1) hvalid (by rw [hs_7c]; exact hload1) (by rw [hs_7c]) (by decide) d80 (by decide) <|
      run_step_at (by rw [hs_80']; exact hlive1) hvalid (by rw [hs_80']; exact hload1) (by rw [hs_80']) (by decide) d83 (by decide)
        (Run.nil _)
    · rfl
  rcases htr_m with ⟨trm, hrunm, hmm'⟩
  have hsm_live : sm.ms = none := by dsimp only [sm]; rw [hs_83']; exact hlive1
  have hsm_load : loaded e.base sm.mem := by dsimp only [sm]; rw [hs_83']; exact hload1
  have hsm_rip : sm.rip = e.base + 0x85#64 := by dsimp only [sm]; rw [hs_83']
  have hsm_rax : sm.regs.get .rax = w.setWidth 64 := by dsimp only [sm]; rw [hs_83']; simp
  have hsm_rdi : sm.regs.get .rdi = BitVec.ofNat 64 src := by dsimp only [sm]; rw [hs_83']; simp; exact hrdi1
  have hsm_rsi : sm.regs.get .rsi = BitVec.ofNat 64 2 := by dsimp only [sm]; rw [hs_83']; simp; exact hrsi1
  have hsm_rdx : sm.regs.get .rdx = BitVec.ofNat 64 dst := by dsimp only [sm]; rw [hs_83']; simp; exact hrdx1
  have hsm_r9 : sm.regs.get .r9 = e.base + 192#64 := by dsimp only [sm]; rw [hs_83']; simp; exact hr91
  have hsm_df : sm.flags.df = s.flags.df := by
    dsimp only [sm]; rw [hs_83', hdf_83, hs_80', hdf_80, hs_7c]; exact hdf1
  have ⟨tr2, hrun2, hm2', hlive2, hmem2, hload2, hrip2, hdf2, hcf2, hrax2, hrdi2, hrsi2, hrdx2, hr92, hrsp2, hcs2, hobs2, hdr2, hdw2⟩ :=
    tail_mid e sm src 2 dst b0 b1 htext (by decide) hsm_live hvalid hsm_load hsm_rip hsm_rax hsm_rdi hsm_rsi hsm_rdx hsm_r9 hd0 hd1
  let s2 := [i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7].foldl (fun st i => X86.step i st) sm
  -- iab: jb +0x11 (not taken -> 0xad)
  have hcf2_f : s2.flags.cf = false := by rw [hcf2]; rfl
  have hs_ab : X86.step iab s2 = { s2 with rip := e.base + 0xad#64 } := by
    have hc : Cc.b.eval s2.flags = false := by simp only [Cc.eval]; exact hcf2_f
    have h := X86.step_jcc (s := s2) (len := 2) .b 0x11 hlive2 (by intro ht; rw [hc] at ht; contradiction)
    rw [show iab = ⟨.jcc .b 0x11, 2⟩ from rfl, h, hc, hrip2, add_off]; rfl
  have hrax2' : s2.regs.get .rax = w.setWidth 64 := by
    rw [hrax2]; simp [w]
  -- iad: shr eax, 6
  have ⟨fl_ad, orc_ad, hs_ad, hdf_ad⟩ := step_shr_d_rax (X86.step iab s2)
    (by rw [hs_ab]; exact hlive2) 6 3 (by decide) (by decide) w (by rw [hs_ab]; exact hrax2')
  have hs_ad' : X86.step iad (X86.step iab s2) =
      { s2 with regs := s2.regs.set .rax ((w >>> 6).setWidth 64), flags := fl_ad, oracle := orc_ad, rip := e.base + 0xb0#64 } := by
    rw [show iad = ⟨.shift .shr .d (.reg .rax) (.imm8 6), 3⟩ from rfl, hs_ad, hs_ab]; simp [add_off]
  -- ib0: and eax, 63
  have ⟨fl_b0, orc_b0, hs_b0, hdf_b0⟩ := step_and_d_63 (X86.step iad (X86.step iab s2))
    (by rw [hs_ad']; exact hlive2) .rax 3 (w >>> 6) (by rw [hs_ad']; simp)
  have hk2 : ((w >>> 6) &&& 63#32).toNat = n2 / 2 ^ 6 % 64 ∧ n2 / 2 ^ 6 % 64 < 64 := by
    have ⟨hd, hl⟩ := sextet2_toNat w
    have hw_toNat : w.toNat = n2 := by
      have h3 := pack24_toNat b0 b1 0#8
      have h0 : (0#8 : BitVec 8).toNat = 0 := rfl
      simpa [h0, w, n2] using h3
    rw [hw_toNat] at hd
    exact ⟨hd, by rw [← hd]; exact hl⟩
  have hrax_b0 : ((w >>> 6) &&& 63#32).setWidth 64 = BitVec.ofNat 64 (n2 / 2 ^ 6 % 64) := by
    rw [toNat_setWidth64_lt64 (by rw [hk2.1]; exact hk2.2), hk2.1]
  have hs_b0' : X86.step ib0 (X86.step iad (X86.step iab s2)) =
      { s2 with
        regs := (s2.regs.set .rax ((w >>> 6).setWidth 64)).set .rax (BitVec.ofNat 64 (n2 / 2 ^ 6 % 64)),
        flags := fl_b0, oracle := orc_b0, rip := e.base + 0xb3#64 } := by
    rw [show ib0 = ⟨.bin .and .d (.reg .rax) (.imm 63), 3⟩ from rfl, hs_b0, hs_ad']; simp [hrax_b0, add_off]
  -- ib3: movzx r8d, [r9 + rax]
  have hs_b3 : X86.step ib3 (X86.step ib0 (X86.step iad (X86.step iab s2))) =
      { s2 with
        regs := ((s2.regs.set .rax ((w >>> 6).setWidth 64)).set .rax (BitVec.ofNat 64 (n2 / 2 ^ 6 % 64))).set .r8 (c2.toBitVec.setWidth 64),
        flags := fl_b0, oracle := orc_b0, rip := e.base + 0xb8#64 } := by
    have h := step_lookup_r8 (X86.step ib0 (X86.step iad (X86.step iab s2)))
      (by rw [hs_b0']; exact hlive2) (by rw [hs_b0']; exact hload2)
      .rax (n2 / 2 ^ 6 % 64) hk2.2 (by rw [hs_b0']; simp; exact hr92) (by rw [hs_b0']; simp)
    rw [show ib3 = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rax, scale := .s1 }), 5⟩ from rfl, h, hs_b0']
    simp [c2, add_off]
  -- ib8: mov [rdx], r8b
  have hs_b8 : X86.step ib8 (X86.step ib3 (X86.step ib0 (X86.step iad (X86.step iab s2)))) =
      { s2 with
        regs := ((s2.regs.set .rax ((w >>> 6).setWidth 64)).set .rax (BitVec.ofNat 64 (n2 / 2 ^ 6 % 64))).set .r8 (c2.toBitVec.setWidth 64),
        mem := s2.mem.write (BitVec.ofNat 64 (dst + 2)) c2.toBitVec,
        flags := fl_b0, oracle := orc_b0, rip := e.base + 0xbb#64 } := by
    have h := step_mov_b_rdx (X86.step ib3 (X86.step ib0 (X86.step iad (X86.step iab s2))))
      (by rw [hs_b3]; exact hlive2) 0 3 c2.toBitVec (by rw [hs_b3]; simp)
    rw [show ib8 = ⟨.mov .b (.mem { base := some .rdx }) (.reg .r8), 3⟩ from rfl, h, hs_b3]
    simp [BitVec.add_assoc]; rw [hrdx2]
  have hload_b8 : loaded e.base (s2.mem.write (BitVec.ofNat 64 (dst + 2)) c2.toBitVec) := by
    rw [← BitVec.ofNat_add] at hd2
    exact loaded_write_ne hload2 _ _ hd2
  -- ibb: inc rdx
  have ⟨fl_bb, hs_bb, hdf_bb⟩ := step_inc_q_rdx (X86.step ib8 (X86.step ib3 (X86.step ib0 (X86.step iad (X86.step iab s2)))))
    (by rw [hs_b8]; exact hlive2) (dst + 2) (by rw [hs_b8]; simp; exact hrdx2)
  have hs_bb' : X86.step ibb (X86.step ib8 (X86.step ib3 (X86.step ib0 (X86.step iad (X86.step iab s2))))) =
      { s2 with
        regs := (((s2.regs.set .rax ((w >>> 6).setWidth 64)).set .rax (BitVec.ofNat 64 (n2 / 2 ^ 6 % 64))).set .r8 (c2.toBitVec.setWidth 64)).set .rdx (BitVec.ofNat 64 (dst + 3)),
        mem := s2.mem.write (BitVec.ofNat 64 (dst + 2)) c2.toBitVec,
        flags := fl_bb, oracle := orc_b0, rip := e.base + 0xbe#64 } := by
    rw [hs_bb, hs_b8]; simp [add_off]
  have hmem_enc : s2.mem.write (BitVec.ofNat 64 (dst + 2)) c2.toBitVec = writeBytes s.mem dst (encodeRange m src 2) := by
    rw [hmem2]; dsimp only [sm]; rw [hs_83', hmem1, encodeRange_two]
    have hwb := writeBytes_append s.mem dst
      [sextetByte ((b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8) / 2 ^ 18),
       sextetByte ((b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8) / 2 ^ 12 % 64)] [c2]
    simp only [List.length_cons, List.length_nil] at hwb
    change writeBytes (writeBytes s.mem dst
      [sextetByte ((b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8) / 2 ^ 18),
       sextetByte ((b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8) / 2 ^ 12 % 64)]) (dst + (0 + 1 + 1)) [c2] = _
    rw [← hwb]
    simp only [c2, n2, b0, b1, UInt8.toNat_toBitVec, List.cons_append, List.nil_append]
  have hret_eq : (s2.mem.write (BitVec.ofNat 64 (dst + 2)) c2.toBitVec).readSize .q (e.cpu.regs.get .rsp) =
      s.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hmem_enc]
    have hlen2 : (encodeRange m src 2).length = 3 := by rw [encodeRange_length]; rfl
    apply readSize_q_writeBytes_eq s.mem dst (encodeRange m src 2)
    · rw [hlen2]; exact hfits_d
    · rw [hlen2]; exact hret_apart
  -- ibe: ret
  let s_bb := X86.step ibb (X86.step ib8 (X86.step ib3 (X86.step ib0 (X86.step iad (X86.step iab s2)))))
  have hs_ret : f =
      { s_bb with
        regs := s_bb.regs.set .rsp (e.cpu.regs.get .rsp + 8),
        rip := s.mem.readSize .q (e.cpu.regs.get .rsp) } := by
    have hf_eq : f = X86.step ibe s_bb := rfl
    have hrsp_bb : s_bb.regs.get .rsp = e.cpu.regs.get .rsp := by
      dsimp only [s_bb]; rw [hs_bb']; simp; rw [hrsp2]; dsimp only [sm]; rw [hs_83']; simp; rw [hrsp1, hrsp]
    have hrc_bb : canonical (s_bb.mem.readSize .q (s_bb.regs.get .rsp)) = true := by
      rw [hrsp_bb]; dsimp only [s_bb]; rw [hs_bb']; exact (hret_eq ▸ hret_canon)
    have h := step_ret (s := s_bb) 1 (by dsimp only [s_bb]; rw [hs_bb']; exact hlive2) hrc_bb
    rw [hf_eq, show ibe = ⟨.ret, 1⟩ from rfl, h, hrsp_bb]
    dsimp only [s_bb]; rw [hs_bb', hret_eq]
  have htr3 : ∃ tr3, Run (fetch e.base) s2 tr3 f ∧ tr3.map Prod.snd = [iab, iad, ib0, ib3, ib8, ibb, ibe] := by
    constructor
    constructor
    · exact run_step_at hlive2 hvalid hload2 hrip2 (by decide) dab (by decide) <|
      run_step_at (by rw [hs_ab]; exact hlive2) hvalid (by rw [hs_ab]; exact hload2) (by rw [hs_ab]) (by decide) dad (by decide) <|
      run_step_at (by rw [hs_ad']; exact hlive2) hvalid (by rw [hs_ad']; exact hload2) (by rw [hs_ad']) (by decide) db0 (by decide) <|
      run_step_at (by rw [hs_b0']; exact hlive2) hvalid (by rw [hs_b0']; exact hload2) (by rw [hs_b0']) (by decide) db3 (by decide) <|
      run_step_at (by rw [hs_b3]; exact hlive2) hvalid (by rw [hs_b3]; exact hload2) (by rw [hs_b3]) (by decide) db8 (by decide) <|
      run_step_at (by rw [hs_b8]; exact hlive2) hvalid (by rw [hs_b8]; exact hload_b8) (by rw [hs_b8]) (by decide) dbb (by decide) <|
      run_step_at (by rw [hs_bb']; exact hlive2) hvalid (by rw [hs_bb']; exact hload_b8) (by rw [hs_bb']) (by decide) dbe (by decide)
        (Run.nil _)
    · rfl
  rcases htr3 with ⟨tr3, hrun3, hm3'⟩
  have hobs_eq : Lantern.Proofs.X86_64.Contract.observe s tail2Instrs =
      Lantern.Proofs.X86_64.Contract.observe s [i07, i0b, i6b, i6e, i70, i73, i76] ++
      (Lantern.Proofs.X86_64.Contract.observe s1 [i7a, i7c, i80, i83] ++
      (Lantern.Proofs.X86_64.Contract.observe sm [i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7] ++
      Lantern.Proofs.X86_64.Contract.observe s2 [iab, iad, ib0, ib3, ib8, ibb, ibe])) := by
    have ht : tail2Instrs = [i07, i0b, i6b, i6e, i70, i73, i76] ++
        ([i7a, i7c, i80, i83] ++ ([i85, i87, i8a, i8f, i92, i94, i97, i9a, i9f, ia3, ia7] ++ [iab, iad, ib0, ib3, ib8, ibb, ibe])) := rfl
    rw [ht, observe_append, observe_append, observe_append]
    rfl
  refine ⟨tr1 ++ trm ++ tr2 ++ tr3, Run.append (Run.append (Run.append hrun1 hrunm) hrun2) hrun3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [List.map_append, hm1', hmm', hm2', hm3', tail2Instrs]
  · rw [hs_ret]; dsimp only [s_bb]; rw [hs_bb', hmem_enc]
  · rw [hs_ret]
  · rw [hs_ret]; simp
  · rw [hs_ret]; dsimp only [s_bb]; rw [hs_bb']; simp [encodedLen]
  · rw [hs_ret]; dsimp only [s_bb]; rw [hs_bb', hdf_bb, hs_b8, hdf_b0, hs_ad', hdf_ad, hs_ab, hdf2, hsm_df]
  · intro g hg
    rw [hs_ret]; simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hg2 : s2.regs.get g = s.regs.get g := by
      have hmem : g ∈ sysvCalleeSaved := by simp [sysvCalleeSaved, hg]
      rw [hcs2 g hmem]; dsimp only [sm]; rw [hs_83']; simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> exact hcs1 _ (by simp [sysvCalleeSaved])
    dsimp only [s_bb]; rw [hs_bb']
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hg2]
  · intro x hx
    rw [hobs_eq, List.mem_append, List.mem_append, List.mem_append] at hx
    rcases hx with h | h | h | h
    · rw [hobs1 x h, hrsp]
    · simp only [Lantern.Proofs.X86_64.Contract.observe, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · rw [hrsp1, hrsp]
      · rw [hs_7a, hrsp1, hrsp]
      · rw [hs_7c]; simp; rw [hrsp1, hrsp]
      · rw [hs_80']; simp; rw [hrsp1, hrsp]
    · rw [hobs2 x h]; dsimp only [sm]; rw [hs_83']; simp; rw [hrsp1, hrsp]
    · simp only [Lantern.Proofs.X86_64.Contract.observe, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hrsp2]; dsimp only [sm]; rw [hs_83']; simp; rw [hrsp1, hrsp]
      · rw [hs_ab, hrsp2]; dsimp only [sm]; rw [hs_83']; simp; rw [hrsp1, hrsp]
      · rw [hs_ad']; simp; rw [hrsp2]; dsimp only [sm]; rw [hs_83']; simp; rw [hrsp1, hrsp]
      · rw [hs_b0']; simp; rw [hrsp2]; dsimp only [sm]; rw [hs_83']; simp; rw [hrsp1, hrsp]
      · rw [hs_b3]; simp; rw [hrsp2]; dsimp only [sm]; rw [hs_83']; simp; rw [hrsp1, hrsp]
      · rw [hs_b8]; simp; rw [hrsp2]; dsimp only [sm]; rw [hs_83']; simp; rw [hrsp1, hrsp]
      · rw [hs_bb']; simp; rw [hrsp2]; dsimp only [sm]; rw [hs_83']; simp; rw [hrsp1, hrsp]
  · have ha_7a : dataAccesses i7a s1 = some [] := rfl
    have ha_7c : dataAccesses i7c (X86.step i7a s1) = some [⟨false, BitVec.ofNat 64 (src + 1), 1⟩] := by
      rw [show i7c = ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 1 }), 4⟩ from rfl,
        dataAccess_movzx_base, hs_7a, hrdi1]
      rw [show BitVec.ofNat 64 src + (1 : Val) = BitVec.ofNat 64 (src + 1) by
        rw [show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]]
    have ha_80 : dataAccesses i80 (X86.step i7c (X86.step i7a s1)) = some [] := rfl
    have ha_83 : dataAccesses i83 (X86.step i80 (X86.step i7c (X86.step i7a s1))) = some [] := rfl
    have ha_ab : dataAccesses iab s2 = some [] := rfl
    have ha_ad : dataAccesses iad (X86.step iab s2) = some [] := rfl
    have ha_b0 : dataAccesses ib0 (X86.step iad (X86.step iab s2)) = some [] := rfl
    have ha_b3 : dataAccesses ib3 (X86.step ib0 (X86.step iad (X86.step iab s2))) =
        some [⟨false, e.base + 192#64 + BitVec.ofNat 64 (n2 / 2 ^ 6 % 64), 1⟩] := by
      rw [show ib3 = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rax, scale := .s1 }), 5⟩ from rfl,
        dataAccess_movzx_sib1, hs_b0']
      simp; rw [hr92]
    have ha_b8 : dataAccesses ib8 (X86.step ib3 (X86.step ib0 (X86.step iad (X86.step iab s2)))) =
        some [⟨true, BitVec.ofNat 64 (dst + 2), 1⟩] := by
      rw [show ib8 = ⟨.mov .b (.mem { base := some .rdx }) (.reg .r8), 3⟩ from rfl,
        dataAccess_mov_b_store, hs_b3]
      simp; rw [hrdx2]
    have ha_bb : dataAccesses ibb (X86.step ib8 (X86.step ib3 (X86.step ib0 (X86.step iad (X86.step iab s2))))) = some [] := rfl
    rw [hobs_eq, dataBytes_append, dataBytes_append, dataBytes_append, hdr1, hdr2]
    simp only [Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha_7a, List.nil_append]
    rw [dataBytes_step, (dataBytes_read1 e _ _ _ ha_7c).1]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha_80, List.nil_append]
    rw [dataBytes_nil_access e false _ _ ha_83, List.append_nil]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha_ab, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha_ad, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha_b0, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ hk2.2 ha_b3).1, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha_b8).1, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e false _ _ ha_bb, List.nil_append]
    rw [dataBytes_ret_eq_nil e false _ hbound (by rw [hs_bb']; simp; rw [hrsp2]; dsimp only [sm]; rw [hs_83']; simp; rw [hrsp1, hrsp])]
    simp [List.range_succ, ← List.filter_append]
  · have ha_7a : dataAccesses i7a s1 = some [] := rfl
    have ha_7c : dataAccesses i7c (X86.step i7a s1) = some [⟨false, BitVec.ofNat 64 (src + 1), 1⟩] := by
      rw [show i7c = ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 1 }), 4⟩ from rfl,
        dataAccess_movzx_base, hs_7a, hrdi1]
      rw [show BitVec.ofNat 64 src + (1 : Val) = BitVec.ofNat 64 (src + 1) by
        rw [show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]]
    have ha_80 : dataAccesses i80 (X86.step i7c (X86.step i7a s1)) = some [] := rfl
    have ha_83 : dataAccesses i83 (X86.step i80 (X86.step i7c (X86.step i7a s1))) = some [] := rfl
    have ha_ab : dataAccesses iab s2 = some [] := rfl
    have ha_ad : dataAccesses iad (X86.step iab s2) = some [] := rfl
    have ha_b0 : dataAccesses ib0 (X86.step iad (X86.step iab s2)) = some [] := rfl
    have ha_b3 : dataAccesses ib3 (X86.step ib0 (X86.step iad (X86.step iab s2))) =
        some [⟨false, e.base + 192#64 + BitVec.ofNat 64 (n2 / 2 ^ 6 % 64), 1⟩] := by
      rw [show ib3 = ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rax, scale := .s1 }), 5⟩ from rfl,
        dataAccess_movzx_sib1, hs_b0']
      simp; rw [hr92]
    have ha_b8 : dataAccesses ib8 (X86.step ib3 (X86.step ib0 (X86.step iad (X86.step iab s2)))) =
        some [⟨true, BitVec.ofNat 64 (dst + 2), 1⟩] := by
      rw [show ib8 = ⟨.mov .b (.mem { base := some .rdx }) (.reg .r8), 3⟩ from rfl,
        dataAccess_mov_b_store, hs_b3]
      simp; rw [hrdx2]
    have ha_bb : dataAccesses ibb (X86.step ib8 (X86.step ib3 (X86.step ib0 (X86.step iad (X86.step iab s2))))) = some [] := rfl
    rw [hobs_eq, dataBytes_append, dataBytes_append, dataBytes_append, hdw1, hdw2]
    simp only [Lantern.Proofs.X86_64.Contract.observe]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha_7a, List.nil_append]
    rw [dataBytes_step, (dataBytes_read1 e _ _ _ ha_7c).2, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha_80, List.nil_append]
    rw [dataBytes_nil_access e true _ _ ha_83, List.append_nil]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha_ab, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha_ad, List.nil_append]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha_b0, List.nil_append]
    rw [dataBytes_step, (dataBytes_rodata_read e htext _ _ _ hk2.2 ha_b3).2, List.nil_append]
    rw [dataBytes_step, (dataBytes_write1 e _ _ _ ha_b8).2]
    rw [dataBytes_step, dataBytes_nil_access e true _ _ ha_bb, List.nil_append]
    rw [dataBytes_ret_eq_nil e true _ hbound (by rw [hs_bb']; simp; rw [hrsp2]; dsimp only [sm]; rw [hs_83']; simp; rw [hrsp1, hrsp])]
    simp [encodedLen, List.range_succ, ← List.filter_append]

private def tailInstrs (r : Nat) : List Instr :=
  if r = 0 then tail0Instrs else if r = 1 then tail1Instrs else tail2Instrs

private theorem exec_from_header (e : Lantern.Proofs.X86_64.Contract.Env) (m : Memory)
    (htext : e.textSize = textSize) (hbound : e.bound = 8) (hvalid : validBase e.base) :
    ∀ k r s src dst, r < 3 → 3 * k + r < 2 ^ 64 →
      Fits src (3 * k + r) → Fits dst (encodedLen (3 * k + r)) →
      (∀ p, Within dst (encodedLen (3 * k + r)) p → ∀ off < textSize, p ≠ e.base + BitVec.ofNat 64 off) →
      Apart src (3 * k + r) dst (encodedLen (3 * k + r)) →
      (∀ j < 3 * k + r, s.mem.read (BitVec.ofNat 64 (src + j)) = (byteAt m (src + j)).toBitVec) →
      (∀ j < 8, ¬Within dst (encodedLen (3 * k + r)) (e.cpu.regs.get .rsp + BitVec.ofNat 64 j)) →
      s.ms = none → loaded e.base s.mem → s.rip = e.base + 7#64 →
      s.regs.get .rdi = BitVec.ofNat 64 src →
      s.regs.get .rsi = BitVec.ofNat 64 (3 * k + r) →
      s.regs.get .rdx = BitVec.ofNat 64 dst →
      s.regs.get .r9 = e.base + 192#64 →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      canonical (s.mem.readSize .q (e.cpu.regs.get .rsp)) = true →
      let ins := loopInstrs k ++ tailInstrs r
      let f := ins.foldl (fun st i => X86.step i st) s
      ∃ tr, Run (fetch e.base) s tr f ∧
        tr.map Prod.snd = ins ∧
        f.mem = writeBytes s.mem dst (encodeRange m src (3 * k + r)) ∧
        f.rip = s.mem.readSize .q (e.cpu.regs.get .rsp) ∧
        f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
        f.regs.get .rdx = BitVec.ofNat 64 (dst + encodedLen (3 * k + r)) ∧
        f.flags.df = s.flags.df ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = s.regs.get g) ∧
        (∀ x ∈ Lantern.Proofs.X86_64.Contract.observe s ins, x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        Lantern.Proofs.X86_64.Contract.dataBytes e false (Lantern.Proofs.X86_64.Contract.observe s ins) =
          (((List.range (3 * k + r)).map fun j => BitVec.ofNat 64 (src + j)).filter fun q =>
            !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) ∧
        Lantern.Proofs.X86_64.Contract.dataBytes e true (Lantern.Proofs.X86_64.Contract.observe s ins) =
          (((List.range (encodedLen (3 * k + r))).map fun j => BitVec.ofNat 64 (dst + j)).filter fun q =>
            !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q))
  | 0, r, s, src, dst, hr, _, _, hfits_d, hcode, _, hm, hret_apart, live, hload, hrip, hrdi, hrsi, hrdx, hr9, hrsp, hrc => by
    simp only [Nat.mul_zero, Nat.zero_add] at hrsi hfits_d hcode hm hret_apart ⊢
    by_cases h0 : r = 0
    · subst h0
      simp only [loopInstrs, tailInstrs, ↓reduceIte, List.nil_append, encodeRange_zero, writeBytes, encodedLen, Nat.mul_zero]
      have ⟨tr, hrun, hmap, hmem, hrip', hrsp', hrdx', hdf', hcs', hobs', hdr', hdw'⟩ :=
        exec_tail0 e s dst hbound live hvalid hload hrip hrsi hrdx hrsp hrc
      exact ⟨tr, hrun, hmap, hmem, hrip', hrsp', by simpa using hrdx', hdf', hcs', hobs', hdr', hdw'⟩
    · by_cases h1 : r = 1
      · subst h1
        simp only [loopInstrs, tailInstrs, h0, ↓reduceIte, List.nil_append]
        exact exec_tail1 e m s src dst htext hbound hcode live hvalid hload hrip hrdi hrsi hrdx hr9 hrsp
          (hm 0 (by omega)) hfits_d hrc hret_apart
      · have h2 : r = 2 := by omega
        subst h2
        simp only [loopInstrs, tailInstrs, h0, h1, ↓reduceIte, List.nil_append]
        exact exec_tail2 e m s src dst htext hbound hcode live hvalid hload hrip hrdi hrsi hrdx hr9 hrsp
          (hm 0 (by omega)) (hm 1 (by omega)) hfits_d hrc hret_apart
  | k + 1, r, s, src, dst, hr, hrem64, hfits_s, hfits_d, hcode, hapart, hm, hret_apart, live, hload, hrip, hrdi, hrsi, hrdx, hr9, hrsp, hrc => by
    have hrem3 : 3 ≤ 3 * (k + 1) + r := by omega
    have hfits_d4 : Fits dst 4 := by unfold Fits at hfits_d ⊢; simp only [encodedLen] at hfits_d; omega
    have hcode4 : ∀ p, Within dst 4 p → ∀ off < textSize, p ≠ e.base + BitVec.ofNat 64 off := by
      intro p hp; apply hcode p
      unfold Within at hp ⊢; simp only [encodedLen] at *; omega
    have ⟨tr1, hrun1, hm1', hlive1, hmem1, hload1, hrip1, hdf1, hrdi1, hrsi1, hrdx1, hr91, hrsp1, hcs1, hobs1, hdr1, hdw1⟩ :=
      exec_body3 e m s src (3 * (k + 1) + r) dst htext hrem3 hrem64 live hvalid hload hrip hrdi hrsi hrdx hr9
        hfits_d4 hcode4 (hm 0 (by omega)) (hm 1 (by omega)) (hm 2 (by omega))
    let s1 := body3Instrs.foldl (fun st i => X86.step i st) s
    have hrem_next : 3 * (k + 1) + r - 3 = 3 * k + r := by omega
    rw [hrem_next] at hrsi1
    have hlen_rec : encodedLen (3 * (k + 1) + r) = 4 + encodedLen (3 * k + r) := by
      simp only [encodedLen]; omega
    have hfits_s' : Fits (src + 3) (3 * k + r) := by unfold Fits at hfits_s ⊢; omega
    have hfits_d' : Fits (dst + 4) (encodedLen (3 * k + r)) := by
      unfold Fits at hfits_d ⊢; rw [hlen_rec] at hfits_d; omega
    have hcode' : ∀ p, Within (dst + 4) (encodedLen (3 * k + r)) p → ∀ off < textSize, p ≠ e.base + BitVec.ofNat 64 off := by
      intro p hp; apply hcode p
      unfold Within at hp ⊢; rw [hlen_rec]; omega
    have hapart' : Apart (src + 3) (3 * k + r) (dst + 4) (encodedLen (3 * k + r)) := by
      unfold Apart at hapart ⊢; rw [hlen_rec] at hapart; omega
    have hm' : ∀ j < 3 * k + r, s1.mem.read (BitVec.ofNat 64 ((src + 3) + j)) = (byteAt m ((src + 3) + j)).toBitVec := by
      intro j hj
      rw [hmem1, writeBytes_read_outside _ _ _ (by simpa using hfits_d4)]
      · simpa [Nat.add_assoc] using hm (3 + j) (by omega)
      · intro hw
        unfold Apart at hapart
        unfold Within at hw
        simp only [List.length_cons, List.length_nil] at hw
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits_s'; omega)] at hw
        rw [hlen_rec] at hapart
        omega
    have hret_apart' : ∀ j < 8, ¬Within (dst + 4) (encodedLen (3 * k + r)) (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj hw; apply hret_apart j hj
      unfold Within at hw ⊢; rw [hlen_rec]; omega
    have hret_s1 : s1.mem.readSize .q (e.cpu.regs.get .rsp) = s.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hmem1]
      apply readSize_q_writeBytes_eq s.mem dst _ (by simpa using hfits_d4)
      intro j hj hw; apply hret_apart j hj
      unfold Within at hw ⊢; simp only [List.length_cons, List.length_nil] at hw; rw [hlen_rec]; omega
    have ⟨tr2, hrun2, hm2', hmem2, hrip2, hrsp2, hrdx2, hdf2, hcs2, hobs2, hdr2, hdw2⟩ :=
      exec_from_header e m htext hbound hvalid k r s1 (src + 3) (dst + 4) hr (by omega) hfits_s' hfits_d'
        hcode' hapart' hm' hret_apart' hlive1 hload1 hrip1 hrdi1 hrsi1 hrdx1 hr91 (by rw [hrsp1, hrsp]) (by rw [hret_s1]; exact hrc)
    let ins_rec := loopInstrs k ++ tailInstrs r
    have hins_eq : loopInstrs (k + 1) ++ tailInstrs r = body3Instrs ++ ins_rec := by
      simp [loopInstrs, ins_rec, List.append_assoc]
    have hobs_eq : Lantern.Proofs.X86_64.Contract.observe s (loopInstrs (k + 1) ++ tailInstrs r) =
        Lantern.Proofs.X86_64.Contract.observe s body3Instrs ++ Lantern.Proofs.X86_64.Contract.observe s1 ins_rec := by
      rw [hins_eq, observe_append]
    have hfold_eq : (loopInstrs (k + 1) ++ tailInstrs r).foldl (fun st i => X86.step i st) s =
        ins_rec.foldl (fun st i => X86.step i st) s1 := by
      rw [hins_eq, List.foldl_append]
    refine ⟨tr1 ++ tr2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfold_eq]; exact Run.append hrun1 hrun2
    · rw [hins_eq, List.map_append, hm1', hm2']
    · rw [hfold_eq, hmem2, hmem1]
      have hwb := writeBytes_append s.mem dst
        [sextetByte (((byteAt m src).toNat * 2 ^ 16 + (byteAt m (src + 1)).toNat * 2 ^ 8 + (byteAt m (src + 2)).toNat) / 2 ^ 18),
         sextetByte (((byteAt m src).toNat * 2 ^ 16 + (byteAt m (src + 1)).toNat * 2 ^ 8 + (byteAt m (src + 2)).toNat) / 2 ^ 12 % 64),
         sextetByte (((byteAt m src).toNat * 2 ^ 16 + (byteAt m (src + 1)).toNat * 2 ^ 8 + (byteAt m (src + 2)).toNat) / 2 ^ 6 % 64),
         sextetByte (((byteAt m src).toNat * 2 ^ 16 + (byteAt m (src + 1)).toNat * 2 ^ 8 + (byteAt m (src + 2)).toNat) % 64)]
        (encodeRange m (src + 3) (3 * k + r))
      simp only [List.length_cons, List.length_nil] at hwb
      rw [← hwb, show 3 * (k + 1) + r = (3 * k + r) + 3 by omega, encodeRange_add3]
    · rw [hfold_eq, hrip2, hret_s1]
    · rw [hfold_eq, hrsp2]
    · rw [hfold_eq, hrdx2, hlen_rec, Nat.add_assoc]
    · rw [hfold_eq, hdf2, hdf1]
    · intro g hg; rw [hfold_eq, hcs2 g hg, hcs1 g hg]
    · intro x hx
      rw [hobs_eq, List.mem_append] at hx
      rcases hx with h | h
      · rw [hobs1 x h, hrsp]
      · exact hobs2 x h
    · rw [hobs_eq, dataBytes_append, hdr1, hdr2, ← List.filter_append]
      congr 1
      conv => rhs; rw [show 3 * (k + 1) + r = 3 + (3 * k + r) by omega, List.range_add, List.map_append, List.map_map]
      simp only [List.range_succ, List.range_zero, Function.comp_def, List.nil_append, List.map_cons, List.map_nil, Nat.add_zero, List.cons_append]
      congr 3; apply List.map_congr_left
      intro j _; rw [Nat.add_assoc, Nat.add_comm 3 j]
    · rw [hobs_eq, dataBytes_append, hdw1, hdw2, ← List.filter_append]
      congr 1
      conv => rhs; rw [hlen_rec, List.range_add, List.map_append, List.map_map]
      simp only [List.range_succ, List.range_zero, Function.comp_def, List.nil_append, List.map_cons, List.map_nil, Nat.add_zero, List.cons_append]
      congr 4; apply List.map_congr_left
      intro j _; rw [Nat.add_assoc, Nat.add_comm 4 j]

theorem exec_full (e : Lantern.Proofs.X86_64.Contract.Env) (m : Memory) (a : Args)
    (hfix : fixEnv e)
    (hadm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 8)
    (hentry : spec.entry m a) :
    let f := (fullInstrs a.n).foldl (fun st i => X86.step i st) e.cpu
    ∃ tr, Run (fetch e.base) e.cpu tr f ∧
      tr.map Prod.snd = fullInstrs a.n ∧
      f.mem = writeBytes e.cpu.mem a.out (encodeRange m a.bytes a.n) ∧
      f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
      f.regs.get .rdx = BitVec.ofNat 64 (a.out + encodedLen a.n) ∧
      f.flags.df = false ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
      (∀ x ∈ Lantern.Proofs.X86_64.Contract.observe e.cpu (fullInstrs a.n),
        x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e false
        (Lantern.Proofs.X86_64.Contract.observe e.cpu (fullInstrs a.n)) =
          (((List.range a.n).map fun j => BitVec.ofNat 64 (a.bytes + j)).filter fun q =>
            !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) ∧
      Lantern.Proofs.X86_64.Contract.dataBytes e true
        (Lantern.Proofs.X86_64.Contract.observe e.cpu (fullInstrs a.n)) =
          (((List.range (encodedLen a.n)).map fun j => BitVec.ofNat 64 (a.out + j)).filter fun q =>
            !decide (Lantern.Proofs.X86_64.Contract.stack e q) && !decide (Lantern.Proofs.X86_64.Contract.code e q)) := by
  intro f
  rcases hfix with ⟨heo, htext, _, hload_fn, hvalid_fn⟩
  have hvalid : validBase e.base := by rw [← hvalid_fn]; exact hadm.valid
  have hload : loaded e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  have hrip : e.cpu.rip = e.base := by simpa [heo] using hadm.pc
  have hrip0 : e.cpu.rip = e.base + 0#64 := by simpa [BitVec.add_zero] using hrip
  have hrdi : e.cpu.regs.get .rdi = BitVec.ofNat 64 a.bytes := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = BitVec.ofNat 64 a.n := hadm.argValues 1 (by simp [argsList])
  have hrdx : e.cpu.regs.get .rdx = BitVec.ofNat 64 a.out := hadm.argValues 2 (by simp [argsList])
  -- Step 1: i00: lea r9, [rip + 185]
  have hs0 : X86.step i00 e.cpu =
      { e.cpu with regs := e.cpu.regs.set .r9 (e.base + 192#64), rip := e.base + 7#64 } :=
    step_lea_r9 e e.cpu hadm.live hrip
  have hcode : ∀ p, Within a.out (encodedLen a.n) p → ∀ off < textSize, p ≠ e.base + BitVec.ofNat 64 off := by
    intro p hp off hoff he
    have hda := hadm.dataApart p hp
    apply hda
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [he, BitVec.add_comm e.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hvalid.1; omega), htext]
    exact hoff
  have hm : ∀ j < a.n, (X86.step i00 e.cpu).mem.read (BitVec.ofNat 64 (a.bytes + j)) = (byteAt m (a.bytes + j)).toBitVec := by
    intro j _
    rw [hs0, hadm.memory]
    rfl
  have hret_apart : ∀ j < 8, ¬Within a.out (encodedLen a.n) (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hstack : Lantern.Proofs.X86_64.Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Lantern.Proofs.X86_64.Contract.stack Lantern.Proofs.X86_64.Contract.stackLow
      rw [hbound]
      have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
        rw [show (8 : Val) = 8#64 from rfl, BitVec.add_sub_cancel]
      rw [hlow, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    have hnw := (hadm.stackApart _ hstack).2.2
    simpa [Lantern.Reference.Base64Url.spec] using hnw hw
  have hdiv : 3 * (a.n / 3) + a.n % 3 = a.n := by omega
  have hrec := exec_from_header e m htext hbound hvalid (a.n / 3) (a.n % 3) (X86.step i00 e.cpu) a.bytes a.out
    (Nat.mod_lt _ (by decide)) (by rw [hdiv]; exact hentry.2.1) (by rw [hdiv]; exact hentry.2.2.2.1)
    (by rw [hdiv]; exact hentry.2.2.2.2.1) (by rw [hdiv]; exact hcode) (by rw [hdiv]; exact hentry.2.2.2.2.2)
    (by rw [hdiv]; exact hm) (by rw [hdiv]; exact hret_apart) (by rw [hs0]; exact hadm.live)
    (by rw [hs0]; exact hload) (by rw [hs0]) (by rw [hs0]; simp [hrdi])
    (by rw [hs0]; simp [hrsi, hdiv]) (by rw [hs0]; simp [hrdx]) (by rw [hs0]; simp) (by rw [hs0]; simp)
    (by rw [hs0]; exact hadm.returnCanonical)
  rcases hrec with ⟨tr2, hrun2, hm2', hmem2, hrip2, hrsp2, hrdx2, hdf2, hcs2, hobs2, hdr2, hdw2⟩
  have hfull_eq : fullInstrs a.n = i00 :: (loopInstrs (a.n / 3) ++ tailInstrs (a.n % 3)) := by
    simp [fullInstrs, tailInstrs]
  have hf_eq : f = (loopInstrs (a.n / 3) ++ tailInstrs (a.n % 3)).foldl (fun st i => X86.step i st) (X86.step i00 e.cpu) := by
    simp [f, hfull_eq, List.foldl_cons]
  have htr1 : Run (fetch e.base) e.cpu ((e.cpu.rip, i00) :: tr2) f :=
    run_step_at hadm.live hvalid hload hrip0 (by decide) d00 (by decide) (by rw [hf_eq]; exact hrun2)
  have hobs_eq : Lantern.Proofs.X86_64.Contract.observe e.cpu (fullInstrs a.n) =
      (e.cpu, i00) :: Lantern.Proofs.X86_64.Contract.observe (X86.step i00 e.cpu) (loopInstrs (a.n / 3) ++ tailInstrs (a.n % 3)) := by
    rw [hfull_eq]; rfl
  have ha0 : dataAccesses i00 e.cpu = some [] := rfl
  refine ⟨(e.cpu.rip, i00) :: tr2, htr1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hm2', hfull_eq]
  · rw [hf_eq, hmem2, hs0, hdiv]
  · rw [hf_eq, hrip2, hs0]
  · rw [hf_eq, hrsp2]
  · rw [hf_eq, hrdx2, hdiv]
  · rw [hf_eq, hdf2, hs0, hadm.direction]
  · intro g hg; rw [hf_eq, hcs2 g hg, hs0]; simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x hx
    rw [hobs_eq, List.mem_cons] at hx
    rcases hx with rfl | h
    · rfl
    · exact hobs2 x h
  · rw [hobs_eq, dataBytes_step, dataBytes_nil_access e false _ _ ha0, List.nil_append, hdr2, hdiv]
  · rw [hobs_eq, dataBytes_step, dataBytes_nil_access e true _ _ ha0, List.nil_append, hdw2, hdiv]

end Lantern.Proofs.X86_64.lantern_base64url
