import LanternProofs.ARM64.lantern_base64url.Decode
import LanternProofs.ARM64.Contract
import LanternReference.Base64Url

/-!
Decoded instruction fetch lemmas, `evalInst` semantic step lemmas, and
memory-preservation helpers for `lantern_base64url` on ARM64 (`AArch64`).
-/
namespace Lantern.Proofs.ARM64.lantern_base64url

open Arm64
open Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract
open Lantern.Reference

def mkEvent (i : Arm64.Instr) (s : Arm64.State) : Contract.Event :=
  ⟨s.pc, s.sp, dataAccesses i s, none⟩

def fixEnv (e : Contract.Env) : Prop :=
  e.entryOffset = 0 ∧
  e.textBytes = textSize ∧
  e.base.toNat % 4096 = 0 ∧
  e.prog.base = e.base ∧
  e.prog.code = imageCodeBytes ∧
  e.prog.externs = (fun _ => none) ∧
  e.prog.overrides = (fun _ => none) ∧
  e.mkEvent = mkEvent

private theorem list_getElem!_eq {α : Type} [Inhabited α] :
    ∀ (l : List α) (i : Nat) (h : i < l.length), l[i]! = l[i]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: tl, i + 1, h => by
    simpa using list_getElem!_eq tl i (Nat.lt_of_succ_lt_succ h)

/-! ## Program & Memory CodeLoaded helpers -/

theorem codeLoaded_elim {prog : Arm64.Program} {m : Arm64.Memory}
    (h : prog.CodeLoaded m) :
    prog.base.toNat % 4 = 0 ∧ prog.base.toNat + prog.code.length ≤ 2 ^ 64 ∧
    ∀ (i : Nat) (hi : i < prog.code.length),
      m.read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
      m.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (prog.base + BitVec.ofNat 64 i) = false := by
  unfold Arm64.Program.CodeLoaded at h
  exact h

theorem codeLoaded_intro {prog : Arm64.Program} {m : Arm64.Memory}
    (ha : prog.base.toNat % 4 = 0)
    (hb : prog.base.toNat + prog.code.length ≤ 2 ^ 64)
    (hc : ∀ (i : Nat) (hi : i < prog.code.length),
      m.read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
      m.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (prog.base + BitVec.ofNat 64 i) = false) :
    prog.CodeLoaded m := by
  unfold Arm64.Program.CodeLoaded
  exact ⟨ha, hb, hc⟩

theorem write8_perm (m : Arm64.Memory) (addr a : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).perm a = m.perm a := by
  unfold Arm64.Memory.perm Arm64.Memory.write8
  dsimp only
  by_cases h : a = addr
  · subst h
    simp only [↓reduceIte]
    unfold Arm64.Memory.rawPerm
    cases hcell : m.cells a with
    | none => simp
    | some cell =>
      rcases cell with ⟨p, b⟩
      cases p with
      | none => simp
      | some perm => simp [Arm64.Perm.rwx]
  · simp [h]

theorem write8_isLazyFree (m : Arm64.Memory) (addr a : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).isLazyFree a = if a = addr then false else m.isLazyFree a := by
  unfold Arm64.Memory.isLazyFree Arm64.Memory.write8
  dsimp only
  by_cases h : a = addr
  · subst h
    simp only [↓reduceIte]
    unfold Arm64.Memory.rawPerm
    cases hcell : m.cells a with
    | none => simp
    | some cell =>
      rcases cell with ⟨p, b⟩
      cases p with
      | none => simp
      | some perm => simp
  · simp [h]

theorem write8_read8 (m : Arm64.Memory) (addr a : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).read8 a = if a = addr then val else m.read8 a := by
  unfold Arm64.Memory.read8 Arm64.Memory.write8
  dsimp only
  by_cases h : a = addr
  · subst h; simp
  · simp [h]

theorem write8_allPerm (m : Arm64.Memory) (addr a : BitVec 64) (val : BitVec 8)
    (p : Option Perm → Bool) (n : Nat) :
    (m.write8 addr val).allPerm p a n = m.allPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.allPerm, write8_perm, ih]

theorem write8_allNoLazyFree (m : Arm64.Memory) (addr a : BitVec 64) (val : BitVec 8) (n : Nat)
    (h : m.allNoLazyFree a n = true) :
    (m.write8 addr val).allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih (a + 1#64) h.2⟩
    rw [write8_isLazyFree]
    split
    · rfl
    · exact h.1

theorem write8_canRead (m : Arm64.Memory) (addr a : BitVec 64) (val : BitVec 8) (n : Nat)
    (h : m.canRead a n = true) :
    (m.write8 addr val).canRead a n = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨by rw [write8_allPerm]; exact h.1, write8_allNoLazyFree m addr a val n h.2⟩

theorem write8_canWrite (m : Arm64.Memory) (addr a : BitVec 64) (val : BitVec 8) (n : Nat) :
    (m.write8 addr val).canWrite a n = m.canWrite a n := by
  simp only [Arm64.Memory.canWrite, write8_allPerm]

theorem codeLoaded_write8_outside {prog : Arm64.Program} {m : Arm64.Memory}
    {addr : BitVec 64} {val : BitVec 8}
    (hload : prog.CodeLoaded m)
    (hout : ∀ i < prog.code.length, prog.base + BitVec.ofNat 64 i ≠ addr) :
    prog.CodeLoaded (m.write8 addr val) := by
  obtain ⟨ha, hb, hc⟩ := codeLoaded_elim hload
  refine codeLoaded_intro ha hb fun i hi => ?_
  have ⟨hr, hp, hl⟩ := hc i hi
  have hne : prog.base + BitVec.ofNat 64 i ≠ addr := hout i hi
  refine ⟨?_, ?_, ?_⟩
  · rw [write8_read8, ite_eq_right (fun heq => absurd heq hne)]; exact hr
  · rw [write8_perm]; exact hp
  · rw [write8_isLazyFree, ite_eq_right (fun heq => absurd heq hne)]; exact hl

theorem externAt_eq_none (prog : Arm64.Program)
    (hext : prog.externs = fun _ => none)
    (hov : prog.overrides = fun _ => none)
    (pc : BitVec 64) :
    prog.externAt? pc = none := by
  have hfn : ∀ (off : Nat),
      (fun p : String × Nat => if p.2 == off then (none : Option (Arm64.State → Arm64.State)) else none) =
      fun _ => none := by
    intro off; funext p; split <;> rfl
  have hfind : ∀ (l : List (String × Nat)),
      l.findSome? (fun _ => (none : Option (Arm64.State → Arm64.State))) = none := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.findSome?]; exact ih
  unfold Arm64.Program.externAt? Arm64.Program.hookAtOff?
  rw [hext, hov, hfn, hfind, hfind]
  rfl

theorem fetchMem_at {prog : Arm64.Program} {m : Arm64.Memory}
    (hload : prog.CodeLoaded m)
    (hcode : prog.code = imageCodeBytes)
    (hext : prog.externs = fun _ => none)
    (hov : prog.overrides = fun _ => none)
    {idx : Nat} (hidx : idx < 43) :
    prog.fetchMem m (prog.base + BitVec.ofNat 64 (4 * idx)) =
      some (instrTable[idx]'(by rw [show instrTable.length = 43 by decide]; exact hidx)) := by
  obtain ⟨halign, hbound, hbytes⟩ := codeLoaded_elim hload
  have htext : textSize = 236 := rfl
  have hlen : prog.code.length = 236 := by rw [hcode, imageCodeBytes_length, htext]
  have h4bound : 4 * idx + 4 ≤ 236 := by omega
  have hext_pc : prog.externAt? (prog.base + BitVec.ofNat 64 (4 * idx)) = none :=
    externAt_eq_none prog hext hov _
  have hpc_nat : (prog.base + BitVec.ofNat 64 (4 * idx)).toNat = prog.base.toNat + 4 * idx := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hpc_align : (prog.base + BitVec.ofNat 64 (4 * idx)).toNat % 4 = 0 := by
    rw [hpc_nat]; omega
  have hcell : ∀ k (hk : k < 4),
      m.read8 (prog.base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k) =
        imageCodeBytes[4 * idx + k]'(by rw [imageCodeBytes_length, htext]; omega) ∧
      m.perm (prog.base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k) = some Perm.rx := by
    intro k hk
    have hadd : prog.base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k =
        prog.base + BitVec.ofNat 64 (4 * idx + k) := by bv_omega
    rw [hadd]
    have hi : 4 * idx + k < prog.code.length := by omega
    have ⟨hr, hp, _⟩ := hbytes (4 * idx + k) hi
    refine ⟨?_, hp⟩
    rw [hr]
    simp [hcode]
  have h0 := hcell 0 (by omega)
  have h1 := hcell 1 (by omega)
  have h2 := hcell 2 (by omega)
  have h3 := hcell 3 (by omega)
  have h0perm : m.perm (prog.base + BitVec.ofNat 64 (4 * idx)) = some Perm.rx := by
    have := h0.2
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have h1perm : m.perm (prog.base + BitVec.ofNat 64 (4 * idx) + 1#64) = some Perm.rx := h1.2
  have h2perm : m.perm (prog.base + BitVec.ofNat 64 (4 * idx) + 1#64 + 1#64) = some Perm.rx := by
    rw [show prog.base + BitVec.ofNat 64 (4 * idx) + 1#64 + 1#64 =
      prog.base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 2 by bv_omega]
    exact h2.2
  have h3perm : m.perm (prog.base + BitVec.ofNat 64 (4 * idx) + 1#64 + 1#64 + 1#64) = some Perm.rx := by
    rw [show prog.base + BitVec.ofNat 64 (4 * idx) + 1#64 + 1#64 + 1#64 =
      prog.base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 3 by bv_omega]
    exact h3.2
  have hexec : m.canExec (prog.base + BitVec.ofNat 64 (4 * idx)) 4 = true := by
    simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm, h0perm, h1perm, h2perm, h3perm]
    decide
  have hread32 : m.read32 (prog.base + BitVec.ofNat 64 (4 * idx)) =
      relocWords[idx]'(by rw [relocWords_length]; exact hidx) := by
    unfold Arm64.Memory.read32
    dsimp only
    rw [h0.1, h1.1, h2.1, h3.1]
    simp only [Nat.add_zero]
    exact word_bytes_le_eq ⟨idx, hidx⟩
  unfold Arm64.Program.fetchMem
  rw [hext_pc]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hpc_align, ne_eq,
    not_true_eq_false, hexec, Bool.not_true, hread32]
  exact decode_at_idx idx hidx

theorem read_alpha_at {prog : Arm64.Program} {m : Arm64.Memory}
    (hload : prog.CodeLoaded m)
    (hcode : prog.code = imageCodeBytes)
    {k : Nat} (hk : k < 64) :
    m.read8 (prog.base + BitVec.ofNat 64 (172 + k)) =
      (Lantern.Reference.Base64Url.alphabet[k]'(by
        rw [Lantern.Reference.Base64Url.alphabet_size]; exact hk)).toBitVec ∧
    m.canRead (prog.base + BitVec.ofNat 64 (172 + k)) 1 = true := by
  obtain ⟨_, _, hbytes⟩ := codeLoaded_elim hload
  have htext : textSize = 236 := rfl
  have hlen : prog.code.length = 236 := by rw [hcode, imageCodeBytes_length, htext]
  have hi : 172 + k < prog.code.length := by omega
  have ⟨hr, hp, hl⟩ := hbytes (172 + k) hi
  refine ⟨?_, ?_⟩
  · rw [hr]
    have h1 : prog.code[172 + k] = imageCodeBytes[172 + k]'(by rw [imageCodeBytes_length, htext]; omega) := by
      simp [hcode]
    rw [h1]
    exact alpha_byte_at k hk
  · simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      hp, hl, Bool.not_false, Bool.and_true, Arm64.Perm.rx]

/-! ## `Arm64.Memory.writeBytes` helpers -/

theorem mem_writeBytes_append (m : Arm64.Memory) (dst : BitVec 64) (xs ys : List (BitVec 8)) :
    m.writeBytes dst (xs ++ ys) =
      (m.writeBytes dst xs).writeBytes (dst + BitVec.ofNat 64 xs.length) ys := by
  induction xs generalizing m dst with
  | nil => simp [Arm64.Memory.writeBytes]
  | cons x rest ih =>
    simp only [List.cons_append, Arm64.Memory.writeBytes, List.length_cons]
    rw [ih]
    congr 1
    bv_omega

theorem mem_writeBytes_read8_eq (m : Arm64.Memory) (dst : BitVec 64) (bs : List (BitVec 8))
    (hfit : dst.toNat + bs.length ≤ 2 ^ 64) :
    ∀ j (hj : j < bs.length), (m.writeBytes dst bs).read8 (dst + BitVec.ofNat 64 j) = bs[j] := by
  induction bs generalizing m dst with
  | nil => intro j hj; simp only [List.length_nil] at hj; omega
  | cons b rest ih =>
    intro j hj
    simp only [List.length_cons] at hfit hj
    cases j with
    | zero =>
      simp only [Arm64.Memory.writeBytes, List.getElem_cons_zero]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      have hne : ∀ k < rest.length, (dst + 1#64 + BitVec.ofNat 64 k) ≠ dst := by
        intro k hk heq
        have h1 := congrArg BitVec.toNat heq
        have haddr : (dst + 1#64 + BitVec.ofNat 64 k) = dst + BitVec.ofNat 64 (1 + k) := by bv_omega
        rw [haddr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        omega
      clear ih
      suffices ∀ (m' : Arm64.Memory) (d' : BitVec 64) (rs : List (BitVec 8)),
          (∀ k < rs.length, d' + BitVec.ofNat 64 k ≠ dst) →
          (m'.writeBytes d' rs).read8 dst = m'.read8 dst by
        rw [this (m.write8 dst b) (dst + 1#64) rest hne, write8_read8]
        simp
      intro m' d' rs hrs
      induction rs generalizing m' d' with
      | nil => rfl
      | cons r' rs' ih2 =>
        simp only [Arm64.Memory.writeBytes]
        rw [ih2 (m'.write8 d' r') (d' + 1#64) fun k hk => by
          have := hrs (k + 1) (by simp only [List.length_cons]; omega)
          rwa [show d' + 1#64 + BitVec.ofNat 64 k = d' + BitVec.ofNat 64 (k + 1) by bv_omega]]
        rw [write8_read8, ite_eq_right]
        intro h
        exact absurd h.symm (by have := hrs 0 (by simp); simpa using this)
    | succ j' =>
      simp only [Arm64.Memory.writeBytes, List.getElem_cons_succ]
      have hfit' : (dst + 1#64).toNat + rest.length ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have haddr : dst + BitVec.ofNat 64 (j' + 1) = (dst + 1#64) + BitVec.ofNat 64 j' := by bv_omega
      rw [haddr]
      exact ih (m.write8 dst b) (dst + 1#64) hfit' j' (by omega)

theorem mem_writeBytes_read8_ne (m : Arm64.Memory) (dst : BitVec 64) (bs : List (BitVec 8))
    (p : BitVec 64)
    (hout : ∀ j < bs.length, dst + BitVec.ofNat 64 j ≠ p) :
    (m.writeBytes dst bs).read8 p = m.read8 p := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b rest ih =>
    simp only [Arm64.Memory.writeBytes]
    have hrest : ∀ j < rest.length, (dst + 1#64) + BitVec.ofNat 64 j ≠ p := by
      intro j hj
      have := hout (j + 1) (by simp only [List.length_cons]; omega)
      rwa [show (dst + 1#64) + BitVec.ofNat 64 j = dst + BitVec.ofNat 64 (j + 1) by bv_omega]
    rw [ih (m.write8 dst b) (dst + 1#64) hrest, write8_read8, ite_eq_right]
    intro h
    have h0 : dst ≠ p := by
      have := hout 0 (by simp); simpa using this
    exact absurd h.symm h0

/-! ## Arithmetic & BitVec helpers -/

private theorem bv_setWidth_32_64_truncate (x : BitVec 32) :
    ((x.setWidth 64).setWidth 32).setWidth 64 = x.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 32 := x.isLt
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv_setWidth_8_64_truncate (x : BitVec 8) :
    ((x.setWidth 64).setWidth 32).setWidth 64 = x.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 8 := x.isLt
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (x.toNat ≥ y.toNat) := by
  unfold AddWithCarry64
  simp only [ite_true]
  have h1 : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat =
      2 ^ 64 - y.toNat + x.toNat := by
    have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
      rw [BitVec.toNat_not]
    have hx : x.toNat < 2 ^ 64 := x.isLt
    have hy : y.toNat < 2 ^ 64 := y.isLt
    have hsx : (x.setWidth 65).toNat = x.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hsy : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
      rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, BitVec.toNat_add, hsx, hsy,
      show (1#65).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_toNat, h1]
  cases h : decide (x.toNat ≥ y.toNat) with
  | true =>
    have hge : x.toNat ≥ y.toNat := of_decide_eq_true h
    simp only [decide_eq_true_eq]
    have hy : y.toNat < 2 ^ 64 := y.isLt
    omega
  | false =>
    have hlt : x.toNat < y.toNat := by
      have := of_decide_eq_false h; omega
    simp only [decide_eq_false_iff_not]
    omega

theorem addWithCarry64_add_val (x y : BitVec 64) :
    (AddWithCarry64 x y false).1 = x + y := by
  unfold AddWithCarry64
  simp only [Bool.false_eq_true, ite_false]
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hsx : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsy : (y.setWidth 65).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  change (BitVec.setWidth 64 (0#65 + (y.setWidth 65 + x.setWidth 65))).toNat = (x + y).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    hsx, hsy, show (0#65).toNat = 0 from rfl, Nat.zero_add]
  have hsum : (y.toNat + x.toNat) % 2 ^ 65 = y.toNat + x.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hsum, Nat.mod_mod_of_dvd _ (by decide), Nat.add_comm y.toNat x.toNat]

theorem addWithCarry64_sub_val (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  simp only [ite_true]
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_not]
  have hsx : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsy : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
  change (BitVec.setWidth 64 (1#65 + ((~~~y).setWidth 65 + x.setWidth 65))).toNat = (x - y).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, hsx, hsy,
    show (1#65).toNat = 1 from rfl, BitVec.toNat_sub]
  have hsum : (2 ^ 64 - 1 - y.toNat + x.toNat) % 2 ^ 65 = 2 ^ 64 - 1 - y.toNat + x.toNat :=
    Nat.mod_eq_of_lt (by omega)
  rw [hsum, Nat.mod_mod_of_dvd _ (by decide)]
  rw [show 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) = 2 ^ 64 - y.toNat + x.toNat by omega]

/-! ## Register & DWalk step helpers -/

theorem writeReg64_readReg64_gpr_same (s : Arm64.State) (idx : BitVec 5) (h31 : idx ≠ 31#5) (v : BitVec 64) :
    (s.writeReg64 (.gpr idx) v).readReg64 (.gpr idx) = v := by
  have hb : (idx == 31#5) = false := beq_eq_false_iff_ne.mpr h31
  simp [Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read, hb]

theorem writeReg64_readReg64_gpr_ne (s : Arm64.State) (i j : BitVec 5) (hne : i ≠ j) (v : BitVec 64) :
    (s.writeReg64 (.gpr i) v).readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
  by_cases hi : i == 31#5
  · simp [Arm64.State.writeReg64, Arm64.State.readReg64, hi]
  · simp [Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read,
      hi, hne.symm]

theorem dwalk_step {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Contract.Event}
    {d : Nat} {s t : Arm64.State} {i : Arm64.Instr} {evs : List Contract.Event}
    (hrun : s.status = .Running)
    (hf : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false)
    (hnc : isCall i = false)
    (hrest : DWalk prog mkEv d (prog.evalInst i s) t evs) :
    DWalk prog mkEv d s t (mkEv i s :: evs) :=
  DWalk.step hrun hf (fun ⟨hr, _⟩ => by rw [hret] at hr; cases hr)
    (by rw [depthAfter_flat d hret hnc]; exact hrest)

theorem dwalk_last {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Contract.Event}
    {s : Arm64.State} {i : Arm64.Instr}
    (hrun : s.status = .Running)
    (hf : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = true)
    (halive : (prog.evalInst i s).status = .Running) :
    DWalk prog mkEv 0 s (prog.evalInst i s) [mkEv i s] :=
  DWalk.last hrun hf hret halive

/-! ## Exact `evalInst` semantic lemmas for every instruction in `lantern_base64url` -/

theorem evalInst_adr_page (prog : Arm64.Program) (rd : Reg) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.adr true rd off) s =
      (s.writeReg64 rd ((s.pc &&& 0xfffffffffffff000#64) + off)).advancePC := rfl

theorem evalInst_add64_imm (prog : Arm64.Program) (rd rn : Reg) (imm12 : BitVec 12) (s : Arm64.State) :
    prog.evalInst (.addSubImm .W64 .ADD rd rn imm12 false) s =
      (s.writeReg64 rd (s.readReg64 rn + imm12.zeroExtend 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.evalAddSub, Bool.false_eq_true,
    ↓reduceIte, addWithCarry64_add_val]

theorem evalInst_sub64_imm (prog : Arm64.Program) (rd rn : Reg) (imm12 : BitVec 12) (s : Arm64.State) :
    prog.evalInst (.addSubImm .W64 .SUB rd rn imm12 false) s =
      (s.writeReg64 rd (s.readReg64 rn - imm12.zeroExtend 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.evalAddSub, Bool.false_eq_true,
    ↓reduceIte, addWithCarry64_sub_val]

theorem evalInst_subs64_xzr_imm (prog : Arm64.Program) (rn : Reg) (imm12 : BitVec 12) (s : Arm64.State) :
    prog.evalInst (.addSubImm .W64 .SUBS .xzr rn imm12 false) s =
      (s.setPState (AddWithCarry64 (s.readReg64 rn) (~~~(imm12.zeroExtend 64)) true).2).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.evalAddSub,
    Bool.false_eq_true, ↓reduceIte]

theorem evalInst_bCond_cc (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.bCond .CC off) s =
      if !s.pstate.c then s.setPC (s.pc + off) else s.advancePC := rfl

theorem evalInst_b (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.b off) s = s.setPC (s.pc + off) := rfl

theorem evalInst_cbz64 (prog : Arm64.Program) (rt : Reg) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.cbz .W64 false rt off) s =
      if s.readReg64 rt == 0#64 then s.setPC (s.pc + off) else s.advancePC := rfl

theorem evalInst_ret (prog : Arm64.Program) (rn : Reg) (s : Arm64.State) :
    prog.evalInst (.ret rn) s = s.setPC (s.readReg64 rn) := rfl

theorem evalInst_ldr_b8_offset (prog : Arm64.Program) (rt : Reg) (base : BitVec 5) (off : BitVec 64)
    (s : Arm64.State) (hread : s.mem.canRead (s.readReg64 (.gpr base) + off) 1 = true) :
    prog.evalInst (.ldr .W32 .B8 false rt (.Offset (.gpr base) off)) s =
      (s.writeReg64 rt ((s.mem.read8 (s.readReg64 (.gpr base) + off)).zeroExtend 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, hread, Arm64.Memory.readSized, Arm64.State.writeReg,
    bv_setWidth_8_64_truncate]

theorem evalInst_ldr_b8_regoff (prog : Arm64.Program) (rt : Reg) (base idx : BitVec 5)
    (s : Arm64.State)
    (hread : s.mem.canRead (s.readReg64 (.gpr base) + s.readReg64 (.gpr idx)) 1 = true) :
    prog.evalInst (.ldr .W32 .B8 false rt (.RegOffset (.gpr base) (.gpr idx) .UXTX 0)) s =
      (s.writeReg64 rt
        ((s.mem.read8 (s.readReg64 (.gpr base) + s.readReg64 (.gpr idx))).zeroExtend 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.evalAddrMode, Arm64.extendVal,
    BitVec.shiftLeft_zero, Arm64.MemWidth.bytes, hread, Arm64.Memory.readSized,
    Arm64.State.writeReg, bv_setWidth_8_64_truncate]

theorem evalInst_str_b8_post (prog : Arm64.Program) (rt : Reg) (base : BitVec 5)
    (s : Arm64.State)
    (hwrite : s.mem.canWrite (s.readReg64 (.gpr base)) 1 = true) :
    prog.evalInst (.str .B8 rt (.PostIndex (.gpr base) 1#64)) s =
      ((s.setMem (s.mem.write8 (s.readReg64 (.gpr base)) ((s.readReg64 rt).truncate 8))).writeReg64
        (.gpr base) (s.readReg64 (.gpr base) + 1#64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execStr,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, hwrite, Arm64.Memory.writeSized]

private theorem evalLogical_orr32 (x y : BitVec 32) (ps : PState) :
    Arm64.evalLogical .W32 .ORR (x.zeroExtend 64) (y.zeroExtend 64) ps =
      ((x ||| y).zeroExtend 64, none) := by
  unfold Arm64.evalLogical
  dsimp only
  congr 2
  apply BitVec.eq_of_toNat_eq
  have h1 : x.toNat < 2 ^ 32 := x.isLt
  have h2 : y.toNat < 2 ^ 32 := y.isLt
  change (BitVec.setWidth 32 (x.setWidth 64 ||| y.setWidth 64)).toNat =
    ((x ||| y).setWidth 64).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_or]
  have hx64 : x.toNat % 2 ^ 64 = x.toNat := Nat.mod_eq_of_lt (by omega)
  have hy64 : y.toNat % 2 ^ 64 = y.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hx64, hy64]
  have hlt : x.toNat ||| y.toNat < 2 ^ 32 := Nat.or_lt_two_pow h1 h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem evalInst_orr32_lsl (prog : Arm64.Program) (rd rn rm : Reg) (amt : Nat) (s : Arm64.State) :
    prog.evalInst (.logicalShift .W32 .ORR rd rn rm .LSL amt) s =
      (s.writeReg64 rd
        ((s.readReg32 rn ||| (s.readReg32 rm <<< (amt % 32))).zeroExtend 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.State.readReg, Arm64.shiftVal, Arm64.shift32]
  have htrunc : ((s.readReg32 rm).zeroExtend 64).truncate 32 = s.readReg32 rm := by
    apply BitVec.eq_of_toNat_eq
    have h := (s.readReg32 rm).isLt
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [htrunc, evalLogical_orr32]
  simp only [Arm64.State.writeReg, bv_setWidth_32_64_truncate]

private theorem evalLogical_and32_63 (x : BitVec 32) (ps : PState) :
    Arm64.evalLogical .W32 .AND (x.zeroExtend 64) 0x0000003f0000003f#64 ps =
      ((x &&& 0x3f#32).zeroExtend 64, none) := by
  unfold Arm64.evalLogical
  dsimp only
  congr 2
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 32 := x.isLt
  change (BitVec.setWidth 32 (x.setWidth 64 &&& 0x0000003f0000003f#64)).toNat =
    ((x &&& 0x3f#32).setWidth 64).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (0x0000003f0000003f#64).toNat = 0x3f0000003f from rfl,
    show (0x3f#32).toNat = 63 from rfl]
  have hx64 : x.toNat % 2 ^ 64 = x.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hx64]
  have hand1 : (x.toNat &&& 0x3f0000003f) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt Nat.and_le_left hx
  have hand64 : (x.toNat &&& 63) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  rw [Nat.mod_eq_of_lt hand1, Nat.mod_eq_of_lt hand64]
  have hbit : ∀ k, (x.toNat &&& 0x3f0000003f).testBit k = (x.toNat &&& 63).testBit k := by
    intro k
    simp only [Nat.testBit_and]
    by_cases hk : k < 32
    · have hall32 : ∀ j ∈ List.range 32, Nat.testBit 0x3f0000003f j = Nat.testBit 63 j := by
        decide +kernel
      rw [hall32 k (List.mem_range.mpr hk)]
    · have hx0 : x.toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hx0]
  exact Nat.eq_of_testBit_eq hbit

theorem evalInst_and32_63 (prog : Arm64.Program) (rd rn : Reg) (s : Arm64.State) :
    prog.evalInst (.logicalImm .W32 .AND rd rn 0x0000003f0000003f#64) s =
      (s.writeReg64 rd ((s.readReg32 rn &&& 0x3f#32).zeroExtend 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLogicalImm,
    Arm64.State.readReg, evalLogical_and32_63, Arm64.State.writeReg, bv_setWidth_32_64_truncate]

theorem evalBitfield_ubfm32_18_31 (dst src : BitVec 32) :
    Arm64.evalBitfield .W32 .UBFM (dst.zeroExtend 64) (src.zeroExtend 64) 18 31 =
      (src >>> 18).zeroExtend 64 := by
  unfold Arm64.evalBitfield
  simp only [bv_setWidth_32_64_truncate]
  have hc : (BitfieldOp.UBFM == BitfieldOp.UBFM && (31 % 32 + 1 == 32)) = true := by decide
  simp only [hc, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  have hsrc : src.toNat < 2 ^ 32 := src.isLt
  change (BitVec.setWidth 32 (src.setWidth 64 >>> (18 % 32))).toNat =
    ((src >>> 18).setWidth 64).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, show 18 % 32 = 18 from rfl]
  have h64 : src.toNat % 2 ^ 64 = src.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h64]
  have hsh : src.toNat >>> 18 < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  rw [Nat.mod_eq_of_lt hsh, Nat.mod_eq_of_lt (by omega)]

theorem evalBitfield_ubfm32_12_17 (dst src : BitVec 32) :
    Arm64.evalBitfield .W32 .UBFM (dst.zeroExtend 64) (src.zeroExtend 64) 12 17 =
      ((src >>> 12) &&& 0x3f#32).zeroExtend 64 := by
  unfold Arm64.evalBitfield
  simp only [bv_setWidth_32_64_truncate]
  have hc1 : (BitfieldOp.UBFM == BitfieldOp.UBFM && (17 % 32 + 1 == 32)) = false := by decide
  have hc2 : (BitfieldOp.UBFM == BitfieldOp.SBFM && (17 % 32 + 1 == 32)) = false := by decide
  have hc3 : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide (12 % 32 > 17 % 32) &&
    (17 % 32 + 1 == 12 % 32)) = false := by decide
  simp only [hc1, hc2, hc3, Bool.false_eq_true, ↓reduceIte]
  have hc4 : (17 % 32 ≥ 12 % 32) := by decide
  simp only [hc4, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  have hsrc : src.toNat < 2 ^ 32 := src.isLt
  have hmask : (BitVec.ofNat 64 (Nat.shiftLeft 1 (17 % 32 - 12 % 32 + 1) - 1)).toNat = 63 := by decide
  change (BitVec.setWidth 32 (src.setWidth 64 >>> (12 % 32) &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 (17 % 32 - 12 % 32 + 1) - 1))).toNat =
    (((src >>> 12) &&& 0x3f#32).setWidth 64).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show 12 % 32 = 12 from rfl, hmask, show (0x3f#32).toNat = 63 from rfl]
  have h64 : src.toNat % 2 ^ 64 = src.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h64]
  have hand : (src.toNat >>> 12 &&& 63) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  rw [Nat.mod_eq_of_lt hand, Nat.mod_eq_of_lt (by omega)]

theorem evalBitfield_ubfm32_6_11 (dst src : BitVec 32) :
    Arm64.evalBitfield .W32 .UBFM (dst.zeroExtend 64) (src.zeroExtend 64) 6 11 =
      ((src >>> 6) &&& 0x3f#32).zeroExtend 64 := by
  unfold Arm64.evalBitfield
  simp only [bv_setWidth_32_64_truncate]
  have hc1 : (BitfieldOp.UBFM == BitfieldOp.UBFM && (11 % 32 + 1 == 32)) = false := by decide
  have hc2 : (BitfieldOp.UBFM == BitfieldOp.SBFM && (11 % 32 + 1 == 32)) = false := by decide
  have hc3 : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide (6 % 32 > 11 % 32) &&
    (11 % 32 + 1 == 6 % 32)) = false := by decide
  simp only [hc1, hc2, hc3, Bool.false_eq_true, ↓reduceIte]
  have hc4 : (11 % 32 ≥ 6 % 32) := by decide
  simp only [hc4, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  have hsrc : src.toNat < 2 ^ 32 := src.isLt
  have hmask : (BitVec.ofNat 64 (Nat.shiftLeft 1 (11 % 32 - 6 % 32 + 1) - 1)).toNat = 63 := by decide
  change (BitVec.setWidth 32 (src.setWidth 64 >>> (6 % 32) &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 (11 % 32 - 6 % 32 + 1) - 1))).toNat =
    (((src >>> 6) &&& 0x3f#32).setWidth 64).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show 6 % 32 = 6 from rfl, hmask, show (0x3f#32).toNat = 63 from rfl]
  have h64 : src.toNat % 2 ^ 64 = src.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h64]
  have hand : (src.toNat >>> 6 &&& 63) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  rw [Nat.mod_eq_of_lt hand, Nat.mod_eq_of_lt (by omega)]

theorem evalBitfield_ubfm32_16_15 (dst src : BitVec 32) :
    Arm64.evalBitfield .W32 .UBFM (dst.zeroExtend 64) (src.zeroExtend 64) 16 15 =
      (src <<< 16).zeroExtend 64 := by
  unfold Arm64.evalBitfield
  simp only [bv_setWidth_32_64_truncate]
  have hc1 : (BitfieldOp.UBFM == BitfieldOp.UBFM && (15 % 32 + 1 == 32)) = false := by decide
  have hc2 : (BitfieldOp.UBFM == BitfieldOp.SBFM && (15 % 32 + 1 == 32)) = false := by decide
  have hc3 : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide (16 % 32 > 15 % 32) &&
    (15 % 32 + 1 == 16 % 32)) = true := by decide
  simp only [hc1, hc2, hc3, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  have hsrc : src.toNat < 2 ^ 32 := src.isLt
  change (BitVec.setWidth 32 (src.setWidth 64 <<< (32 - 16 % 32))).toNat =
    ((src <<< 16).setWidth 64).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, show 32 - 16 % 32 = 16 from rfl]
  have h64 : src.toNat % 2 ^ 64 = src.toNat := Nat.mod_eq_of_lt (by omega)
  have hlt1 : src.toNat <<< 16 % 2 ^ 64 = src.toNat <<< 16 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt2 : (src.toNat <<< 16 % 2 ^ 32) % 2 ^ 64 = src.toNat <<< 16 % 2 ^ 32 :=
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  rw [h64, hlt1, hlt2]

theorem evalInst_ubfm32_18_31 (prog : Arm64.Program) (rd rn : Reg) (s : Arm64.State) :
    prog.evalInst (.bitfield .W32 .UBFM rd rn 18 31) s =
      (s.writeReg64 rd ((s.readReg32 rn >>> 18).zeroExtend 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execBitfield,
    Arm64.State.readReg, evalBitfield_ubfm32_18_31, Arm64.State.writeReg, bv_setWidth_32_64_truncate]

theorem evalInst_ubfm32_12_17 (prog : Arm64.Program) (rd rn : Reg) (s : Arm64.State) :
    prog.evalInst (.bitfield .W32 .UBFM rd rn 12 17) s =
      (s.writeReg64 rd (((s.readReg32 rn >>> 12) &&& 0x3f#32).zeroExtend 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execBitfield,
    Arm64.State.readReg, evalBitfield_ubfm32_12_17, Arm64.State.writeReg, bv_setWidth_32_64_truncate]

theorem evalInst_ubfm32_6_11 (prog : Arm64.Program) (rd rn : Reg) (s : Arm64.State) :
    prog.evalInst (.bitfield .W32 .UBFM rd rn 6 11) s =
      (s.writeReg64 rd (((s.readReg32 rn >>> 6) &&& 0x3f#32).zeroExtend 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execBitfield,
    Arm64.State.readReg, evalBitfield_ubfm32_6_11, Arm64.State.writeReg, bv_setWidth_32_64_truncate]

theorem evalInst_ubfm32_16_15 (prog : Arm64.Program) (rd rn : Reg) (s : Arm64.State) :
    prog.evalInst (.bitfield .W32 .UBFM rd rn 16 15) s =
      (s.writeReg64 rd ((s.readReg32 rn <<< 16).zeroExtend 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execBitfield,
    Arm64.State.readReg, evalBitfield_ubfm32_16_15, Arm64.State.writeReg, bv_setWidth_32_64_truncate]

end Lantern.Proofs.ARM64.lantern_base64url
