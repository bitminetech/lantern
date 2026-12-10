import LanternProofs.ARM64.Contract

/-!
Reusable ARM64 (`Armv8.0-A`, AAPCS64) proof helpers for `LanternProofs`:
- Image loading and 32-bit word fetch (`canExec_rx_4`, `ofWords_code_length`,
  `ofWords_code_bytes`, `fetch_word_at`)
- 64-bit arithmetic & register file lemmas (`addWithCarry64_false_res`,
  `addWithCarry64_false_c`, `writeReg64_readReg64_same`, `writeReg64_readReg64_diff`)
- `DWalk`, trace projection, stack/data/call helpers (`dwalk_flat_step`,
  `stackUse_eq_zero_of_sp`, `stackUse_le_of_all`, `dataBytes_eq_nil_of_all`,
  `calls_eq_nil_of_all`)
- Non-vacuity code memory constructor (`mkCodeMem`, `mkCodeMem_codeLoaded`)
-/
namespace Lantern.Proofs.ARM64.Helpers

open Arm64
open Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract

/-! ### Code Fetch & `Arm64.Program.ofWords` Helpers -/

theorem canExec_rx_4 (m : Arm64.Memory) (addr : BitVec 64)
    (h0 : m.perm (addr + 0#64) = some Perm.rx)
    (h1 : m.perm (addr + 1#64) = some Perm.rx)
    (h2 : m.perm (addr + 2#64) = some Perm.rx)
    (h3 : m.perm (addr + 3#64) = some Perm.rx) :
    m.canExec addr 4 = true := by
  rw [BitVec.add_zero] at h0
  have ha2 : addr + 1#64 + 1#64 = addr + 2#64 := by bv_omega
  have ha3 : addr + 2#64 + 1#64 = addr + 3#64 := by bv_omega
  simp [Arm64.Memory.canExec, Arm64.Memory.allPerm, h0, h1, ha2, h2, ha3, h3, Perm.rx]

private theorem wordToBytesLE_length (w : BitVec 32) :
    (Arm64.Program.wordToBytesLE w).length = 4 := rfl

private theorem wordToBytesLE_pack (w : BitVec 32) :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [BitVec.toNat_append, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  have hw := w.isLt
  rcases (by omega : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨ 32 ≤ k) with
    hk | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ | hk
  · have h1 : ¬(8 ≤ k) := by omega
    simp [hk, h1]
  · have h1 : ¬(8 ≤ k - 8) := by omega
    have h2 : k - 8 < 8 := by omega
    have h3 : ¬(k < 8) := by omega
    simp [hk1, h1, h2, h3, show 8 + (k - 8) = k from by omega]
  · have h0 : 8 ≤ k := by omega
    have h1 : 8 ≤ k - 8 := by omega
    have h2 : ¬(8 ≤ k - 8 - 8) := by omega
    have h3 : k - 8 - 8 < 8 := by omega
    have h4 : ¬(k - 8 < 8) := by omega
    have h5 : ¬(k < 8) := by omega
    simp [h0, h1, h2, h3, h4, h5, show 16 + (k - 8 - 8) = k from by omega]
  · have h0 : 8 ≤ k := by omega
    have h1 : 8 ≤ k - 8 := by omega
    have h2 : 8 ≤ k - 8 - 8 := by omega
    have h3 : k - 8 - 8 - 8 < 8 := by omega
    have h4 : ¬(k - 8 - 8 < 8) := by omega
    have h5 : ¬(k - 8 < 8) := by omega
    have h6 : ¬(k < 8) := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, show 24 + (k - 8 - 8 - 8) = k from by omega]
  · have h0 : w.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
    have h1 : 8 ≤ k := by omega
    have h2 : 8 ≤ k - 8 := by omega
    have h3 : 8 ≤ k - 8 - 8 := by omega
    have h4 : ¬(k - 8 - 8 - 8 < 8) := by omega
    have h5 : ¬(k - 8 - 8 < 8) := by omega
    have h6 : ¬(k - 8 < 8) := by omega
    have h7 : ¬(k < 8) := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

theorem ofWords_code_length (base : BitVec 64) (words : List (BitVec 32)) :
    (Arm64.Program.ofWords base words).code.length = 4 * words.length := by
  simp only [Arm64.Program.ofWords]
  induction words with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, wordToBytesLE_length, ih, List.length_cons]
    omega

theorem ofWords_code_bytes (base : BitVec 64) (words : List (BitVec 32))
    (k : Nat) (hk : k < words.length) :
    let c := (Arm64.Program.ofWords base words).code
    c[4 * k + 3]! ++ c[4 * k + 2]! ++ c[4 * k + 1]! ++ c[4 * k + 0]! = words[k]! := by
  simp only [Arm64.Program.ofWords]
  induction words generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons w ws ih =>
    cases k with
    | zero =>
      simp only [List.flatMap_cons, List.getElem!_cons_zero, Nat.mul_zero, Nat.zero_add]
      change w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w
      exact wordToBytesLE_pack w
    | succ k' =>
      have hk' : k' < ws.length := Nat.succ_lt_succ_iff.mp hk
      have hsub : ∀ j < 4,
          ((Arm64.Program.wordToBytesLE w ++ ws.flatMap Arm64.Program.wordToBytesLE)[4 * (k' + 1) + j]!) =
          (ws.flatMap Arm64.Program.wordToBytesLE)[4 * k' + j]! := by
        intro j hj
        have hlen : (Arm64.Program.wordToBytesLE w).length = 4 := rfl
        have hlt : 4 * k' + j < (ws.flatMap Arm64.Program.wordToBytesLE).length := by
          have := ofWords_code_length base ws
          simp only [Arm64.Program.ofWords] at this
          omega
        have heq : 4 * (k' + 1) + j = (Arm64.Program.wordToBytesLE w).length + (4 * k' + j) := by
          rw [hlen]; omega
        rw [heq]
        rw [getElem!_pos (Arm64.Program.wordToBytesLE w ++ ws.flatMap Arm64.Program.wordToBytesLE) _ (by rw [List.length_append]; omega)]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        exact (getElem!_pos (ws.flatMap Arm64.Program.wordToBytesLE) (4 * k' + j) hlt).symm
      rw [List.flatMap_cons]
      rw [hsub 3 (by omega), hsub 2 (by omega), hsub 1 (by omega), hsub 0 (by omega)]
      simpa using ih k' hk'

theorem fetch_word_at (base : BitVec 64) (words : Array (BitVec 32)) (m : Arm64.Memory)
    (hload : (Arm64.Program.ofWords base words.toList).CodeLoaded m)
    (k : Fin words.size) :
    (Arm64.Program.ofWords base words.toList).fetchMem m (base + BitVec.ofNat 64 (4 * k.val)) =
      Arm64.decode words[k.val] := by
  have hcl := hload
  rw [Arm64.Program.CodeLoaded] at hcl
  obtain ⟨halign, hfit, hbytes⟩ := hcl
  have hlen : (Arm64.Program.ofWords base words.toList).code.length = 4 * words.size := by
    simpa [Array.length_toList] using ofWords_code_length base words.toList
  have hextern : ((Arm64.Program.ofWords base words.toList).externAt?
      (base + BitVec.ofNat 64 (4 * k.val))).isSome = false := by
    simp [Arm64.Program.externAt?, Arm64.Program.hookAtOff?, Arm64.Program.ofWords]
  have hbmod : base.toNat % 4 = 0 := halign
  have hbfit : base.toNat + 4 * words.size ≤ 2 ^ 64 := by rw [← hlen]; exact hfit
  have hk_lt : 4 * k.val < 4 * words.size := by omega
  have hpcAlign : (base + BitVec.ofNat 64 (4 * k.val)).toNat % 4 = 0 := by bv_omega
  have hr : ∀ (j : Nat) (hj : j < 4),
      m.read8 (base + BitVec.ofNat 64 (4 * k.val) + BitVec.ofNat 64 j) =
        (Arm64.Program.ofWords base words.toList).code[4 * k.val + j]! ∧
      m.perm (base + BitVec.ofNat 64 (4 * k.val) + BitVec.ofNat 64 j) = some Perm.rx := by
    intro j hj
    have heq : base + BitVec.ofNat 64 (4 * k.val) + BitVec.ofNat 64 j =
        base + BitVec.ofNat 64 (4 * k.val + j) := by bv_omega
    rw [heq]
    have hidx : 4 * k.val + j < (Arm64.Program.ofWords base words.toList).code.length := by
      rw [hlen]; omega
    have hget : (Arm64.Program.ofWords base words.toList).code[4 * k.val + j]'hidx =
        (Arm64.Program.ofWords base words.toList).code[4 * k.val + j]! :=
      (getElem!_pos (Arm64.Program.ofWords base words.toList).code (4 * k.val + j) hidx).symm
    exact ⟨(hbytes (4 * k.val + j) hidx).1.trans hget, (hbytes (4 * k.val + j) hidx).2.1⟩
  have hcan : m.canExec (base + BitVec.ofNat 64 (4 * k.val)) 4 = true :=
    canExec_rx_4 m (base + BitVec.ofNat 64 (4 * k.val))
      (hr 0 (by omega)).2 (hr 1 (by omega)).2 (hr 2 (by omega)).2 (hr 3 (by omega)).2
  have hread : m.read32 (base + BitVec.ofNat 64 (4 * k.val)) = words[k.val] := by
    unfold Arm64.Memory.read32
    rw [(hr 0 (by omega)).1, (hr 1 (by omega)).1, (hr 2 (by omega)).1, (hr 3 (by omega)).1]
    have hcb := ofWords_code_bytes base words.toList k.val (by simp)
    have hwl : words.toList[k.val]! = words[k.val] := by
      rw [getElem!_pos words.toList k.val (by simp)]
      rfl
    exact hcb.trans hwl
  unfold Arm64.Program.fetchMem
  rw [hextern]
  simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, hpcAlign, not_true_eq_false, hcan, Bool.not_true]
  rw [hread]

/-! ### Arithmetic & Register Helpers -/

theorem addWithCarry64_false_res (x y : BitVec 64) :
    (AddWithCarry64 x y false).1 = x + y := by
  unfold AddWithCarry64
  dsimp only
  apply BitVec.eq_of_toNat_eq
  change (0#65 + (y.setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 = (x + y).toNat
  have hx := x.isLt
  have hy := y.isLt
  have hy65 : (y.setWidth 65).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (y.setWidth 65 + x.setWidth 65).toNat = y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.zero_add, hsum, BitVec.toNat_add]
  omega

theorem addWithCarry64_false_c (x y : BitVec 64) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (0#65 + (y.setWidth 65 + x.setWidth 65)).msb = decide (2 ^ 64 ≤ x.toNat + y.toNat)
  rw [BitVec.zero_add]
  have hx := x.isLt
  have hy := y.isLt
  have hy65 : (y.setWidth 65).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (y.setWidth 65 + x.setWidth 65).toNat = y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.msb_eq_decide, hsum]
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat
  · have : 2 ^ 64 ≤ y.toNat + x.toNat := by omega
    simp [h, this]
  · have : ¬(2 ^ 64 ≤ y.toNat + x.toNat) := by omega
    simp [h, this]

theorem writeReg64_readReg64_same (s : Arm64.State) (i : BitVec 5) (hi : i ≠ 31#5)
    (v : BitVec 64) :
    (s.writeReg64 (.gpr i) v).readReg64 (.gpr i) = v := by
  simp [State.writeReg64, State.readReg64, RegFile.write, RegFile.read, hi]

theorem writeReg64_readReg64_diff (s : Arm64.State) (i j : BitVec 5) (v : BitVec 64)
    (hne : j ≠ i) :
    (s.writeReg64 (.gpr i) v).readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
  by_cases hi : i = 31#5
  · subst hi; simp [State.writeReg64]
  · by_cases hj : j = 31#5
    · subst hj; simp [State.readReg64]
    · simp [State.writeReg64, State.readReg64, RegFile.write, RegFile.read, hi, hj, hne]

/-! ### `DWalk`, Trace Projection & Non-Vacuity Helpers -/

theorem dwalk_flat_step {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false)
    (hcall : isCall i = false)
    (hrest : DWalk prog mkEv 0 (prog.evalInst i s) t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  refine .step hrun hfetch (fun h => by simp [hret] at h) ?_
  rw [depthAfter_flat 0 hret hcall]
  exact hrest

theorem stackUse_eq_zero_of_sp (e : Contract.Env) (evs : List Event)
    (hsp : ∀ ev ∈ evs, ev.low = e.state.sp) :
    Contract.stackUse e evs = 0 := by
  have hfold : ∀ (l : List Event) (acc : Nat), acc = 0 → (∀ ev ∈ l, ev.low = e.state.sp) →
      (l.map fun ev => (e.state.sp - ev.low).toNat).foldl max acc = 0 := by
    intro l acc hacc hl
    induction l generalizing acc with
    | nil => exact hacc
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      · rw [hl x (List.mem_cons_self ..), BitVec.sub_self, hacc]; rfl
      · intro y hy; exact hl y (List.mem_cons_of_mem _ hy)
  unfold Contract.stackUse
  exact hfold evs 0 rfl hsp

theorem stackUse_le_of_all (e : Contract.Env) (evs : List Event) (bound : Nat)
    (hsp : ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ bound) :
    Contract.stackUse e evs ≤ bound := by
  have hfold : ∀ (l : List Event) (acc : Nat), acc ≤ bound →
      (∀ ev ∈ l, (e.state.sp - ev.low).toNat ≤ bound) →
      (l.map fun ev => (e.state.sp - ev.low).toNat).foldl max acc ≤ bound := by
    intro l acc hacc hl
    induction l generalizing acc with
    | nil => exact hacc
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hacc, hl x (List.mem_cons_self ..)⟩)
        (fun y hy => hl y (List.mem_cons_of_mem _ hy))
  unfold Contract.stackUse
  exact hfold evs 0 (Nat.zero_le _) hsp

theorem dataBytes_eq_nil_of_all (e : Contract.Env) (write : Bool) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.accesses = []) :
    Contract.dataBytes e write evs = [] := by
  unfold Contract.dataBytes
  have hfl : evs.flatMap Event.accesses = [] := by
    induction evs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, h x (List.mem_cons_self ..), List.nil_append]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
  rw [hfl]
  rfl

theorem calls_eq_nil_of_all (e : Contract.Env) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.target = none) :
    Contract.calls e evs = [] := by
  unfold Contract.calls
  rw [List.filterMap_eq_nil_iff]
  intro ev hev
  simp [h ev hev]

def mkCodeMem (base : BitVec 64) (prog : Arm64.Program) : Arm64.Memory :=
  { cells := fun p =>
      if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
        some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
      else none }

theorem mkCodeMem_codeLoaded (base : BitVec 64) (words : Array (BitVec 32))
    (halign : base.toNat % 4 = 0)
    (hfit : base.toNat + 4 * words.size ≤ 2 ^ 64) :
    let prog := Arm64.Program.ofWords base words.toList
    prog.CodeLoaded (mkCodeMem base prog) := by
  intro prog
  have hlen : prog.code.length = 4 * words.size := by
    simpa [Array.length_toList] using ofWords_code_length base words.toList
  rw [Arm64.Program.CodeLoaded]
  refine ⟨halign, by rw [hlen]; exact hfit, ?_⟩
  intro i hi
  have haddr : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    change (base + BitVec.ofNat 64 i).toNat = base.toNat + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hi64 : i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt (by omega)]
  have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
      (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
    rw [haddr]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx_eq : (prog.base + BitVec.ofNat 64 i).toNat - base.toNat = i := by
    rw [haddr]; omega
  have hcell : (mkCodeMem base prog).cells (prog.base + BitVec.ofNat 64 i) =
      some (some Perm.rx, prog.code[i]) := by
    dsimp only [mkCodeMem]
    split
    · simp only [hidx_eq]
    · next h => exact absurd hcond h
  change (mkCodeMem base prog).read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
    (mkCodeMem base prog).perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    (mkCodeMem base prog).isLazyFree (prog.base + BitVec.ofNat 64 i) = false
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
  exact ⟨trivial, rfl, rfl⟩

/-! ### Reusable Memory, Permission & Little-Endian Lemmas (`Helpers.Mem`) -/

namespace Mem

open Lantern.Reference

theorem addr_add_nat (a k : Nat) (hfit : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hfit]

theorem addr_within_sub {base off j len : Nat} (hFits : base + len ≤ 2 ^ 64)
    (hOff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  have hEq : addr (base + off) + BitVec.ofNat 64 j = addr (base + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_assoc]
  rw [hEq]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem allPerm_of_forall {m : Arm64.Memory} {p : Option Perm → Bool} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, p (m.perm (base + BitVec.ofNat 64 j)) = true) →
      m.allPerm p base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of_forall n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

theorem allNoLazyFree_of_canRead1 {m : Arm64.Memory} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, m.canRead (base + BitVec.ofNat 64 j) 1 = true) →
      m.allNoLazyFree base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true]
    refine ⟨?_, allNoLazyFree_of_canRead1 n fun j hj => ?_⟩
    · have h0 := h 0 (by omega)
      simp only [Arm64.Memory.canRead, Arm64.Memory.allNoLazyFree, Bool.and_eq_true,
        Bool.and_true, BitVec.add_zero] at h0
      exact h0.2
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
      exact h (j + 1) (by omega)

theorem canRead8_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 8 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 8 fun j hj => ?_, allNoLazyFree_of_canRead1 8 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

theorem canWrite8_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 8 = true := by
  apply allPerm_of_forall 8
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

theorem read8_write8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8]

theorem read8_write8_ne (m : Arm64.Memory) {a p : BitVec 64} (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).read8 p = m.read8 p := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8, h]

theorem perm_write8 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm p = m.perm p := by
  by_cases hpa : p = a
  · subst hpa
    simp only [Arm64.Memory.perm, Arm64.Memory.write8, Arm64.Memory.rawPerm, ite_true]
    cases hc : m.cells p with
    | none => rfl
    | some cell =>
      rcases cell with ⟨op, _⟩
      cases op <;> rfl
  · simp [Arm64.Memory.perm, Arm64.Memory.write8, hpa]

theorem isLazyFree_write8_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8)
    (h : m.isLazyFree p = false) :
    (m.write8 a v).isLazyFree p = false := by
  by_cases hpa : p = a
  · subst hpa
    unfold Arm64.Memory.isLazyFree Arm64.Memory.write8
    cases hc : m.rawPerm p <;> simp
  · simpa [Arm64.Memory.isLazyFree, Arm64.Memory.write8, hpa] using h

theorem perm_write64 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write64, perm_write8]

theorem isLazyFree_write64_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (h : m.isLazyFree p = false) :
    (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  repeat (first | apply isLazyFree_write8_false | exact h)

theorem read8_write64_outside (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (v : BitVec 64) (p : BitVec 64) (hOut : ¬Within base 8 p) :
    (m.write64 (addr base) v).read8 p = m.read8 p := by
  have hNe : ∀ j < 8, p ≠ addr base + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hOut
    rw [heq]
    exact addr_within_sub hFits (off := 0) (by omega) hj
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hNe 7 (by omega)), read8_write8_ne _ _ (hNe 6 (by omega)),
    read8_write8_ne _ _ (hNe 5 (by omega)), read8_write8_ne _ _ (hNe 4 (by omega)),
    read8_write8_ne _ _ (hNe 3 (by omega)), read8_write8_ne _ _ (hNe 2 (by omega)),
    read8_write8_ne _ _ (hNe 1 (by omega)), read8_write8_ne _ _ (hNe 0 (by omega))]

theorem read8_write64_byte (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (v : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.write64 (addr base) v).read8 (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hAddr : ∀ k : Nat, addr base + BitVec.ofNat 64 k = addr (base + k) := fun k => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hInj : ∀ k < 8, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := by
    intro k hk hne heq
    rw [hAddr k] at heq
    have ht := congrArg BitVec.toNat heq
    simp only [addr, BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega),
      Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)] at ht
    omega
  simp only [Arm64.Memory.write64]
  have h01234567 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h01234567 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 1 (by omega) (by omega)),
      show addr (base + 0) = addr base + 0#64 by simp, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      show addr (base + 1) = addr base + 1#64 by exact (hAddr 1).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      show addr (base + 2) = addr base + 2#64 by exact (hAddr 2).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      show addr (base + 3) = addr base + 3#64 by exact (hAddr 3).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      show addr (base + 4) = addr base + 4#64 by exact (hAddr 4).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      show addr (base + 5) = addr base + 5#64 by exact (hAddr 5).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      show addr (base + 6) = addr base + 6#64 by exact (hAddr 6).symm, read8_write8_eq]
  · rw [show addr (base + 7) = addr base + 7#64 by exact (hAddr 7).symm, read8_write8_eq]

theorem bv8_append_toNat {n : Nat} (hi : BitVec n) (lo : BitVec 8) :
    (hi ++ lo).toNat = hi.toNat * 256 + lo.toNat := by
  have hEq : hi ++ lo = (hi.setWidth (n + 8) <<< 8) ||| lo.setWidth (n + 8) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_or, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases h8 : k < 8
    · simp [h8, hk]
    · simp [h8, show 8 ≤ k by omega, hk, show k - 8 < n + 8 by omega]
  have hAnd : (hi.setWidth (n + 8) <<< 8) &&& lo.setWidth (n + 8) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show (0 : BitVec (n + 8)).getLsbD k = false by simp]
    by_cases h8 : k < 8
    · have hLt : ¬(8 ≤ k) := by omega
      simp [hLt]
    · have hLo : lo.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hLo]
  have hAdd := BitVec.add_eq_or_of_and_eq_zero _ _ hAnd
  rw [hEq, ← hAdd, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  have hHi : hi.toNat < 2 ^ n := hi.isLt
  have hLo : lo.toNat < 256 := lo.isLt
  have hPowLe : 2 ^ n ≤ 2 ^ (n + 8) := Nat.pow_le_pow_right (by decide) (by omega)
  have hPowLo : 256 ≤ 2 ^ (n + 8) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hHiLt : hi.toNat < 2 ^ (n + 8) := Nat.lt_of_lt_of_le hHi hPowLe
  have hLoLt : lo.toNat < 2 ^ (n + 8) := Nat.lt_of_lt_of_le hLo hPowLo
  have hMulLt : hi.toNat * 256 < 2 ^ (n + 8) := by
    rw [Nat.pow_add, show 2 ^ 8 = 256 by decide]
    exact Nat.mul_lt_mul_of_pos_right hHi (by decide)
  have hPowSum : hi.toNat * 256 + lo.toNat < 2 ^ (n + 8) := by
    calc hi.toNat * 256 + lo.toNat < hi.toNat * 256 + 256 := Nat.add_lt_add_left hLo _
      _ = (hi.toNat + 1) * 256 := by omega
      _ ≤ 2 ^ n * 256 := Nat.mul_le_mul_right 256 hHi
      _ = 2 ^ (n + 8) := by rw [Nat.pow_add, show 2 ^ 8 = 256 by decide]
  rw [Nat.mod_eq_of_lt hHiLt, Nat.mod_eq_of_lt hLoLt,
    Nat.shiftLeft_eq, show 2 ^ 8 = 256 by decide,
    Nat.mod_eq_of_lt hMulLt, Nat.mod_eq_of_lt hPowSum]

theorem read64_toNat_eq_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    (mem.read64 (addr a)).toNat = u64At m a := by
  have hAddr : ∀ j : Nat, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hb : ∀ j : Nat, (mem.read8 (addr a + BitVec.ofNat 64 j)).toNat = (byteAt m (a + j)).toNat :=
    fun j => by rw [hAddr j, hm, byteAt, UInt8.toNat_toBitVec]
  simp only [Arm64.Memory.read64, u64At, readLE]
  rw [bv8_append_toNat, bv8_append_toNat, bv8_append_toNat, bv8_append_toNat,
    bv8_append_toNat, bv8_append_toNat, bv8_append_toNat]
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7]
  omega

theorem readLE_write64 (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    u64At (fun p => (m.write64 (addr a) v).read8 p) a = v.toNat := by
  rw [← read64_toNat_eq_u64At (m.write64 (addr a) v) _ (fun _ => rfl) a]
  have h64 : (m.write64 (addr a) v).read64 (addr a) = v := by
    simp only [Arm64.Memory.read64]
    have ha : ∀ j < 8, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j hj =>
      addr_add_nat a j (by unfold Fits at hfit; omega)
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ha 0 (by omega), read8_write64_byte m a hfit v 0 (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha 1 (by omega), read8_write64_byte m a hfit v 1 (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha 2 (by omega), read8_write64_byte m a hfit v 2 (by omega),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha 3 (by omega), read8_write64_byte m a hfit v 3 (by omega),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ha 4 (by omega), read8_write64_byte m a hfit v 4 (by omega),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ha 5 (by omega), read8_write64_byte m a hfit v 5 (by omega),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ha 6 (by omega), read8_write64_byte m a hfit v 6 (by omega),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ha 7 (by omega), read8_write64_byte m a hfit v 7 (by omega)]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    by_cases h0 : i < 8
    · simp [h0, BitVec.getLsbD_eq_getElem, hi]
    · by_cases h1 : i - 8 < 8
      · simp [h0, h1, show 8 * 1 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
      · by_cases h2 : i - 8 - 8 < 8
        · simp [h0, h1, h2, show 8 * 2 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
        · by_cases h3 : i - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, show 8 * 3 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
          · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, show 8 * 4 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
            · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, show 8 * 5 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
              · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
                · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 6 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
                · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 7 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
  rw [h64]

end Mem

end Lantern.Proofs.ARM64.Helpers
