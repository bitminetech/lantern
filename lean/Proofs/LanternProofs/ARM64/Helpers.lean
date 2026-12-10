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

end Lantern.Proofs.ARM64.Helpers
