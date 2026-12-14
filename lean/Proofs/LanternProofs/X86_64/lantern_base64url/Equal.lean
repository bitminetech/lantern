import LanternProofs.X86_64.lantern_base64url.Loop

/-!
Top-level `Lantern.Contract.Spec.Equal`, `PublicTrace`, `nonVacuity`, and
register-return theorems for `lantern_base64url` on x86-64.
-/
namespace Lantern.X86_64.lantern_base64url

open X86
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.Base64Url
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.lantern_base64url

def stepBound (_ : Memory) (a : Args) : Nat :=
  stepCount a.n

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem observe_isCall_false (s : Cpu) (n : Nat) :
    ∀ x ∈ observe s (fullInstrs n), isCall x.2 = false := by
  have hmem : ∀ s' ins, (∀ i ∈ ins, isCall i = false) → ∀ x ∈ observe s' ins, isCall x.2 = false := by
    intro s' ins h
    induction ins generalizing s' with
    | nil => simp [observe]
    | cons i rest ih =>
      intro x hx
      simp only [observe, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact h i (by simp)
      · exact ih (X86.step i s') (fun j hj => h j (by simp [hj])) x hrest
  apply hmem
  have hfull : ∀ i ∈ fullInstrs n, isCall i = false := by
    have hbody : ∀ i ∈ body3Instrs, isCall i = false := by decide
    have ht0 : ∀ i ∈ tail0Instrs, isCall i = false := by decide
    have ht1 : ∀ i ∈ tail1Instrs, isCall i = false := by decide
    have ht2 : ∀ i ∈ tail2Instrs, isCall i = false := by decide
    have hloop : ∀ k i, i ∈ loopInstrs k → isCall i = false := by
      intro k
      induction k with
      | zero => simp [loopInstrs]
      | succ k ih =>
        intro i hi
        simp only [loopInstrs, List.mem_append] at hi
        rcases hi with hb | hr
        · exact hbody i hb
        · exact ih i hr
    intro i hi
    simp only [fullInstrs, List.mem_append, List.mem_cons] at hi
    rcases hi with (rfl | hl) | ht
    · rfl
    · exact hloop _ i hl
    · by_cases h0 : n % 3 = 0
      · simp only [h0, ↓reduceIte] at ht; exact ht0 i ht
      · by_cases h1 : n % 3 = 1
        · simp only [h1, ↓reduceIte] at ht; exact ht1 i ht
        · simp [h0, h1] at ht; exact ht2 i ht
  exact hfull

private theorem observe_nonempty (s : Cpu) (n : Nat) :
    observe s (fullInstrs n) ≠ [] := by
  simp [fullInstrs, observe]

theorem return_end :
    ∀ e m a f run, spec.entry m a → machine.admissible e m a →
      machine.exec e f run → f.regs.get .rdx = BitVec.ofNat 64 (a.out + encodedLen a.n) := by
  intro e m a f run hentry hadm hexec
  rcases hadm with ⟨hfix, hadm_base, hbound⟩
  have hfix' := hfix
  rcases hfix with ⟨_, _, hfetch_fn, _, _⟩
  have ⟨tr, hrun, hmap, _, _, _, hrdx, _, _, _, _, _⟩ :=
    exec_full e m a hfix' hadm_base hbound hentry
  rcases hexec with ⟨tr', hrun', hcl', _⟩
  have hrun'' : Run (fetch e.base) e.cpu tr' f := by rw [← hfetch_fn]; exact hrun'
  have ⟨_, hf⟩ := run_closes_unique hrun'' hrun hcl' (fullInstrs_closes a.n hmap)
  rw [hf, hrdx]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hentry hadm
  rcases hadm with ⟨hfix, hadm_base, hbound⟩
  have hfix' := hfix
  rcases hfix with ⟨_, _, hfetch_fn, _, _⟩
  have ⟨tr, hrun, hmap, hmem, hrip, hrsp, hrdx, hdf, hcs, hobs, hdr, hdw⟩ :=
    exec_full e m a hfix' hadm_base hbound hentry
  let f := (fullInstrs a.n).foldl (fun st i => X86.step i st) e.cpu
  have hrun_e : Run e.fetch e.cpu tr f := by rw [hfetch_fn]; exact hrun
  have hcl : closes 0 tr = true := fullInstrs_closes a.n hmap
  refine ⟨⟨f, project e f tr, tr, hrun_e, hcl, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨tr', hrun', hcl', hproj⟩
  have hrun'' : Run (fetch e.base) e.cpu tr' f' := by rw [← hfetch_fn]; exact hrun'
  have ⟨htr_eq, hf_eq⟩ := run_closes_unique hrun'' hrun hcl' hcl
  subst htr_eq; subst hf_eq
  rw [hproj]
  refine ⟨?_, ⟨hrip, hrsp, hcs, hdf⟩⟩
  refine
    { result := ?_
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := ?_
      noFailedEffects := ?_
      calls := ?_
      stack := ?_
      steps := ?_
      effects := ?_ }
  · -- 1. Reference behaviour: result
    unfold Lantern.Reference.Base64Url.spec
    dsimp only [project]
    apply holdsBytes_of_encodeRange
    intro j hj
    rw [hmem]
    have hfits_d : Fits a.out (encodeRange m a.bytes a.n).length := by
      rw [encodeRange_length]; exact hentry.2.2.2.2.1
    have hlen : j < (encodeRange m a.bytes a.n).length := by
      rw [encodeRange_length]; exact hj
    have hw := writeBytes_read_at e.cpu.mem a.out (encodeRange m a.bytes a.n) hfits_d j hlen
    apply UInt8.eq_of_toBitVec_eq
    have hbv : (byteAt (writeBytes e.cpu.mem a.out (encodeRange m a.bytes a.n)).read (a.out + j)).toBitVec =
        (writeBytes e.cpu.mem a.out (encodeRange m a.bytes a.n)).read (BitVec.ofNat 64 (a.out + j)) := by
      apply BitVec.eq_of_toNat_eq
      simp [byteAt, addr]
    rw [hbv, hw]
  · -- 3. Memory safety: writes
    intro p hp
    dsimp only [project] at hp
    rw [hmap, hdw] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    left
    unfold Lantern.Reference.Base64Url.spec Within
    dsimp only
    have hfits : Fits a.out (encodedLen a.n) := hentry.2.2.2.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
    omega
  · -- 3. Memory safety: reads
    intro p hp
    dsimp only [project] at hp
    rw [hmap, hdr] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    left
    unfold Lantern.Reference.Base64Url.spec Within
    dsimp only
    have hfits : Fits a.bytes a.n := hentry.2.2.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
    omega
  · -- 1/3. Frame: unchanged outside writable & stack
    intro p hnw _ _
    dsimp only [project]
    rw [hmem]
    have hfits_d : Fits a.out (encodeRange m a.bytes a.n).length := by
      rw [encodeRange_length]; exact hentry.2.2.2.2.1
    have hnw' : ¬Within a.out (encodeRange m a.bytes a.n).length p := by
      rw [encodeRange_length]; exact hnw
    rw [writeBytes_read_outside e.cpu.mem a.out (encodeRange m a.bytes a.n) hfits_d p hnw']
    exact hadm_base.memory p
  · -- 2. State preservation: rollback
    intro _ p hp
    cases hp
  · -- 2/7. No failed effects
    intro _; rfl
  · -- 4. Calls
    intro c hc
    dsimp only [project] at hc
    rw [hmap, calls_eq_nil e _ (observe_isCall_false e.cpu a.n)] at hc
    cases hc
  · -- 5. Stack bound
    dsimp only [project]
    rw [hmap, stackUse_eq_8 e _ (observe_nonempty e.cpu a.n) hobs]
    exact Nat.le_refl _
  · -- 5. Step bound
    dsimp only [project, stepBound]
    rw [← List.length_map (f := Prod.snd), hmap, fullInstrs_length]
    exact Nat.le_refl _
  · -- 7. Effects
    rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hentry1 hentry2 hadm1 hadm2 hpub _ hexec1 hexec2
  rcases hadm1 with ⟨hfix1, hadm1_base, hbound1⟩
  rcases hadm2 with ⟨hfix2, hadm2_base, hbound2⟩
  have hfix1' := hfix1
  have hfix2' := hfix2
  rcases hfix1 with ⟨_, _, hfetch1, _, _⟩
  rcases hfix2 with ⟨_, _, hfetch2, _, _⟩
  have ⟨tr1, hrun1, hmap1, _, _, _, _, _, _, _, hdr1, hdw1⟩ :=
    exec_full e₁ m₁ a hfix1' hadm1_base hbound1 hentry1
  have ⟨tr2, hrun2, hmap2, _, _, _, _, _, _, _, hdr2, hdw2⟩ :=
    exec_full e₂ m₂ a hfix2' hadm2_base hbound2 hentry2
  rcases hexec1 with ⟨tr1', hrun1', hcl1', rfl⟩
  rcases hexec2 with ⟨tr2', hrun2', hcl2', rfl⟩
  have hrun1'' : Run (fetch e₁.base) e₁.cpu tr1' f₁ := by rw [← hfetch1]; exact hrun1'
  have hrun2'' : Run (fetch e₂.base) e₂.cpu tr2' f₂ := by rw [← hfetch2]; exact hrun2'
  have ⟨htr1_eq, _⟩ := run_closes_unique hrun1'' hrun1 hcl1' (fullInstrs_closes a.n hmap1)
  have ⟨htr2_eq, _⟩ := run_closes_unique hrun2'' hrun2 hcl2' (fullInstrs_closes a.n hmap2)
  subst htr1_eq; subst htr2_eq
  have hpred : ∀ (e₁' e₂' : Lantern.Proofs.X86_64.Contract.Env),
      e₁'.base = e₂'.base → e₁'.textSize = e₂'.textSize →
      e₁'.bound = e₂'.bound → e₁'.cpu.regs.get .rsp = e₂'.cpu.regs.get .rsp →
      ∀ (q : Lantern.Reference.Address),
        (!decide (Lantern.Proofs.X86_64.Contract.stack e₁' q) && !decide (Lantern.Proofs.X86_64.Contract.code e₁' q)) =
        (!decide (Lantern.Proofs.X86_64.Contract.stack e₂' q) && !decide (Lantern.Proofs.X86_64.Contract.code e₂' q)) := by
    intro e₁' e₂' hb ht hbd hrsp q
    have hst : Lantern.Proofs.X86_64.Contract.stack e₁' q ↔ Lantern.Proofs.X86_64.Contract.stack e₂' q := by
      simp only [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow, hrsp, hbd]
    have hcd : Lantern.Proofs.X86_64.Contract.code e₁' q ↔ Lantern.Proofs.X86_64.Contract.code e₂' q := by
      simp only [Lantern.Proofs.X86_64.Contract.code, hb, ht]
    have hs_dec : decide (Lantern.Proofs.X86_64.Contract.stack e₁' q) =
        decide (Lantern.Proofs.X86_64.Contract.stack e₂' q) := by
      by_cases h : Lantern.Proofs.X86_64.Contract.stack e₁' q
      · simp [h, hst.mp h]
      · simp [h, mt hst.mpr h]
    have hc_dec : decide (Lantern.Proofs.X86_64.Contract.code e₁' q) =
        decide (Lantern.Proofs.X86_64.Contract.code e₂' q) := by
      by_cases h : Lantern.Proofs.X86_64.Contract.code e₁' q
      · simp [h, hcd.mp h]
      · simp [h, mt hcd.mpr h]
    rw [hs_dec, hc_dec]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project]; rw [hmap1, hmap2, hdr1, hdr2]
    congr 1; funext q; exact hpred e₁ e₂ hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1 q
  · dsimp only [project]; rw [hmap1, hmap2, hdw1, hdw2]
    congr 1; funext q; exact hpred e₁ e₂ hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1 q
  · dsimp only [project]
    rw [hmap1, hmap2, calls_eq_nil e₁ _ (observe_isCall_false e₁.cpu a.n),
      calls_eq_nil e₂ _ (observe_isCall_false e₂.cpu a.n)]
  · dsimp only [project]
    rw [← List.length_map (f := Prod.snd), ← List.length_map (f := Prod.snd), hmap1, hmap2]

private theorem canonical_of_lt_pow47 {v : Val} (h : v.toNat < 2 ^ 47) : canonical v = true := by
  unfold canonical
  have hz : v >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero]
    exact Nat.div_eq_of_lt h
  simp [hz]

private def nvBase : Val := 0x100000#64
private def nvRsp : Val := 0x400008#64

private def nvMem : Mem :=
  { bytes :=
      (nvRsp + 2#64, 0x10#8) ::
      ((List.range codeSize).map (fun j => (nvBase + BitVec.ofNat 64 j, imageByte j)) ++
       (List.range 64).map (fun k =>
         (nvBase + BitVec.ofNat 64 (rodataOff + k),
          if hk : k < 64 then
            (Lantern.Reference.Base64Url.alphabet[k]'(by
              rw [Lantern.Reference.Base64Url.alphabet_size]; exact hk)).toBitVec
          else 0#8))) }

private theorem nvMem_code : ∀ j : Fin codeSize,
    nvMem.read (nvBase + BitVec.ofNat 64 j.val) = imageByte j.val := by
  decide +kernel

private theorem nvMem_alpha : ∀ k : Fin 64,
    nvMem.read (nvBase + BitVec.ofNat 64 (rodataOff + k.val)) =
      (Lantern.Reference.Base64Url.alphabet[k.val]'(by
        rw [Lantern.Reference.Base64Url.alphabet_size]; exact k.isLt)).toBitVec := by
  decide +kernel

private theorem nvMem_ret : nvMem.readSize .q nvRsp = 0x100000#64 := by
  decide +kernel

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x200000, 0, 0x300000⟩
  let m : Memory := fun p => (nvMem.read p).toNat
  let regs0 : Regs :=
    { rsp := nvRsp
      rdi := BitVec.ofNat 64 a.bytes
      rsi := BitVec.ofNat 64 a.n
      rdx := BitVec.ofNat 64 a.out }
  let cpu0 : Cpu := { regs := regs0, rip := nvBase, mem := nvMem }
  let e : Lantern.Proofs.X86_64.Contract.Env :=
    { base := nvBase
      textSize := textSize
      fetch := fetch nvBase
      loaded := loaded nvBase
      valid := validBase nvBase
      calleeName := fun _ => ""
      cpu := cpu0
      authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
      bound := 8
      entryOffset := 0 }
  have hentry : spec.entry m a := by
    simp only [spec, a, encodedLen, Fits, Apart]
    decide
  have hloaded : loaded nvBase nvMem :=
    ⟨fun j hj => nvMem_code ⟨j, hj⟩, fun k hk => nvMem_alpha ⟨k, hk⟩⟩
  refine ⟨e, m, a, hentry, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  refine
    { valid := ?_
      loaded := hloaded
      live := rfl
      pc := rfl
      memory := ?_
      argCount := by decide
      argFit := by simp only [argsList, a]; decide
      argValues := ?_
      direction := rfl
      aligned := by decide
      stackFits := by decide
      returnCanonical := by dsimp only [e, cpu0, regs0, Regs.get]; rw [nvMem_ret]; decide
      stackApart := ?_
      dataApart := ?_
      codePerm := by intro _ _; trivial
      stackPerm := by intro _ _; trivial
      readPerm := by intro _ _; trivial
      writePerm := by intro _ _; trivial }
  · refine ⟨by decide, ?_⟩
    intro off hoff
    apply canonical_of_lt_pow47
    rw [BitVec.toNat_add]
    simp only [nvBase, BitVec.toNat_ofNat]
    have : textSize = 256 := rfl
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · intro p
    dsimp only [e, cpu0, m]
    apply BitVec.eq_of_toNat_eq
    simp
  · intro i hi
    simp only [argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [e, sysvArgRegs, argsList, cpu0, regs0, Regs.get]
  · intro p hp
    unfold Lantern.Proofs.X86_64.Contract.stack Lantern.Proofs.X86_64.Contract.stackLow at hp
    dsimp only [e, cpu0] at hp
    have hlow : regs0.get .rsp + 8 - BitVec.ofNat 64 8 = nvRsp := by
      have hrsp : regs0.get .rsp = nvRsp := rfl
      rw [hrsp, show (8 : Val) = 8#64 from rfl, BitVec.add_sub_cancel]
    rw [hlow] at hp
    have hp_range : 0x400008 ≤ p.toNat ∧ p.toNat < 0x400010 := by
      have hlt : (p - nvRsp).toNat < 8 := hp
      rw [BitVec.toNat_sub] at hlt
      simp only [nvRsp, BitVec.toNat_ofNat] at hlt
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro hcd
      unfold Lantern.Proofs.X86_64.Contract.code at hcd
      dsimp only [e] at hcd
      rw [BitVec.toNat_sub] at hcd
      simp only [nvBase, BitVec.toNat_ofNat] at hcd
      have : textSize = 256 := rfl
      omega
    · unfold Lantern.Reference.Base64Url.spec Within a; dsimp only; omega
    · unfold Lantern.Reference.Base64Url.spec Within a encodedLen; dsimp only; omega
  · intro p hwp _
    unfold Lantern.Reference.Base64Url.spec Within a encodedLen at hwp
    dsimp only at hwp
    omega

end Lantern.X86_64.lantern_base64url
