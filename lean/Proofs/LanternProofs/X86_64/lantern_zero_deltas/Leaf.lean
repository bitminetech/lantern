import LanternProofs.X86_64.lantern_zero_deltas.Call

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev leafMem (e : Env) (m : Memory) (a : Args) : Memory :=
  (enteredMem e m a).read

def leafArgs (e : Env) (a : Args) : Zero.Args :=
  ⟨(frameSP e).toNat, (addr (a.list + 24)).toNat⟩

def leafEnv (e : Env) (m : Memory) (a : Args) (c : Val) : Env where
  base := c
  textSize := zBytes.size
  fetch := fetchAt zBytes zInstrAt c
  loaded := bytesLoaded zBytes c
  valid := True
  calleeName := e.calleeName
  cpu := entered e m a c
  authority := e.authority
  bound := 8
  entryOffset := 0

theorem frameAddresses (e : Env) (m : Memory) (a : Args) {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    (frameSP e).toNat = (sp e).toNat - 8 ∧ (callSP e).toNat = (sp e).toNat - 16 ∧
    16 ≤ (sp e).toNat ∧ (sp e).toNat + 8 ≤ 2 ^ 64 := by
  obtain ⟨hl, hh⟩ := ha.stackFits
  rw [hm.bound] at hl
  have h16 : 16 ≤ (sp e).toNat := by change 24 ≤ (sp e).toNat + 8 at hl; omega
  refine ⟨?_, ?_, h16, hh⟩
  · apply BitVec.toNat_sub_of_le
    exact BitVec.le_def.mpr (by change 8 ≤ (sp e).toNat; omega)
  · apply BitVec.toNat_sub_of_le
    exact BitVec.le_def.mpr h16

theorem frameWord (e : Env) (m : Memory) (a : Args) {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) :
    Zero.count (leafMem e m a) (leafArgs e a) = 8 * count m a := by
  obtain ⟨hf, hc, hl, hh⟩ := frameAddresses e m a hm ha
  have hd : (frameSP e).toNat + 8 ≤ 2 ^ 64 := by rw [hf]; omega
  have hbefore : (callSP e).toNat + 8 = (frameSP e).toNat := by rw [hf, hc]; omega
  change readLE (enteredMem e m a).read (frameSP e).toNat 8 = _
  calc
    _ = readLE (stagedMem e m a).read (frameSP e).toNat 8 := by
      apply AllZero.readLE_agree
      intro i hi
      have hp : ¬Within (callSP e).toNat 8 (addr ((frameSP e).toNat + i)) := by
        unfold Within
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      unfold enteredMem
      have hbase : addr (callSP e).toNat = callSP e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [← hbase]
      exact writeSize_q_unchanged _ _ _ (by unfold Fits; omega) _ hp
    _ = 8 * count m a := by
      let n := (frameSP e).toNat
      have hbase : addr n = frameSP e := by dsimp only [n]; simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hm : stagedMem e m a = (lengthMem e m a).writeN (addr n) (addr (8 * count m a)) 8 := by
        rw [hbase]; rfl
      change readLE (stagedMem e m a).read n 8 = _
      rw [hm, readLE_write8 _ _ _ hd, addr, BitVec.toNat_ofNat]
      have hb := required_fits hn
      unfold required at hb
      exact Nat.mod_eq_of_lt (by omega)

theorem returnWord (e : Env) (m : Memory) (a : Args) {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    (enteredMem e m a).readSize .q (callSP e) = e.base + 67 := by
  obtain ⟨_, hc, _, hh⟩ := frameAddresses e m a hm ha
  let n := (callSP e).toNat
  have hd : n + 8 ≤ 2 ^ 64 := by change (callSP e).toNat + 8 ≤ 2 ^ 64; rw [hc]; omega
  have hv : addr n = callSP e := by dsimp only [n]; simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr := readSize_q_u64At (enteredMem e m a) (enteredMem e m a).read n (fun _ => rfl) hd
  rw [hv] at hr
  apply BitVec.eq_of_toNat_eq
  rw [hr]
  change readLE (enteredMem e m a).read n 8 = _
  have hm : enteredMem e m a = (stagedMem e m a).writeN (addr n) (e.base + 67) 8 := by
    rw [hv]; rfl
  rw [hm, readLE_write8 _ _ _ hd]

theorem stageDstWritable {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (hcap : required m a ≤ a.extent) {p : Val}
    (hp : Within (leafArgs e a).dst (8 * count m a) p) :
    writable m a p ∧ initialized m a p := by
  have hf := he.listFits
  unfold Fits at hf
  by_cases hn : count m a = 0
  · simp [Within, hn] at hp
    omega
  · have hd : a.list + 24 < 2 ^ 64 := by unfold required at hcap; omega
    unfold Within at hp
    change (addr (a.list + 24)).toNat ≤ p.toNat ∧
      p.toNat < (addr (a.list + 24)).toNat + 8 * count m a at hp
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] at hp
    unfold writable initialized Within required at *
    omega

theorem withinToStack {e : Env} {c : Val} (hm : Match e c) {p : Val} {i : Nat}
    (hi : i = 0 ∨ i = 8)
    (hn : (callSP e + addr i).toNat + 8 ≤ 2 ^ 64)
    (hp : Within (callSP e + addr i).toNat 8 p) :
    stack e p := by
  let b := callSP e + addr i
  let j := p.toNat - b.toNat
  change b.toNat + 8 ≤ 2 ^ 64 at hn
  have hp' : b.toNat ≤ p.toNat ∧ p.toNat < b.toNat + 8 := hp
  have hj : j < 8 := by change p.toNat - b.toNat < 8; omega
  have hnat : (addr j).toNat = j := by
    change j % (2 ^ 64) = j
    exact Nat.mod_eq_of_lt (by omega)
  have hdecode : p = b + addr j := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, hnat, Nat.mod_eq_of_lt (by omega : b.toNat + j < 2 ^ 64)]
    change p.toNat = b.toNat + (p.toNat - b.toNat)
    omega
  rw [hdecode]
  exact stackAt hm i j (by omega)

theorem frameAndReturnApart (e : Env) (m : Memory) (a : Args) {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    Apart (callSP e).toNat 8 (frameSP e).toNat 8 := by
  obtain ⟨hf, hc, hl, _⟩ := frameAddresses e m a hm ha
  left
  rw [hf, hc]
  omega

theorem leavesEntry (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent) :
    Zero.Entry (leafMem e m a) (leafArgs e a) := by
  obtain ⟨hf, hc, hl, hh⟩ := frameAddresses e m a hm ha
  have hword := frameWord e m a hm ha hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (frameSP e).toNat % 8 = 0
    rw [hf]
    have ha := ha.aligned
    change (sp e).toNat % 16 = 8 at ha
    omega
  · change (frameSP e).toNat + 8 ≤ 2 ^ 64
    rw [hf]
    omega
  · exact (addr (a.list + 24)).isLt
  · change (addr (a.list + 24)).toNat % 8 = 0
    rw [addr, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    have := he.listAligned
    omega
  · rw [hword]
    by_cases hz : count m a = 0
    · rw [hz]; change (addr (a.list + 24)).toNat + 8 * 0 ≤ 2 ^ 64
      simpa only [Nat.mul_zero, Nat.add_zero] using Nat.le_of_lt (addr (a.list + 24)).isLt
    · have hf := he.listFits
      unfold Fits required at *
      have hd : a.list + 24 < 2 ^ 64 := by omega
      change (addr (a.list + 24)).toNat + 8 * count m a ≤ 2 ^ 64
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
      omega
  · rw [hword]
    by_cases hn0 : count m a = 0
    · exact .inl (by simp [hn0])
    right
    apply Classical.byContradiction
    intro hdis
    let q := max (leafArgs e a).dst (frameSP e).toNat
    have hq : q < 2 ^ 64 := by
      have := (addr (a.list + 24)).isLt
      have := (frameSP e).isLt
      change max (addr (a.list + 24)).toNat (frameSP e).toNat < 2 ^ 64
      omega
    have hleft : (leafArgs e a).dst ≤ q := Nat.le_max_left _ _
    have hright : (frameSP e).toNat ≤ q := Nat.le_max_right _ _
    change ¬((leafArgs e a).dst + 8 * count m a ≤ (frameSP e).toNat ∨
      (frameSP e).toNat + 8 ≤ (leafArgs e a).dst) at hdis
    have hw : q < (leafArgs e a).dst + 8 * count m a :=
      Nat.max_lt.mpr ⟨by omega, by omega⟩
    have hr : q < (frameSP e).toNat + 8 :=
      Nat.max_lt.mpr ⟨by omega, by omega⟩
    have hq1 : Within (leafArgs e a).dst (8 * count m a) (addr q) := by
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
      exact ⟨hleft, hw⟩
    have hq2 : Within (frameSP e).toNat 8 (addr q) := by
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
      exact ⟨hright, hr⟩
    have heq : callSP e + addr 8 = frameSP e := by
      dsimp only [callSP, frameSP, addr]
      bv_omega
    have hstk := withinToStack hm (.inr rfl) (by rw [heq, hf]; omega) (heq ▸ hq2)
    exact (ha.stackApart _ hstk).2.2 (stageDstWritable he hcap hq1).1

end Lantern.Proofs.X86_64.lantern_zero_deltas
