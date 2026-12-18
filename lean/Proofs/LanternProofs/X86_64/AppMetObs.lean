import LanternProofs.X86_64.AppMetObs.Equal

namespace Lantern.X86_64.AppMetObs

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppMetObs Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.lantern_metrics_observe (linkedCode instructions)
open Lantern.Reference.MetricsObserve (limit BoundSet readable writable histogramBytes)

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

private def sample : Args := ⟨⟨.mainnet, 0x2000, 0x2100, 0x2100, 0x271d80, 0x271dd0, .default⟩,0x4ba7f0⟩
private abbrev witnessArgs := sample.plan
private def witnessBase : Val := 0x1000
private def witnessSp : Val := 0x3008
private def body := imageBytes (sample.target - (witnessBase+9))
private def inner := linkedCode sample.target sample.plan

private def witnessData : Mem := ⟨[
  (0x271d80, 0x0b),
  (0x271dd0, 0x88), (0x271dd1, 0x13),
  (0x271de0, 0x10), (0x271de1, 0x27),
  (0x271df0, 0xa8), (0x271df1, 0x61),
  (0x271e00, 0x50), (0x271e01, 0xc3),
  (0x271e10, 0xa0), (0x271e11, 0x86), (0x271e12, 0x01),
  (0x271e20, 0x90), (0x271e21, 0xd0), (0x271e22, 0x03),
  (0x271e30, 0x20), (0x271e31, 0xa1), (0x271e32, 0x07),
  (0x271e40, 0x40), (0x271e41, 0x42), (0x271e42, 0x0f),
  (0x271e50, 0xa0), (0x271e51, 0x25), (0x271e52, 0x26),
  (0x271e60, 0x40), (0x271e61, 0x4b), (0x271e62, 0x4c),
  (0x271e70, 0x80), (0x271e71, 0x96), (0x271e72, 0x98)
]⟩
private def witnessMem : Mem :=
  ⟨(mkCodeMem witnessBase body).bytes ++ (mkCodeMem sample.target inner).bytes ++ witnessData.bytes⟩

private def witnessWritable (p : Lantern.Reference.Address) : Prop :=
  Within witnessArgs.histogram histogramBytes p ∨ Within 0x2ff8 24 p

private def witnessEnvBase : Env where
  base := witnessBase
  textSize := 14
  fetch := fun _ => none
  loaded := bytesLoaded body witnessBase
  valid := True
  calleeName := fun _ => "lantern_metrics_observe"
  cpu := {
    regs :=
      let regs := (({} : Regs).set .rsp witnessSp).set .rdi (addr witnessArgs.histogram)
      (regs.set .rsi (addr witnessArgs.selector)).set .rdx (addr witnessArgs.value)
    rip := witnessBase
    flags := {}
    mem := witnessMem
    ms := none }
  authority := ⟨fun _ => True, witnessWritable, fun _ => True⟩
  bound := 24
  entryOffset := 0

private def witnessEnv := { witnessEnvBase with fetch := linkedFetch witnessEnvBase sample }

private theorem belowCanonical (p : Lantern.Reference.Address) (h : p.toNat < 2 ^ 47) :
    canonical p = true := by
  have hz : p >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
    rfl
  simp [canonical, hz]

private theorem witnessStack {p : Lantern.Reference.Address} (h : stack witnessEnv p) :
    Within 0x2ff8 24 p := by
  change (p - 0x2ff8#64).toNat < 24 at h
  rw [BitVec.toNat_sub, show (0x2ff8#64).toNat = 0x2ff8 from rfl] at h
  have := p.isLt
  change 0x2ff8 ≤ p.toNat ∧ p.toNat < 0x2ff8 + 24
  omega

private theorem witnessCodeSpan {p : Lantern.Reference.Address} (h : code witnessEnv p) :
    Within witnessBase.toNat 14 p := by
  change (p - witnessBase).toNat < 14 at h
  rw [BitVec.toNat_sub] at h
  have hb : witnessBase.toNat = 4096 := rfl
  rw [hb] at h
  have := p.isLt
  change 4096 ≤ p.toNat ∧ p.toNat < 4096 + 14
  omega

private theorem witnessReadable {p : Lantern.Reference.Address}
    (h : readable witnessMem.read witnessArgs p) :
    (0x2000 ≤ p.toNat ∧ p.toNat < 0x2070) ∨
    (0x2100 ≤ p.toNat ∧ p.toNat < 0x2108) ∨
    (2563456 ≤ p.toNat ∧ p.toNat < 2563456 + 912) := by
  unfold readable writable at h
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl h)
  · rcases h with ⟨hl, hr⟩
    exact Or.inr (Or.inr ⟨hl, Nat.lt_trans hr (by decide)⟩)
  · rcases h with ⟨hl, hr⟩
    exact Or.inr (Or.inr ⟨Nat.le_trans (by decide) hl, hr⟩)

private theorem innerSpan {p : Val} (h : innerCode sample p) :
    4958192 ≤ p.toNat ∧ p.toNat < 4958192 + 75 := by
  change (p - 4958192#64).toNat < 75 at h
  rw [BitVec.toNat_sub, show (4958192#64).toNat = 4958192 from rfl] at h
  have := p.isLt
  omega

private theorem witnessLoaded : bytesLoaded body witnessBase witnessMem := by
  unfold bytesLoaded
  decide

private theorem innerLoadedSample : bytesLoaded inner sample.target witnessMem := by
  unfold bytesLoaded
  decide

private theorem witnessLoad : Image witnessEnv sample := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨⟨none,.mainnet,none,0⟩,by decide,rfl,rfl,rfl⟩,
    ⟨by decide,by decide⟩,?_,?_,?_,by decide,innerLoadedSample,?_,fun _ _ => ⟨trivial,trivial⟩,rfl⟩
  · intro p hp
    apply belowCanonical
    rcases hp with h | h
    · change readable witnessMem.read witnessArgs p at h
      rcases witnessReadable h with hp | hp | hp <;> omega
    · have hw := witnessStack h
      change 0x2ff8 ≤ p.toNat ∧ p.toNat < 0x2ff8 + 24 at hw
      omega
  · intro p hp hw
    change Within 0x2000 112 p ∨ Within 0x2ff8 24 p at hw
    change Within 2563456 80 p ∨ Within 2563536 832 p at hp
    unfold Within at hw hp
    rcases hw with hw | hw <;> rcases hp with hp | hp <;> omega

  · intro p hi hc
    have := innerSpan hi
    have outer := witnessCodeSpan hc
    change 4096 ≤ p.toNat ∧ p.toNat < 4096 + 14 at outer
    omega
  · intro p hi
    have := innerSpan hi
    refine ⟨fun hs => ?_,fun hw => ?_⟩
    · have h := witnessStack hs
      unfold Within at h
      omega
    · change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 112 at hw
      omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨witnessEnv, witnessMem.read, sample, ?_, witnessLoad, ?_⟩
  · refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
      by decide, by unfold Fits; decide, by decide, by unfold Fits; decide, by decide,
      by unfold Fits; decide, by unfold Apart; decide, by unfold Apart; decide,
      by unfold Apart; decide, by unfold Apart; decide, by decide, ?_⟩
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro i hi
    have h : ∀ j : Fin 11,
        u64At witnessMem.read (limit witnessArgs j.val) = BoundSet.default.limits[j.val]'(by exact j.isLt) :=
      by decide
    exact h ⟨i, hi⟩
  · refine ⟨trivial, witnessLoaded, rfl, by decide, fun _ => rfl, by decide, by decide, ?_, rfl,
      by decide, by decide, by decide, ?_, ?_, fun _ _ => ⟨trivial, trivial⟩,
      fun _ hs => ⟨trivial, Or.inr (witnessStack hs)⟩, fun _ _ => trivial, fun _ hw => ⟨trivial, Or.inl hw⟩⟩
    · intro i hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | i + 3 => change i + 3 < 3 at hi; omega
    · intro p hs
      have h := witnessStack hs
      change 0x2ff8 ≤ p.toNat ∧ p.toNat < 0x2ff8 + 24 at h
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        have h' := witnessCodeSpan hc
        change 4096 ≤ p.toNat ∧ p.toNat < 4096 + 14 at h'
        omega
      · intro hr
        rcases witnessReadable hr with hp | hp | hp <;> omega
      · intro hw
        change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 112 at hw
        omega
    · intro p hw hc
      have h := witnessCodeSpan hc
      change 4096 ≤ p.toNat ∧ p.toNat < 4096 + 14 at h
      change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 112 at hw
      omega

end Lantern.X86_64.AppMetObs
