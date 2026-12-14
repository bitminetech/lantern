import LanternProofs.X86_64.lantern_metrics_observe.Equal

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false

/- The addresses and table bytes of the Linux x86-64 mainnet scalar executable.
   The bound tables share a read-only mapping. A zero byte is implicit in Mem. -/
private def witnessArgs : Args := ⟨.mainnet, 0x2000, 0x2100, 0x2100, 0x271d80, 0x271dd0, .default⟩
private def witnessBase : Val := 0x4ba7f0
private def witnessSp : Val := 0x3008
private def witnessResume : Val := 0x485112
private def witnessCode : Mem := mkCodeMem witnessBase (linkedCode witnessBase witnessArgs)

private def witnessData : Mem := ⟨[
  (0x271d80, 0x0b), (0x271d90, 0x0a), (0x271d98, 0x0b), (0x271da0, 0x09),
  (0x271da8, 0x15), (0x271db0, 0x0b), (0x271db4, 0x01), (0x271db8, 0x1e),
  (0x271dc0, 0x0b), (0x271dc8, 0x29), (0x271dd0, 0x88), (0x271dd1, 0x13),
  (0x271dd8, 0x7b), (0x271dd9, 0x29), (0x271ddc, 0x05), (0x271de0, 0x10),
  (0x271de1, 0x27), (0x271de8, 0x80), (0x271de9, 0x29), (0x271dec, 0x04),
  (0x271df0, 0xa8), (0x271df1, 0x61), (0x271df8, 0x84), (0x271df9, 0x29),
  (0x271dfc, 0x05), (0x271e00, 0x50), (0x271e01, 0xc3), (0x271e08, 0x89),
  (0x271e09, 0x29), (0x271e0c, 0x04), (0x271e10, 0xa0), (0x271e11, 0x86),
  (0x271e12, 0x01), (0x271e18, 0x8d), (0x271e19, 0x29), (0x271e1c, 0x03),
  (0x271e20, 0x90), (0x271e21, 0xd0), (0x271e22, 0x03), (0x271e28, 0x90),
  (0x271e29, 0x29), (0x271e2c, 0x04), (0x271e30, 0x20), (0x271e31, 0xa1),
  (0x271e32, 0x07), (0x271e38, 0x94), (0x271e39, 0x29), (0x271e3c, 0x03),
  (0x271e40, 0x40), (0x271e41, 0x42), (0x271e42, 0x0f), (0x271e48, 0x97),
  (0x271e49, 0x29), (0x271e4c, 0x01), (0x271e50, 0xa0), (0x271e51, 0x25),
  (0x271e52, 0x26), (0x271e58, 0x98), (0x271e59, 0x29), (0x271e5c, 0x03),
  (0x271e60, 0x40), (0x271e61, 0x4b), (0x271e62, 0x4c), (0x271e68, 0x9b),
  (0x271e69, 0x29), (0x271e6c, 0x01), (0x271e70, 0x80), (0x271e71, 0x96),
  (0x271e72, 0x98), (0x271e78, 0x9c), (0x271e79, 0x29), (0x271e7c, 0x02),
  (0x271e80, 0xd0), (0x271e81, 0x07), (0x271e88, 0x9e), (0x271e89, 0x29),
  (0x271e8c, 0x05), (0x271e90, 0xa0), (0x271e91, 0x0f), (0x271e98, 0xa3),
  (0x271e99, 0x29), (0x271e9c, 0x05), (0x271ea0, 0x40), (0x271ea1, 0x1f),
  (0x271ea8, 0xa8), (0x271ea9, 0x29), (0x271eac, 0x05), (0x271eb0, 0x80),
  (0x271eb1, 0x3e), (0x271eb8, 0xad), (0x271eb9, 0x29), (0x271ebc, 0x05),
  (0x271ec1, 0x7d), (0x271ec8, 0xb2), (0x271ec9, 0x29), (0x271ecc, 0x05),
  (0x271ed1, 0xfa), (0x271ed8, 0xb7), (0x271ed9, 0x29), (0x271edc, 0x05),
  (0x271ee1, 0xf4), (0x271ee2, 0x01), (0x271ee8, 0xbc), (0x271ee9, 0x29),
  (0x271eec, 0x05), (0x271ef1, 0xe8), (0x271ef2, 0x03), (0x271ef8, 0xc1),
  (0x271ef9, 0x29), (0x271efc, 0x05), (0x271f01, 0xd0), (0x271f02, 0x07),
  (0x271f08, 0xc6), (0x271f09, 0x29), (0x271f0c, 0x05), (0x271f11, 0xa0),
  (0x271f12, 0x0f), (0x271f18, 0xcb), (0x271f19, 0x29), (0x271f1c, 0x05),
  (0x271f20, 0x20), (0x271f21, 0xa1), (0x271f22, 0x07), (0x271f28, 0x94),
  (0x271f29, 0x29), (0x271f2c, 0x03), (0x271f30, 0x40), (0x271f31, 0x42),
  (0x271f32, 0x0f), (0x271f38, 0x97), (0x271f39, 0x29), (0x271f3c, 0x01),
  (0x271f40, 0x80), (0x271f41, 0x84), (0x271f42, 0x1e), (0x271f48, 0xd0),
  (0x271f49, 0x29), (0x271f4c, 0x01), (0x271f50, 0xc0), (0x271f51, 0xc6),
  (0x271f52, 0x2d), (0x271f58, 0xd1), (0x271f59, 0x29), (0x271f5c, 0x01),
  (0x271f61, 0x09), (0x271f62, 0x3d), (0x271f68, 0xd2), (0x271f69, 0x29),
  (0x271f6c, 0x01), (0x271f70, 0x80), (0x271f71, 0x8d), (0x271f72, 0x5b),
  (0x271f78, 0xd3), (0x271f79, 0x29), (0x271f7c, 0x01), (0x271f81, 0x12),
  (0x271f82, 0x7a), (0x271f88, 0xd4), (0x271f89, 0x29), (0x271f8c, 0x01),
  (0x271f91, 0x1b), (0x271f92, 0xb7), (0x271f98, 0xd5), (0x271f99, 0x29),
  (0x271f9c, 0x02), (0x271fa1, 0x36), (0x271fa2, 0x6e), (0x271fa3, 0x01),
  (0x271fa8, 0xd7), (0x271fa9, 0x29), (0x271fac, 0x02), (0x271fb8, 0xd9),
  (0x271fb9, 0x29), (0x271fbc, 0x08), (0x271fc0, 0x01), (0x271fc8, 0xe1),
  (0x271fc9, 0x29), (0x271fcc, 0x08), (0x271fd0, 0x02), (0x271fd8, 0xe9),
  (0x271fd9, 0x29), (0x271fdc, 0x08), (0x271fe0, 0x03), (0x271fe8, 0xf1),
  (0x271fe9, 0x29), (0x271fec, 0x08), (0x271ff0, 0x04), (0x271ff8, 0xf9),
  (0x271ff9, 0x29), (0x271ffc, 0x08), (0x272000, 0x05), (0x272008, 0x01),
  (0x272009, 0x2a), (0x27200c, 0x05), (0x272010, 0x06), (0x272018, 0xa3),
  (0x272019, 0x29), (0x27201c, 0x05), (0x272020, 0x07), (0x272028, 0xad),
  (0x272029, 0x29), (0x27202c, 0x05), (0x272030, 0x08), (0x272038, 0xb7),
  (0x272039, 0x29), (0x27203c, 0x05), (0x272040, 0x09), (0x272048, 0xc1),
  (0x272049, 0x29), (0x27204c, 0x05), (0x272050, 0x0a), (0x272058, 0x97),
  (0x272059, 0x29), (0x27205c, 0x01), (0x272060, 0x0a), (0x272068, 0x06),
  (0x272069, 0x2a), (0x27206c, 0x07), (0x272070, 0x64), (0x272078, 0x0d),
  (0x272079, 0x2a), (0x27207c, 0x06), (0x272080, 0xf4), (0x272081, 0x01),
  (0x272088, 0x13), (0x272089, 0x2a), (0x27208c, 0x06), (0x272090, 0xe8),
  (0x272091, 0x03), (0x272098, 0x01), (0x272099, 0x2a), (0x27209c, 0x05),
  (0x2720a0, 0x88), (0x2720a1, 0x13), (0x2720a8, 0x7b), (0x2720a9, 0x29),
  (0x2720ac, 0x05), (0x2720b0, 0x10), (0x2720b1, 0x27), (0x2720b8, 0x80),
  (0x2720b9, 0x29), (0x2720bc, 0x04), (0x2720c0, 0x50), (0x2720c1, 0xc3),
  (0x2720c8, 0x89), (0x2720c9, 0x29), (0x2720cc, 0x04), (0x2720d0, 0xa0),
  (0x2720d1, 0x86), (0x2720d2, 0x01), (0x2720d8, 0x8d), (0x2720d9, 0x29),
  (0x2720dc, 0x03), (0x2720e0, 0x20), (0x2720e1, 0xa1), (0x2720e2, 0x07),
  (0x2720e8, 0x94), (0x2720e9, 0x29), (0x2720ec, 0x03), (0x2720f0, 0x40),
  (0x2720f1, 0x42), (0x2720f2, 0x0f), (0x2720f8, 0x97), (0x2720f9, 0x29),
  (0x2720fc, 0x01), (0x272100, 0x40), (0x272101, 0x4b), (0x272102, 0x4c),
  (0x272108, 0x9b), (0x272109, 0x29), (0x27210c, 0x01), (0x3008, 0x12),
  (0x3009, 0x51), (0x300a, 0x48)
]⟩

private def witnessMem : Mem := ⟨witnessCode.bytes ++ witnessData.bytes⟩

private def witnessWritable (p : Lantern.Reference.Address) : Prop :=
  Within witnessArgs.histogram histogramBytes p ∨ Within 0x3008 8 p

private def witnessEnv : Env where
  base := witnessBase
  textSize := fetchBytes
  fetch := fetchAt (linkedCode witnessBase witnessArgs) (instructions witnessBase witnessArgs) witnessBase
  loaded := bytesLoaded (linkedCode witnessBase witnessArgs) witnessBase
  valid := True
  calleeName := fun _ => ""
  cpu := {
    regs :=
      let regs := (({} : Regs).set .rsp witnessSp).set .rdi (addr witnessArgs.histogram)
      (regs.set .rsi (addr witnessArgs.selector)).set .rdx (addr witnessArgs.value)
    rip := witnessBase
    flags := {}
    mem := witnessMem
    ms := none }
  authority := ⟨fun _ => True, witnessWritable, fun _ => True⟩
  bound := 8
  entryOffset := 0

private theorem belowCanonical (p : Lantern.Reference.Address) (h : p.toNat < 2 ^ 47) :
    canonical p = true := by
  have hz : p >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
    rfl
  simp [canonical, hz]

private theorem witnessStack {p : Lantern.Reference.Address} (h : stack witnessEnv p) :
    Within 0x3008 8 p := by
  change (p - 0x3008#64).toNat < 8 at h
  rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at h
  have := p.isLt
  change 0x3008 ≤ p.toNat ∧ p.toNat < 0x3008 + 8
  omega

private theorem witnessCodeSpan {p : Lantern.Reference.Address} (h : code witnessEnv p) :
    Within witnessBase.toNat fetchBytes p := by
  change (p - witnessBase).toNat < 75 at h
  rw [BitVec.toNat_sub] at h
  have hb : witnessBase.toNat = 4958192 := rfl
  rw [hb] at h
  have := p.isLt
  change 4958192 ≤ p.toNat ∧ p.toNat < 4958192 + 75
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

private theorem witnessLoad : Match witnessEnv witnessArgs := by
  refine ⟨⟨⟨none, .mainnet, none, 0⟩, by decide, rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_,
    rfl, rfl, ?_, ?_⟩
  · exact ⟨by decide, by decide⟩
  · intro p hp
    apply belowCanonical
    rcases hp with h | h
    · change readable witnessMem.read witnessArgs p at h
      rcases witnessReadable h with hp | hp | hp <;> omega
    · have hw := witnessStack h
      change 0x3008 ≤ p.toNat ∧ p.toNat < 0x3008 + 8 at hw
      omega
  · intro p hp hw
    change Within 0x2000 112 p ∨ Within 0x3008 8 p at hw
    change Within 2563456 80 p ∨ Within 2563536 832 p at hp
    unfold Within at hw hp
    rcases hw with hw | hw <;> rcases hp with hp | hp <;> omega

private theorem readAppendLeft (p : Lantern.Reference.Address) (code data : Mem)
    (h : ∃ x, (p, x) ∈ code.bytes) : (Mem.mk (code.bytes ++ data.bytes)).read p = code.read p := by
  unfold Mem.read
  rw [List.find?_append]
  cases hw : code.bytes.find? (fun b => b.1 == p) with
  | some a => rfl
  | none =>
    obtain ⟨x, hx⟩ := h
    have hn := List.find?_eq_none.mp hw (p, x) hx
    simp at hn

private theorem witnessLoaded : bytesLoaded (linkedCode witnessBase witnessArgs) witnessBase witnessMem := by
  apply loaded_of_same witnessLoad (mkCodeMem_bytesLoaded _ _ (by decide) (by decide))
  intro p hp
  apply readAppendLeft p witnessCode witnessData
  have hp' := witnessCodeSpan hp
  have hpos : p = witnessBase + addr (p.toNat - witnessBase.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, addr_exact (by
      have ht := p.isLt
      omega), Nat.add_sub_of_le hp'.1, Nat.mod_eq_of_lt p.isLt]
  have hi : p.toNat - witnessBase.toNat < (linkedCode witnessBase witnessArgs).size := by
    rw [linkedCode_size]
    unfold Within at hp'
    omega
  let i : Fin (linkedCode witnessBase witnessArgs).size := ⟨p.toNat - witnessBase.toNat, hi⟩
  let b := BitVec.ofNat 8 (linkedCode witnessBase witnessArgs)[i.val].toNat
  refine ⟨b, ?_⟩
  unfold witnessCode mkCodeMem
  apply List.mem_map.mpr
  exact ⟨i, List.mem_finRange i, congrArg (fun q => (q, b)) hpos.symm⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨witnessEnv, witnessMem.read, witnessArgs, ?_, witnessLoad, ?_⟩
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
      change 0x3008 ≤ p.toNat ∧ p.toNat < 0x3008 + 8 at h
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        have h' := witnessCodeSpan hc
        change 4958192 ≤ p.toNat ∧ p.toNat < 4958192 + 75 at h'
        omega
      · intro hr
        rcases witnessReadable hr with hp | hp | hp <;> omega
      · intro hw
        change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 112 at hw
        omega
    · intro p hw hc
      have h := witnessCodeSpan hc
      change 4958192 ≤ p.toNat ∧ p.toNat < 4958192 + 75 at h
      change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 112 at hw
      omega

end Lantern.Proofs.X86_64.lantern_metrics_observe
