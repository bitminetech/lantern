import LanternModels.X86_64.lantern_get_seedImage
import LanternProofs.X86_64.lantern_get_randao_mix.Equal
import LanternProofs.X86_64.lantern_sha256_short.Equal

/-! The seed caller and its scalar callees at the addresses reached by the linked CALLs. -/
namespace Lantern.Proofs.X86_64.lantern_get_seed

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_seed
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.CryptoCall

structure SeedEnv extends Env where
  shortOffset : Nat

instance : Coe SeedEnv Env := ⟨SeedEnv.toEnv⟩

def caller (e : SeedEnv) : Val := e.base + BitVec.ofNat 64 e.entryOffset
def mix (e : SeedEnv) : Val := e.base
def short (e : SeedEnv) : Val := e.base + BitVec.ofNat 64 e.shortOffset
def crypto (e : SeedEnv) : Val := e.base + BitVec.ofNat 64 (e.textSize - 1200)

def dispMix (e : SeedEnv) : Val := mix e - (caller e + 0x3d#64)
def dispSha (e : SeedEnv) : Val := short e - (caller e + 0x5a#64)
def dispCrypto (e : SeedEnv) : Val := crypto e - (short e + 59#64)

/-- Sign extension describes the value used by the instruction, including backward calls. -/
def SignedRel32 (d : Val) : Prop := d = (d.setWidth 32).signExtend 64

theorem mixTarget (e : SeedEnv) : caller e + 0x3d#64 + dispMix e = mix e := by
  unfold dispMix
  bv_omega

theorem shortTarget (e : SeedEnv) : caller e + 0x5a#64 + dispSha e = short e := by
  unfold dispSha
  bv_omega

theorem cryptoTarget (e : SeedEnv) : short e + 59#64 + dispCrypto e = crypto e := by
  unfold dispCrypto
  bv_omega

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

theorem presetBytes_size (p : Preset) : (presetBytes p).size = 105 := by
  cases p <;> decide

abbrev mixBytes (p : Preset) : ByteArray := Lantern.X86_64.lantern_get_randao_mix.presetBytes p
abbrev mixInstrAt (p : Preset) := Lantern.X86_64.lantern_get_randao_mix.instrAt p
abbrev shaShortBytes := Lantern.Proofs.X86_64.lantern_sha256_short.linkedBytes
abbrev shaShortInstrAt := Lantern.Proofs.X86_64.lantern_sha256_short.instrAt

theorem mixBytes_size (p : Preset) :
    (mixBytes p).size = match p with | .mainnet => 43 | .minimal => 40 := by
  cases p <;> decide

theorem shaShortLinkedBytes_size (disp : Val) : (shaShortBytes disp).size = 69 := by
  exact Array.size_ofFn

theorem shaImage_size : Crypto.X86_64.image.size = 1200 := by decide +kernel
attribute [local irreducible] Crypto.X86_64.image

abbrev i00 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 72#64), 4⟩
abbrev i04 : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rsi }), 3⟩
def i07 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r8 false)
    (.imm (BitVec.ofNat 64 (Lantern.Reference.GetRandaoMix.epochsPerHistoricalVector p))), 7⟩
abbrev i0e : Instr := ⟨.bin .add .q (.reg .r8 false) (.reg .rax false), 3⟩
abbrev i11 : Instr := ⟨.jcc .b 0x4c#64, 2⟩
abbrev iSubtract : Instr := ⟨.bin .sub .q (.reg .r8 false) (.imm 2#64), 4⟩
abbrev i13 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 0x30#64 }) (.reg .r8 false), 5⟩
abbrev i18 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 0x38#64 }) (.reg .rcx false), 5⟩
abbrev i1d : Instr := ⟨.mov .d (.reg .r9 false) (.mem { base := some .rdx }), 3⟩
abbrev i20 : Instr := ⟨.mov .d (.mem { base := some .rsp, disp := 4#64 }) (.reg .r9 false), 5⟩
abbrev i24 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rax false), 5⟩
abbrev i29 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 0x30#64 }, 5⟩
abbrev i2e : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 0x10#64 }, 5⟩
def i33 (d1 : Val) : Instr := ⟨.call (.rel d1), 5⟩
abbrev i38 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 4#64 }, 5⟩
abbrev iLengthStore : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 0x30#64 }) (.imm 44#64), 9⟩
abbrev i3b : Instr := i29
abbrev i40 : Instr := ⟨.mov .q (.reg .rdx false) (.mem { base := some .rsp, disp := 0x38#64 }), 5⟩
def i45 (d2 : Val) : Instr := ⟨.call (.rel d2), 5⟩
abbrev i4a : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 72#64), 4⟩
abbrev i4e : Instr := ⟨.ret, 1⟩
abbrev i4f : Instr := ⟨.mov .d (.reg .rax false) (.imm 4#64), 5⟩
abbrev i54 : Instr := i4a
abbrev i58 : Instr := i4e

def instrAt (p : Preset) (d1 d2 : Val) : Nat → Option Instr
  | 0x00 => some i00
  | 0x04 => some i04
  | 0x07 => some (i07 p)
  | 0x0e => some i0e
  | 0x11 => some i11
  | 0x13 => some iSubtract
  | 0x17 => some i13
  | 0x1c => some i18
  | 0x21 => some i1d
  | 0x24 => some i20
  | 0x29 => some i24
  | 0x2e => some i29
  | 0x33 => some i2e
  | 0x38 => some (i33 d1)
  | 0x3d => some i38
  | 0x42 => some iLengthStore
  | 0x4b => some i3b
  | 0x50 => some i40
  | 0x55 => some (i45 d2)
  | 0x5a => some i4a
  | 0x5e => some i4e
  | 0x5f => some i4f
  | 0x64 => some i54
  | 0x68 => some i58
  | _    => none

def linkedBytes (p : Preset) (d1 d2 : Val) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 105) fun k : Fin 105 =>
    if 0x39 ≤ k.val ∧ k.val < 0x3d then UInt8.ofNat (d1.toNat >>> (8 * (k.val - 0x39)))
    else if 0x56 ≤ k.val ∧ k.val < 0x5a then UInt8.ofNat (d2.toNat >>> (8 * (k.val - 0x56)))
    else (presetBytes p)[k.val]!)

theorem linkedBytes_size (p : Preset) (d1 d2 : Val) :
    (linkedBytes p d1 d2).size = 105 := Array.size_ofFn

def shortFetch (e : SeedEnv) : Cpu → Option Instr :=
  fetchWithSha (fetchAt (shaShortBytes (dispCrypto e)) (shaShortInstrAt (dispCrypto e)) (short e)) (crypto e)

def combinedFetch (e : SeedEnv) (p : Preset) (s : Cpu) : Option Instr :=
  match shortFetch e s with
  | some i => some i
  | none =>
    match fetchAt (mixBytes p) (mixInstrAt p) (mix e) s with
    | some i => some i
    | none => fetchAt (linkedBytes p (dispMix e) (dispSha e))
        (instrAt p (dispMix e) (dispSha e)) (caller e) s

structure Layout (e : SeedEnv) : Prop where
  fits : e.base.toNat + e.textSize ≤ 2^64
  mixBeforeShort : 43 ≤ e.shortOffset
  shortBeforeSeed : e.shortOffset + 69 ≤ e.entryOffset
  seedBeforeCrypto : e.entryOffset + 105 + 1200 ≤ e.textSize
  mixRel32 : SignedRel32 (dispMix e)
  shortRel32 : SignedRel32 (dispSha e)
  cryptoRel32 : SignedRel32 (dispCrypto e)

structure HasCalleePreset (e : SeedEnv) (p : Preset) : Prop where
  layout : Layout e
  valid : e.valid = True
  mixCanonical : canonical (mix e) = true
  shortCanonical : canonical (short e) = true
  cryptoCanonical : canonical (crypto e) = true
  cryptoCanonicalSpan : ∀ q, (Crypto.X86_64.imageRegion (crypto e)).Contains q → canonical q = true
  mixName : e.calleeName (mix e) = "lantern_get_randao_mix"
  shortName : e.calleeName (short e) = "lantern_sha256_short"
  cryptoName : e.calleeName (crypto e) = "crypto_sha256"
  fetchEq : e.fetch = combinedFetch e p
  loadedEq : e.loaded = (fun mem =>
    bytesLoaded (linkedBytes p (dispMix e) (dispSha e)) (caller e) mem ∧
    bytesLoaded (mixBytes p) (mix e) mem ∧
    bytesLoaded (shaShortBytes (dispCrypto e)) (short e) mem ∧
    Crypto.X86_64.ImageLoaded (crypto e) mem)

theorem Layout.callerNat {e : SeedEnv} (h : Layout e) :
    (caller e).toNat = e.base.toNat + e.entryOffset := by
  have := h.fits
  have := h.seedBeforeCrypto
  unfold caller
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem Layout.shortNat {e : SeedEnv} (h : Layout e) :
    (short e).toNat = e.base.toNat + e.shortOffset := by
  have := h.fits
  have := h.seedBeforeCrypto
  have := h.shortBeforeSeed
  unfold short
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem Layout.cryptoNat {e : SeedEnv} (h : Layout e) :
    (crypto e).toNat = e.base.toNat + (e.textSize - 1200) := by
  have := h.fits
  have := h.seedBeforeCrypto
  unfold crypto
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem span_iff {base p : Val} {size : Nat} (fit : base.toNat + size ≤ 2^64) :
    (p - base).toNat < size ↔ base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + size := by
  have hb := base.isLt
  have hp := p.isLt
  rw [BitVec.toNat_sub]
  by_cases hle : base.toNat ≤ p.toNat
  · rw [show 2^64 - base.toNat + p.toNat = 2^64 + (p.toNat - base.toNat) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem Layout.seedInCode {e : SeedEnv} (h : Layout e) {p : Val}
    (hp : (p - caller e).toNat < 105) : code e.toEnv p := by
  have := h.fits
  have := h.seedBeforeCrypto
  rw [span_iff (by rw [h.callerNat]; omega), h.callerNat] at hp
  exact (span_iff h.fits).2 (by omega)

theorem Layout.mixInCode {e : SeedEnv} (h : Layout e) {p : Val}
    (hp : (p - mix e).toNat < 43) : code e.toEnv p := by
  have := h.mixBeforeShort
  have := h.shortBeforeSeed
  have := h.seedBeforeCrypto
  show (p - e.base).toNat < e.textSize
  exact Nat.lt_of_lt_of_le hp (by omega)

theorem Layout.shortInCode {e : SeedEnv} (h : Layout e) {p : Val}
    (hp : (p - short e).toNat < e.textSize - e.shortOffset) : code e.toEnv p := by
  have := h.fits
  have := h.seedBeforeCrypto
  have := h.shortBeforeSeed
  rw [span_iff (by rw [h.shortNat]; omega), h.shortNat] at hp
  exact (span_iff h.fits).2 (by omega)

theorem Layout.cryptoInCode {e : SeedEnv} (h : Layout e) {p : Val}
    (hp : (Crypto.X86_64.imageRegion (crypto e)).Contains p) : code e.toEnv p := by
  have := h.fits
  have := h.seedBeforeCrypto
  rcases hp with ⟨hp1, hp2⟩
  dsimp only [Crypto.X86_64.imageRegion] at hp1 hp2
  rw [h.cryptoNat] at hp1 hp2
  rw [shaImage_size] at hp2
  exact (span_iff h.fits).2 (by omega)

def mkShaEnv (e : SeedEnv) (sPre : Cpu) : Env :=
  { base := short e
    textSize := e.textSize - e.shortOffset
    fetch := shortFetch e
    loaded := fun mem =>
      bytesLoaded (shaShortBytes (dispCrypto e)) (short e) mem ∧
      Crypto.X86_64.ImageLoaded (crypto e) mem
    valid := True
    calleeName := e.calleeName
    cpu := sPre
    authority := e.authority
    bound := 656
    entryOffset := 0 }

theorem shortImageAt {e : SeedEnv} {p : Preset} (h : HasCalleePreset e p) (s : Cpu) :
    Lantern.Proofs.X86_64.lantern_sha256_short.ImageAt (mkShaEnv e s) (crypto e) := by
  have hbaseFit := h.layout.fits
  have hshortBeforeSeed := h.layout.shortBeforeSeed
  have hseedBeforeCrypto := h.layout.seedBeforeCrypto
  refine ⟨rfl, rfl, ?_, h.cryptoName, ?_, ?_, h.cryptoCanonicalSpan,
    h.layout.cryptoRel32, rfl, rfl⟩
  · change (short e).toNat + (e.textSize - e.shortOffset) ≤ 2^64
    rw [h.layout.shortNat]
    omega
  · change (short e).toNat + 69 ≤ (crypto e).toNat
    rw [h.layout.shortNat, h.layout.cryptoNat]
    omega
  · change (crypto e).toNat + Crypto.X86_64.image.size ≤
      (short e).toNat + (e.textSize - e.shortOffset)
    rw [h.layout.shortNat, h.layout.cryptoNat, shaImage_size]
    omega


theorem shortHasImage {e : SeedEnv} {p : Preset} (h : HasCalleePreset e p) (s : Cpu) :
    Lantern.Proofs.X86_64.lantern_sha256_short.HasImage (mkShaEnv e s) := by
  obtain ⟨he,hv,hf,h⟩ := shortImageAt h s
  exact ⟨he,hv,hf,crypto e,h⟩

theorem callerInstrAt_lt {p : Preset} {d1 d2 : Val} {n : Nat} {i : Instr}
    (h : instrAt p d1 d2 n = some i) : n < 105 := by
  by_contra hge
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hge)
  simp [instrAt] at h

theorem fetchAt_absent {bytes : ByteArray} {decodeAt : Nat → Option Instr} {base : Val}
    {s : Cpu} (h : ∀ i, decodeAt (s.rip - base).toNat = some i →
      bytes.size ≤ (s.rip - base).toNat → False) (hfar : bytes.size ≤ (s.rip - base).toNat) :
    fetchAt bytes decodeAt base s = none := by
  unfold fetchAt
  dsimp only
  cases hi : decodeAt (s.rip - base).toNat with
  | none => rfl
  | some i => exact False.elim (h i hi hfar)

private theorem shortInstrAt_lt {d : Val} {n : Nat} {i : Instr}
    (h : shaShortInstrAt d n = some i) : n < 69 := by
  by_contra hge
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hge)
  simp [shaShortInstrAt, Lantern.Proofs.X86_64.lantern_sha256_short.instrAt] at h

private theorem crypto_fetch_extent {e : SeedEnv} (h : Layout e) {s : Cpu} {i : Instr}
    (hf : Crypto.X86_64.fetch (crypto e) s = some i) :
    (crypto e).toNat ≤ s.rip.toNat := by
  obtain ⟨off, hpc, hoff⟩ := Crypto.X86_64.fetched_extent hf
  have hEnd : Crypto.X86_64.codeEnd < 1200 := by decide +kernel
  have hfit := h.fits
  have hseed := h.seedBeforeCrypto
  rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat, h.cryptoNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem shortFetch_none_before_or_after {e : SeedEnv} (h : Layout e) {s : Cpu}
    (hfar : s.rip.toNat < (short e).toNat ∨ (short e).toNat + 69 ≤ s.rip.toNat)
    (hbefore : s.rip.toNat < (crypto e).toNat) :
    shortFetch e s = none := by
  have hfit := h.fits
  have hseed := h.seedBeforeCrypto
  have hshort := h.shortBeforeSeed
  have hshortFit : (short e).toNat + 69 ≤ 2^64 := by rw [h.shortNat]; omega
  have hl : fetchAt (shaShortBytes (dispCrypto e)) (shaShortInstrAt (dispCrypto e)) (short e) s = none := by
    apply fetchAt_absent (fun i hi hge => by
      rw [shaShortLinkedBytes_size] at hge
      exact (Nat.not_lt_of_ge hge) (shortInstrAt_lt hi))
    rw [shaShortLinkedBytes_size]
    by_contra hab
    have hp := (span_iff hshortFit).1 (Nat.lt_of_not_ge hab)
    omega
  have hc : Crypto.X86_64.fetch (crypto e) s = none := by
    cases hf : Crypto.X86_64.fetch (crypto e) s with
    | none => rfl
    | some i => exact False.elim (Nat.not_lt_of_ge (crypto_fetch_extent h hf) hbefore)
  simp [shortFetch, fetchWithSha, hl, hc]

theorem fetch_short {e : SeedEnv} {p : Preset} (h : HasCalleePreset e p) {s : Cpu} {i : Instr}
    (hf : shortFetch e s = some i) : e.fetch s = some i := by
  simp [h.fetchEq, combinedFetch, hf]

theorem fetch_mix {e : SeedEnv} {p : Preset} (h : HasCalleePreset e p) {s : Cpu} {i : Instr}
    (hpos : (s.rip - mix e).toNat < (mixBytes p).size)
    (hf : fetchAt (mixBytes p) (mixInstrAt p) (mix e) s = some i) : e.fetch s = some i := by
  have hsize : (mixBytes p).size ≤ 43 := by cases p <;> decide
  have hfit := h.layout.fits
  have hshort := h.layout.shortBeforeSeed
  have hmix := h.layout.mixBeforeShort
  have hseed := h.layout.seedBeforeCrypto
  have hwhere := (span_iff (by change e.base.toNat + (mixBytes p).size ≤ 2^64; omega)).1 hpos
  change e.base.toNat ≤ s.rip.toNat ∧ s.rip.toNat < e.base.toNat + (mixBytes p).size at hwhere
  have hnone : shortFetch e s = none :=
    shortFetch_none_before_or_after h.layout (.inl (by rw [h.layout.shortNat]; omega))
      (by rw [h.layout.cryptoNat]; omega)
  simp [h.fetchEq, combinedFetch, hnone, hf]

theorem fetch_caller {e : SeedEnv} {p : Preset} (h : HasCalleePreset e p)
    (hmixInstr : ∀ {n i}, mixInstrAt p n = some i → n < (mixBytes p).size)
    {s : Cpu} {i : Instr} {off : Nat}
    (hload : bytesLoaded (linkedBytes p (dispMix e) (dispSha e)) (caller e) s.mem)
    (hpc : s.rip = caller e + BitVec.ofNat 64 off)
    (hinstr : instrAt p (dispMix e) (dispSha e) off = some i)
    (hend : off + i.len ≤ 105) (hoff : off < 105) : e.fetch s = some i := by
  have hfit := h.layout.fits
  have hshort := h.layout.shortBeforeSeed
  have hmix := h.layout.mixBeforeShort
  have hseed := h.layout.seedBeforeCrypto
  have haddr : s.rip.toNat = e.base.toNat + e.entryOffset + off := by
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat, h.layout.callerNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnoneShort : shortFetch e s = none :=
    shortFetch_none_before_or_after h.layout (.inr (by rw [h.layout.shortNat, haddr]; omega))
      (by rw [h.layout.cryptoNat, haddr]; omega)
  have hsize : (mixBytes p).size ≤ 43 := by cases p <;> decide
  have hnoneMix : fetchAt (mixBytes p) (mixInstrAt p) (mix e) s = none := by
    apply fetchAt_absent (fun _ hi hh => (Nat.not_lt_of_ge hh) (hmixInstr hi))
    by_contra hn
    have hpos := (span_iff (by change e.base.toNat + (mixBytes p).size ≤ 2^64; omega)).1
      (Nat.lt_of_not_ge hn)
    unfold mix at hpos
    omega
  have hf := fetchAt_of_loaded _ _ _ _ _ _ hload hpc hinstr
    (by rw [linkedBytes_size]; exact hend) (by omega)
  simp [h.fetchEq, combinedFetch, hnoneShort, hnoneMix, hf]

theorem shortFetch_none_at_return {e : SeedEnv} (h : Layout e) {s : Cpu}
    (hpc : s.rip = caller e + 0x5a#64) : shortFetch e s = none := by
  have hfit := h.fits
  have hshort := h.shortBeforeSeed
  have hseed := h.seedBeforeCrypto
  have haddr : s.rip.toNat = e.base.toNat + e.entryOffset + 90 := by
    rw [hpc, BitVec.toNat_add, h.callerNat, show (0x5a#64 : Val).toNat = 90 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  exact shortFetch_none_before_or_after h (.inr (by rw [h.shortNat, haddr]; omega))
    (by rw [h.cryptoNat, haddr]; omega)

end Lantern.Proofs.X86_64.lantern_get_seed
