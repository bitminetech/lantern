import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Machine

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (mixInstrAt mixBytes mixBytes_size span_iff)
open Lantern.Reference.GetRandaoMix (epochsPerHistoricalVector randaoMixesOffset)

private def mixOff2 : Preset → Nat | .mainnet => 10 | .minimal => 7
private def mixOff3 : Preset → Nat | .mainnet => 14 | .minimal => 11
private def mixTailOff : Preset → Nat | .mainnet => 22 | .minimal => 19

private abbrev mix_i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private abbrev mix_i1 (p : Preset) : Instr :=
  ⟨.bin .and .q (.reg .rcx) (.imm (BitVec.ofNat 64 (epochsPerHistoricalVector p - 1))),
    match p with | .mainnet => 7 | .minimal => 4⟩
private abbrev mix_i2 : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 5#8), 4⟩
private abbrev mix_i3 (p : Preset) : Instr :=
  ⟨.lea .q .rax { base := some .rdi, index := some .rcx, scale := .s1, disp := BitVec.ofNat 64 (randaoMixesOffset p) }, 8⟩
private abbrev mix_i4 : Instr := ⟨.vload .dqu .x0 { base := some .rax }, 4⟩
private abbrev mix_i5 : Instr := ⟨.vload .dqu .x1 { base := some .rax, disp := 0x10#64 }, 5⟩
private abbrev mix_i6 : Instr := ⟨.vstore .dqu { base := some .rdx } .x0, 4⟩
private abbrev mix_i7 : Instr := ⟨.vstore .dqu { base := some .rdx, disp := 0x10#64 } .x1, 5⟩
private abbrev mix_i8 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev mix_i9 : Instr := ⟨.ret, 1⟩

private theorem mixInstrAt_spec (p : Preset) (off : Nat) :
    mixInstrAt p off =
      if off = 0 then some mix_i0
      else if off = 3 then some (mix_i1 p)
      else if off = mixOff2 p then some mix_i2
      else if off = mixOff3 p then some (mix_i3 p)
      else if off = mixTailOff p then some mix_i4
      else if off = mixTailOff p + 4 then some mix_i5
      else if off = mixTailOff p + 9 then some mix_i6
      else if off = mixTailOff p + 13 then some mix_i7
      else if off = mixTailOff p + 18 then some mix_i8
      else if off = mixTailOff p + 20 then some mix_i9
      else none := by
  cases p <;> rfl

private theorem mixInstrAt_lt {p : Preset} {n : Nat} {i : Instr}
    (h : mixInstrAt p n = some i) : n < (mixBytes p).size := by
  by_cases hlt : n < (mixBytes p).size
  · exact hlt
  · exfalso
    rw [mixBytes_size] at hlt
    rw [mixInstrAt_spec] at h
    cases p <;> simp only [mixOff2, mixOff3, mixTailOff] at h hlt
    · have : n ≠ 0 ∧ n ≠ 3 ∧ n ≠ 10 ∧ n ≠ 14 ∧ n ≠ 22 ∧ n ≠ 26 ∧ n ≠ 31 ∧ n ≠ 35 ∧ n ≠ 40 ∧ n ≠ 42 := by omega
      simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
        this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2] at h
    · have : n ≠ 0 ∧ n ≠ 3 ∧ n ≠ 7 ∧ n ≠ 11 ∧ n ≠ 19 ∧ n ≠ 23 ∧ n ≠ 28 ∧ n ≠ 32 ∧ n ≠ 37 ∧ n ≠ 39 := by omega
      simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
        this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2] at h



private theorem fetched {bs : ByteArray} {atI : Nat → Option Instr} {b : Val} {s : Cpu} {i : Instr}
    (h : fetchAt bs atI b s = some i) : atI (s.rip-b).toNat = some i := by
  unfold fetchAt at h
  dsimp only at h
  cases hi : atI (s.rip-b).toNat with
  | none => rw [hi] at h; contradiction
  | some j =>
    rw [hi] at h
    simp only at h
    split at h
    · exact h
    · contradiction

private theorem table {xs : List (Nat × Instr × List UInt8)} {off n : Nat} {i : Instr}
    (h : ((xs.find? (·.1 == off)).map (·.2.1)) = some i)
    (ok : xs.all (fun t => decide (t.1 < n)) = true) : off < n := by
  cases hf : xs.find? (·.1 == off) with
  | none => simp [hf] at h
  | some t =>
    have he := List.find?_some hf
    have eq : t.1 = off := beq_iff_eq.mp he
    exact eq ▸ of_decide_eq_true ((List.all_eq_true.mp ok) t (List.mem_of_find?_eq_some hf))

variable {l : Layout} {pr : Preset} {s : Cpu} {i : Instr} {e : Setup}

theorem keySpan (hf : keyFetch l pr s = some i) : (s.rip - l.key).toNat < 166 := by
  have h := fetched hf
  unfold lantern_committee_key.instrAt at h
  exact table h (by cases pr <;> decide)

theorem findSpan (hf : findFetch l s = some i) : (s.rip - l.find).toNat < 189 := by
  have h := fetched hf
  unfold Lantern.X86_64.CommitteeFind.instrAt at h
  exact table h (by decide)

structure Intervals (l : Layout) (pr : Preset) : Prop where
  key : l.base.toNat + l.seedOffset + 105 ≤ l.key.toNat
  find : l.key.toNat + 166 ≤ l.find.toNat
  body : l.find.toNat + 189 ≤ l.entry.toNat
  crypto : l.entry.toNat + length pr ≤ l.base.toNat + (l.size - 1200)
  top : l.base.toNat + l.size ≤ 2^64

theorem intervals (h : Ordered l pr) : Intervals l pr := by
  have fit := h.fit
  obtain ⟨_,_,_,h3,h4,h5,h6⟩ := h
  change l.entryOffset + length pr + 1200 ≤ l.size at h6
  have hkey : l.key.toNat = l.base.toNat + l.keyOffset := Layout.atNat fit (by omega)
  have hfind : l.find.toNat = l.base.toNat + l.findOffset := Layout.atNat fit (by omega)
  have hbody : l.entry.toNat = l.base.toNat + l.entryOffset := Layout.atNat fit (by omega)
  unfold Fits at fit
  constructor <;> omega

private theorem absent {f : Cpu → Option Instr} {b : Val} {n : Nat}
    (extent : ∀ {i : Instr}, f s = some i → (s.rip-b).toNat < n)
    (off : b.toNat+n ≤ s.rip.toNat) : f s = none := by
  cases hf : f s with
  | none => rfl
  | some j =>
    have := (span_iff (by have := s.rip.isLt;omega : b.toNat+n ≤ 2^64)).1 (extent hf)
    omega

theorem seedMiss {t : Cpu} {au : Authority}
    (h : lantern_get_seed.HasCalleePreset (seedEnv l pr t au) pr)
    (low : l.base.toNat + l.seedOffset + 105 ≤ s.rip.toNat)
    (high : s.rip.toNat < l.base.toNat + (l.size-1200)) :
    (seedEnv l pr t au).fetch s = none := by
  let v := seedEnv l pr t au
  have lo : v.base.toNat + v.entryOffset + 105 ≤ s.rip.toNat := low
  have hi : s.rip.toNat < v.base.toNat + (v.textSize-1200) := high
  have ord : lantern_get_seed.Layout v := h.layout
  have a := ord.mixBeforeShort
  have b := ord.shortBeforeSeed
  have c := lantern_get_seed.shortFetch_none_before_or_after ord (s := s)
    (.inr (by rw [ord.shortNat];omega)) (by rw [ord.cryptoNat];omega)
  have d : fetchAt (mixBytes pr) (mixInstrAt pr) (lantern_get_seed.mix v) s = none := by
    apply absent (fun h => mixInstrAt_lt (fetched h))
    change v.base.toNat + (mixBytes pr).size ≤ s.rip.toNat
    rw [mixBytes_size];cases pr <;> dsimp only <;> omega
  change v.fetch s = none
  have fix : v.fetch = lantern_get_seed.combinedFetch v pr := h.fetchEq
  rw [fix,lantern_get_seed.combinedFetch,c,d]
  dsimp only
  apply absent (fun h => lantern_get_seed.callerInstrAt_lt (fetched h))
  rw [ord.callerNat]
  exact lo

theorem includeSeed (h : (seedEnv e.layout e.pr e.cpu e.authority).fetch s = some i) :
    fetch e s = some i := by rw [fetch,h]

variable {m : Lantern.Reference.Memory} {a : Args}

theorem includeKey (h : Admitted e m a) (hf : keyFetch e.layout e.pr s = some i) :
    fetch e s = some i := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := intervals h.layout
  have span := (span_iff (by omega : e.layout.key.toNat + 166 ≤ 2^64)).1 (keySpan hf)
  rw [fetch,seedMiss h.linked (by omega) (by omega)]
  dsimp only
  rw [hf]

theorem includeFind (h : Admitted e m a) (hf : findFetch e.layout s = some i) :
    fetch e s = some i := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := intervals h.layout
  have span := (span_iff (by omega : e.layout.find.toNat + 189 ≤ 2^64)).1 (findSpan hf)
  rw [fetch,seedMiss h.linked (by omega) (by omega)]
  dsimp only
  rw [absent keySpan (by omega)]
  dsimp only
  rw [hf]

theorem fetchCount (h : Admitted e m a)
    (here : (s.rip-e.layout.entry).toNat < length e.pr) :
    fetch e s = countFetch e.layout e.pr s := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := intervals h.layout
  have span := (span_iff (by omega : e.layout.entry.toNat + length e.pr ≤ 2^64)).1 here
  rw [fetch,seedMiss h.linked (by omega) (by omega)]
  dsimp only
  rw [absent keySpan (by omega)]
  dsimp only
  rw [absent findSpan (by omega)]


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
