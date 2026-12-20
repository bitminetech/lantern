import LanternProofs.GetCommitteeCountPerSlot.Dispatch

namespace Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Models

/-- All offsets are from the RANDAO entry, including the caller and SHA leaf.
The loaded span ends at the last byte of the SHA image. -/
structure Layout where
  base : Address
  shortOffset : Nat
  seedOffset : Nat
  keyOffset : Nat
  findOffset : Nat
  entryOffset : Nat
  size : Nat
  deriving DecidableEq

namespace Layout
def atOffset (l : Layout) (n : Nat) := l.base + addr n
def mix (l : Layout) := l.base
def short (l : Layout) := l.atOffset l.shortOffset
def seed (l : Layout) := l.atOffset l.seedOffset
def key (l : Layout) := l.atOffset l.keyOffset
def find (l : Layout) := l.atOffset l.findOffset
def entry (l : Layout) := l.atOffset l.entryOffset
def shaSize : Isa → Nat
  | .arm64 => 896
  | .x86_64 => 1200
  | .riscv64 => 1344
def crypto (l : Layout) (isa : Isa) := l.atOffset (l.size - shaSize isa)
def names (l : Layout) (isa : Isa) (p : Address) :=
  if p = l.seed then "lantern_get_seed"
  else if p = l.key then "lantern_committee_key"
  else if p = l.find then "lantern_committee_find"
  else if p = l.mix then "lantern_get_randao_mix"
  else if p = l.short then "lantern_sha256_short"
  else if p = l.crypto isa then "crypto_sha256"
  else ""

structure Ordered (l : Layout) (isa : Isa) (seedBytes keyBytes findBytes own : Nat) : Prop where
  fit : Fits l.base.toNat l.size
  first : 0 < l.shortOffset
  second : l.shortOffset < l.seedOffset
  third : l.seedOffset + seedBytes ≤ l.keyOffset
  fourth : l.keyOffset + keyBytes ≤ l.findOffset
  fifth : l.findOffset + findBytes ≤ l.entryOffset
  last : l.entryOffset + own + shaSize isa ≤ l.size

variable {l : Layout} {isa : Isa} {s k f n i j : Nat}

theorem atNat (fit : Fits l.base.toNat l.size) (hi : i < l.size) :
    (l.atOffset i).toNat = l.base.toNat + i := by
  unfold Fits at fit
  rw [atOffset,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem within (fit : Fits l.base.toNat l.size) (hi : i+j ≤ l.size) {p : Address}
    (hp : Within (l.atOffset i).toNat j p) : Within l.base.toNat l.size p := by
  unfold Within at *
  rw [atNat fit (by omega : i < l.size)] at hp
  omega

theorem Ordered.labels (h : Ordered l isa s k f n)
    (hs : 0 < s) (hk : 0 < k) (hf : 0 < f) (hn : 0 < n) :
    l.names isa l.seed = "lantern_get_seed" ∧
    l.names isa l.key = "lantern_committee_key" ∧
    l.names isa l.find = "lantern_committee_find" ∧
    l.names isa l.mix = "lantern_get_randao_mix" ∧
    l.names isa l.short = "lantern_sha256_short" ∧
    l.names isa (l.crypto isa) = "crypto_sha256" := by
  have fit := h.fit
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩ := h
  have sha : 0 < shaSize isa := by cases isa <;> decide
  have x := atNat fit (by omega : l.shortOffset < l.size)
  have y := atNat fit (by omega : l.seedOffset < l.size)
  have z := atNat fit (by omega : l.keyOffset < l.size)
  have u := atNat fit (by omega : l.findOffset < l.size)
  have v := atNat fit (by omega : l.size-shaSize isa < l.size)
  simp only [names,mix,short,seed,key,find,crypto,↓reduceIte]
  repeat' first | constructor | rfl | (split; · rename_i e; have := congrArg BitVec.toNat e; omega)

end Layout
end Lantern.Reference.GetCommitteeCountPerSlot
