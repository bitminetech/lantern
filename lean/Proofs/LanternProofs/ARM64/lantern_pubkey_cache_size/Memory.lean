import LanternProofs.ARM64.lantern_pubkey_cache_size.Execution

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference Lantern.Reference.PubkeyCacheSize

set_option maxRecDepth 4096

abbrev Addr := BitVec 64
abbrev r := argReg

def spFrame (s : State) : Addr := s.sp - 32

def frameMem (s : State) : Arm64.Memory :=
  (s.mem.write64 (spFrame s) (s.readReg64 (r 29))).write64
    (spFrame s + 8#64) (s.readReg64 (r 30))

theorem read64_of_read8_eq (m1 m2 : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j < 8, m1.read8 (a + BitVec.ofNat 64 j) = m2.read8 (a + BitVec.ofNat 64 j)) :
    m1.read64 a = m2.read64 a := by
  unfold Arm64.Memory.read64
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem allPerm_eq {m1 m2 : Arm64.Memory} (hp : ∀ q, m2.perm q = m1.perm q)
    (pred : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m2.allPerm pred a n = m1.allPerm pred a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp only [Arm64.Memory.allPerm, hp a, ih (a + 1#64)]

theorem allNoLazyFree_mono {m1 m2 : Arm64.Memory}
    (hl : ∀ q, m1.isLazyFree q = false → m2.isLazyFree q = false)
    (a : BitVec 64) (n : Nat) (h : m1.allNoLazyFree a n = true) :
    m2.allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨hl a h.1, ih (a + 1#64) h.2⟩

theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ q, m2.perm q = m1.perm q)
    (hl : ∀ q, m1.isLazyFree q = false → m2.isLazyFree q = false)
    (a : BitVec 64) (n : Nat) (h : m1.canRead a n = true) :
    m2.canRead a n = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨(allPerm_eq hp _ a n).trans h.1, allNoLazyFree_mono hl a n h.2⟩

theorem canWrite_of_perm_eq {m1 m2 : Arm64.Memory}
    (hp : ∀ q, m2.perm q = m1.perm q) (a : BitVec 64) (n : Nat) :
    m2.canWrite a n = m1.canWrite a n := by
  simp only [Arm64.Memory.canWrite, allPerm_eq hp]

structure BytesRelation (before after : Arm64.Memory) (written : Addr → Prop) : Prop where
  outside : ∀ q, ¬written q → after.read8 q = before.read8 q
  perm : ∀ q, after.perm q = before.perm q
  lazy : ∀ q, before.isLazyFree q = false → after.isLazyFree q = false

theorem wordAddr {base i : Nat} (hfit : Fits base 8) (hi : i < 8) :
    Within base 8 (addr base + addr i) := by
  unfold Fits at hfit
  rw [← BitVec.ofNat_add]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem wordWrite (m : Arm64.Memory) (b : Addr) (hfit : Fits b.toNat 8) (v : BitVec 64) :
    BytesRelation m (m.write64 b v) (Within b.toNat 8) := by
  refine ⟨?_, fun q => perm_write64 _ _ q _, fun q => isLazyFree_write64_false _ _ q _⟩
  intro q hq
  have hb : addr b.toNat = b := by simp [addr]
  rw [← hb]
  exact read8_write64_outside m b.toNat hfit v q hq

theorem BytesRelation.mono {m m' : Arm64.Memory} {a b : Addr → Prop}
    (h : BytesRelation m m' a) (hab : ∀ q, a q → b q) : BytesRelation m m' b :=
  ⟨fun q hq => h.outside q (fun ha => hq (hab q ha)), h.perm, h.lazy⟩

theorem BytesRelation.trans {m m' m'' : Arm64.Memory} {a : Addr → Prop}
    (h : BytesRelation m m' a) (h' : BytesRelation m' m'' a) : BytesRelation m m'' a :=
  ⟨fun q hq => (h'.outside q hq).trans (h.outside q hq),
   fun q => (h'.perm q).trans (h.perm q), fun q hq => h'.lazy q (h.lazy q hq)⟩

theorem byteInImage {e : Env} {p : Preset} {f : Fork} (hm : Match e p f)
    (hfit : e.base.toNat + e.textBytes ≤ 2 ^ 64) {i : Nat} (hi : i < e.prog.code.length) :
    image e (e.prog.base + addr i) := by
  have hb : e.prog.base = e.base := by rw [hm.program]; rfl
  have hn : e.prog.code.length = e.textBytes := by
    rw [hm.program, hm.textBytes]
    unfold program
    rw [ofWords_code_length, Array.length_toList, wordsSize]
  rw [hn] at hi
  have hlt : e.base.toNat + i < 2 ^ 64 := by omega
  have hpc : (e.base + addr i).toNat = e.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
  unfold image Within
  rw [hb, hpc]
  omega

theorem BytesRelation.load {e : Env} {p : Preset} {f : Fork} {m m' : Arm64.Memory}
    {a : Addr → Prop} (h : BytesRelation m m' a) (hm : Match e p f)
    (hfit : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hd : ∀ q, a q → ¬image e q) (hl : e.prog.CodeLoaded m) : e.prog.CodeLoaded m' := by
  unfold Program.CodeLoaded at hl ⊢
  obtain ⟨hal, hfit', hbytes⟩ := hl
  refine ⟨hal, hfit', fun i hi => ?_⟩
  let q := e.prog.base + addr i
  obtain ⟨hr, hp, hz⟩ := hbytes i hi
  exact ⟨(h.outside q (fun hq => hd q hq (byteInImage hm hfit hi))).trans hr,
    (h.perm q).trans hp, h.lazy q hz⟩

theorem BytesRelation.read64 {m m' : Arm64.Memory} {a : Addr → Prop}
    (h : BytesRelation m m' a) {b : Addr} (hf : Fits b.toNat 8)
    (hd : ∀ q, Within b.toNat 8 q → ¬a q) : m'.read64 b = m.read64 b := by
  apply read64_of_read8_eq
  intro j hj
  apply h.outside
  apply hd
  have hw := wordAddr hf hj
  rwa [show addr b.toNat = b from by simp [addr]] at hw

theorem storeReadSelf (m : Arm64.Memory) (b v : Addr) (hf : Fits b.toNat 8) :
    (m.write64 b v).read64 b = v := by
  have hb : addr b.toNat = b := by simp [addr]
  rw [← hb]
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ (fun _ => rfl), readLE_write64 _ _ _ hf]

theorem frameAddressNat (s : State) (hroom : 32 ≤ s.sp.toNat) :
    (spFrame s).toNat = s.sp.toNat - 32 := by
  unfold spFrame
  rw [BitVec.toNat_sub]
  have hs := s.sp.isLt
  change (2 ^ 64 - 32 + s.sp.toNat) % 2 ^ 64 = _
  have he : 2 ^ 64 - 32 + s.sp.toNat = (s.sp.toNat - 32) + 2^64 := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem frameWordNat (s : State) (hroom : 32 ≤ s.sp.toNat) :
    (spFrame s + 8#64).toNat = s.sp.toNat - 24 := by
  have hs := s.sp.isLt
  rw [BitVec.toNat_add, frameAddressNat _ hroom,
    show (8#64).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  omega

theorem frameAligned (s : State) (hsp : s.sp.toNat % 16 = 0) (hroom : 32 ≤ s.sp.toNat) :
    (spFrame s).toNat % 16 = 0 := by
  rw [frameAddressNat _ hroom]
  omega

theorem frameSlots {e : Env} (hbound : e.stackBytes = 32) (hroom : 32 ≤ e.state.sp.toNat) :
    let base := spFrame e.state
    Fits base.toNat 8 ∧ Fits (base + 8#64).toNat 8 ∧
    (∀ q, Within base.toNat 8 q → stack e q) ∧
    (∀ q, Within (base + 8#64).toNat 8 q → stack e q) := by
  have hs := e.state.sp.isLt
  dsimp only
  rw [frameAddressNat _ hroom, frameWordNat _ hroom]
  unfold Fits Within stack
  rw [hbound]
  exact ⟨by omega, by omega, fun _ h => by omega, fun _ h => by omega⟩

theorem frameWrite {e : Env} (hbound : e.stackBytes = 32) (hroom : 32 ≤ e.state.sp.toNat) :
    BytesRelation e.state.mem (frameMem e.state) (stack e) := by
  obtain ⟨h0, h1, hs0, hs1⟩ := frameSlots hbound hroom
  unfold frameMem
  apply BytesRelation.trans ((wordWrite _ _ h0 _).mono hs0)
  exact (wordWrite _ _ h1 _).mono hs1

theorem readFrame {e : Env} (hbound : e.stackBytes = 32) (hroom : 32 ≤ e.state.sp.toNat) :
    (frameMem e.state).read64 (spFrame e.state) = e.state.readReg64 (r 29) ∧
    (frameMem e.state).read64 (spFrame e.state + 8#64) = e.state.readReg64 (r 30) := by
  obtain ⟨h0, h1, _, _⟩ := frameSlots hbound hroom
  unfold frameMem
  constructor
  · rw [(wordWrite _ _ h1 _).read64 h0 (fun q hq hq' => by
      unfold Within at hq hq'
      rw [frameAddressNat _ hroom] at hq
      rw [frameWordNat _ hroom] at hq'
      omega), storeReadSelf _ _ _ h0]
  · exact storeReadSelf _ _ _ h1

end Lantern.Proofs.ARM64.lantern_pubkey_cache_size
