import LanternModels.RISCV64.lantern_merkle_addImage
import LanternProofs.RISCV64.lantern_sha256_short.Equal

/-!
Relocate the three local branches and the external AUIPC/JALR pair in the
Phase0 Merkle-add body. RISC-V Linux links with relaxation disabled, so all
four relocation sites retain their original width.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_merkle_add

open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_merkle_add
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open LeanRV64D
open LeanRV64D.Functions
open Lantern.Reference.Sha256Short

open Lantern.RISCV64.lantern_sha256_short in
/-- The verified wrapper and the crypto body share the caller's loaded span.
The wrapper is at the low address of that span, before the Merkle caller. -/
def shortEnv (e : Env) (m : SailMachine) (s : CPU) : Env :=
  { e with
    cpu := s
    sail := m
    entryOffset := 0
    bound := 624
    calleeName := fun a => if a == shaAddress e then "crypto_sha256" else ""
    view := StateAgrees ramWindowPred m s
    board := ScalarBoard m
    placed := RAMWindow e.base e.textBytes
    imageRead := CodeLoaded e.base e.textBytes s.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := SailWalk e.textBytes e.base (shaAddress e) }

open Lantern.RISCV64.lantern_sha256_short in
/-- Invoke the verified wrapper contract in the same Sail machine and memory. -/
theorem runShort (e : Env) (start : SailMachine) (s : CPU)
    (m : Lantern.Reference.Memory) (a : Lantern.Reference.Sha256Short.Args)
    (entry : spec.entry m a)
    (layout : fixEnv (shortEnv e start s))
    (adm : Admissible (argsList a) 624 (spec.readable m a) (spec.writable m a)
      (shortEnv e start s) m) :
    ∃ (f : Final) (events : List Event),
      SailWalk e.textBytes e.base (shaAddress e) start s f.sail f.cpu events ∧
      spec.Guarantees .riscv64 stepBound (stack (shortEnv e start s)) m a
        (project (shortEnv e start s) f.cpu events) ∧
      Returned (shortEnv e start s) f := by
  have admissible : machine.admissible (shortEnv e start s) m a := ⟨layout, adm⟩
  obtain ⟨⟨f, run, events, walked, proj⟩, guarantees⟩ :=
    equal (shortEnv e start s) m a entry admissible
  have post := guarantees f run ⟨events, walked, proj⟩
  rw [proj] at post
  exact ⟨f, events, walked, post.1, post.2⟩


def upper (disp : BitVec 64) : BitVec 20 :=
  (disp + 2048#64).extractLsb' 12 20

def lower (disp : BitVec 64) : BitVec 12 :=
  disp.setWidth 12

def auipc (disp : BitVec 64) : BitVec 32 :=
  upper disp ++ 0x097#12

def jalr (disp : BitVec 64) : BitVec 32 :=
  lower disp ++ 0x080e7#20

def computedDisp (disp : BitVec 64) : BitVec 64 :=
  ((upper disp) ++ 0#12).signExtend 64 + (lower disp).signExtend 64

/-- JALR clears the low address bit. Every linked short SHA entry is aligned. -/
theorem shortTarget (site short : BitVec 64)
    (aligned : short.getLsbD 0 = false)
    (encodes : computedDisp (short - site) = short - site) :
    (site + computedDisp (short - site)) &&& 0xfffffffffffffffe#64 = short := by
  rw [encodes]
  have h : site + (short - site) = short := by bv_omega
  rw [h]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_and]
  cases i with
  | zero =>
    change (short.getLsbD 0 && false) = short.getLsbD 0
    rw [aligned]; rfl
  | succ i =>
    have hMask : (0xfffffffffffffffe#64).getLsbD (i + 1) = true := by
      have hWord : (0xfffffffffffffffe#64) = BitVec.allOnes 63 ++ 0#1 := rfl
      rw [hWord, BitVec.getLsbD_append]
      simp only [show ¬ i + 1 < 1 by omega, ↓reduceIte]
      have hIndex : i + 1 - 1 = i := by omega
      rw [hIndex, BitVec.getLsbD_allOnes]
      exact decide_eq_true (by omega)
    rw [hMask, Bool.and_true]

private def patch16 (bs : List (BitVec 8)) (off : Nat) (h : BitVec 16) : List (BitVec 8) :=
  (bs.set off (h.extractLsb' 0 8)) |>.set (off + 1) (h.extractLsb' 8 8)

private def patch32 (bs : List (BitVec 8)) (off : Nat) (w : BitVec 32) : List (BitVec 8) :=
  (((bs.set off (w.extractLsb' 0 8)).set (off + 1) (w.extractLsb' 8 8)).set
    (off + 2) (w.extractLsb' 16 8)).set (off + 3) (w.extractLsb' 24 8)

private def rawCodeBytes : List (BitVec 8) :=
  bytes0.data.toList.map UInt8.toBitVec

set_option maxRecDepth 4000 in
private theorem rawCodeBytes_length : rawCodeBytes.length = 272 := rfl

def linkedBytes (disp : BitVec 64) : List (BitVec 8) :=
  let b := patch32 rawCodeBytes 0x54 0x06029a63#32
  let b := patch32 b 0x88 (auipc disp)
  let b := patch32 b 0x8c (jalr disp)
  let b := patch32 b 0xc2 0xf859e7e3#32
  patch16 b 0xc6 0xa03d#16

theorem linkedBytes_length (disp : BitVec 64) : (linkedBytes disp).length = 272 := by
  simp only [linkedBytes, patch16, patch32, List.length_set, rawCodeBytes_length]

def CallerLoaded (caller short : BitVec 64) (m : Lantern.Reference.Memory) : Prop :=
  let disp := short - (caller + 0x88#64)
  ∀ j, j < 272 → m (caller + BitVec.ofNat 64 j) = (linkedBytes disp)[j]!

private def linkedWord (disp : BitVec 64) (off : Nat) : BitVec 32 :=
  let bytes := linkedBytes disp
  ((bytes[off + 3]! ++ bytes[off + 2]!) ++ bytes[off + 1]!) ++ bytes[off]!

set_option maxRecDepth 8192 in
private theorem linkedWordAuipc (disp : BitVec 64) : linkedWord disp 0x88 = auipc disp := by
  simp (config := {decide := true}) only [linkedWord, linkedBytes, patch32, patch16,
    List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

set_option maxRecDepth 8192 in
private theorem linkedWordJalr (disp : BitVec 64) : linkedWord disp 0x8c = jalr disp := by
  simp (config := {decide := true}) only [linkedWord, linkedBytes, patch32, patch16,
    List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

def displacement (caller short : Addr) : BitVec 64 :=
  short - (caller + 0x88#64)

theorem callerFetchCallWords (caller short : Addr) (s : CPU)
    (loaded : CallerLoaded caller short s.mem) :
    readValue s.mem (caller + 0x88#64) 4 = auipc (displacement caller short) ∧
    readValue s.mem (caller + 0x8c#64) 4 = jalr (displacement caller short) := by
  have readWord (off : Nat) (h : off + 3 < 272) :
      readValue s.mem (caller + BitVec.ofNat 64 off) 4 =
        linkedWord (displacement caller short) off :=
    readValue_code_4 s caller 272 (fun j => (linkedBytes (displacement caller short))[j]!)
      off h loaded
  exact ⟨(readWord 0x88 (by decide)).trans (linkedWordAuipc _),
    (readWord 0x8c (by decide)).trans (linkedWordJalr _)⟩

set_option maxRecDepth 8192 in
theorem callerFetchCallFullWidth (caller short : Addr) (s : CPU)
    (loaded : CallerLoaded caller short s.mem) :
    isRVC (readValue s.mem (caller + 0x88#64) 2) = false ∧
    isRVC (readValue s.mem (caller + 0x8c#64) 2) = false := by
  have readHalf (off : Nat) (h : off + 1 < 272) :
      readValue s.mem (caller + BitVec.ofNat 64 off) 2 =
        (linkedBytes (displacement caller short))[off + 1]! ++
          (linkedBytes (displacement caller short))[off]! :=
    readValue_code_2 s caller 272 (fun j => (linkedBytes (displacement caller short))[j]!)
      off h loaded
  constructor
  · rw [readHalf 0x88 (by decide)]
    simp (config := {decide := true}) only [linkedBytes, patch32, patch16,
      List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
      rawCodeBytes_length, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
    change Bool.not (((auipc (displacement caller short)).extractLsb' 8 8 ++
      (auipc (displacement caller short)).extractLsb' 0 8).extractLsb' 0 2 == 3#2) = false
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),
      BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    unfold auipc
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  · rw [readHalf 0x8c (by decide)]
    simp (config := {decide := true}) only [linkedBytes, patch32, patch16,
      List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
      rawCodeBytes_length, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
    change Bool.not (((jalr (displacement caller short)).extractLsb' 8 8 ++
      (jalr (displacement caller short)).extractLsb' 0 8).extractLsb' 0 2 == 3#2) = false
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),
      BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    unfold jalr
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide

def shortArgs (sp : BitVec 64) : Lantern.Reference.Sha256Short.Args :=
  ⟨sp.toNat, sp.toNat + 96, sp.toNat + 64⟩

theorem shortEntry (sp : BitVec 64) (m : Lantern.Reference.Memory)
    (aligned : sp.toNat % 8 = 0)
    (fit : sp.toNat + 104 ≤ 2 ^ 64)
    (length : Lantern.Reference.u64At m (sp.toNat + 96) = 64) :
    Lantern.Reference.Sha256Short.entry m (shortArgs sp) := by
  unfold Lantern.Reference.Sha256Short.entry
  dsimp only [shortArgs, Lantern.Reference.Sha256Short.Args.byteCount]
  rw [length]
  unfold Lantern.Reference.Fits Lantern.Reference.Apart
  omega

def fixedHalfAt (off : Nat) : BitVec 16 :=
  (linkedBytes 0#64)[off + 1]! ++ (linkedBytes 0#64)[off]!

def fixedWordAt (off : Nat) : BitVec 32 := linkedWord 0#64 off

private theorem getPatchedHalf (bs : List (BitVec 8)) (off i : Nat) (half : BitVec 16) :
    (patch16 bs off half)[i]? =
      if off + 1 = i then
        if off + 1 < bs.length then some (half.extractLsb' 8 8) else none
      else if off = i then
        if off < bs.length then some (half.extractLsb' 0 8) else none
      else bs[i]? := by
  simp only [patch16, List.getElem?_set, List.length_set]

private theorem getPatchedWord (bs : List (BitVec 8)) (off i : Nat) (word : BitVec 32)
    (separate : i < off ∨ off + 3 < i) : (patch32 bs off word)[i]? = bs[i]? := by
  unfold patch32
  repeat rw [List.getElem?_set_ne (by omega)]

private theorem linkedByteFixed (disp : BitVec 64) (i : Nat)
    (fixed : i < 0x88 ∨ 0x90 ≤ i) : (linkedBytes disp)[i]! = (linkedBytes 0#64)[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, linkedBytes, getPatchedHalf]
  have plen (bs : List (BitVec 8)) (offset : Nat) (word : BitVec 32) :
      (patch32 bs offset word).length = bs.length := by
    simp only [patch32, List.length_set]
  simp only [plen]
  split
  · rfl
  split
  · rfl
  have finalPatch (bs : List (BitVec 8)) :
      (patch32 bs 0xc2 0xf859e7e3#32)[i]? =
        if 0xc2 + 3 = i then if 0xc2 + 3 < bs.length then some 0xf8#8 else none
        else if 0xc2 + 2 = i then if 0xc2 + 2 < bs.length then some 0x59#8 else none
        else if 0xc2 + 1 = i then if 0xc2 + 1 < bs.length then some 0xe7#8 else none
        else if 0xc2 = i then if 0xc2 < bs.length then some 0xe3#8 else none
        else bs[i]? := by
    simp only [patch32, List.getElem?_set, List.length_set]
    rfl
  simp only [finalPatch, plen, getPatchedWord _ 0x88 i _ (by omega), getPatchedWord _ 0x8c i _ (by omega)]

/-- All instructions outside the external call pair have fixed linked bytes. -/
theorem readFixedHalf {caller short : Addr} {s : CPU} (h : CallerLoaded caller short s.mem)
    {off : Nat} (room : off + 1 < 272) (fixed : off + 1 < 0x88 ∨ 0x90 ≤ off) :
    readValue s.mem (caller + BitVec.ofNat 64 off) 2 = fixedHalfAt off := by
  rw [readValue_code_2 s caller 272 (fun j => (linkedBytes (displacement caller short))[j]!) off room h]
  unfold fixedHalfAt
  rw [linkedByteFixed _ off (by omega), linkedByteFixed _ (off + 1) (by omega)]
  rfl

theorem readFixedWord {caller short : Addr} {s : CPU} (h : CallerLoaded caller short s.mem)
    {off : Nat} (room : off + 3 < 272) (fixed : off + 3 < 0x88 ∨ 0x90 ≤ off) :
    readValue s.mem (caller + BitVec.ofNat 64 off) 4 = fixedWordAt off := by
  rw [readValue_code_4 s caller 272 (fun j => (linkedBytes (displacement caller short))[j]!) off room h]
  unfold fixedWordAt linkedWord
  rw [linkedByteFixed _ off (by omega), linkedByteFixed _ (off + 1) (by omega),
    linkedByteFixed _ (off + 2) (by omega), linkedByteFixed _ (off + 3) (by omega)]
  rfl

end Lantern.Proofs.RISCV64.lantern_merkle_add
