import LanternProofs.X86_64.lantern_merkle_add.Replay

/-! The baseline ABI has an admissible entry at a checked production layout. -/
namespace Lantern.Proofs.X86_64.lantern_merkle_add

open X86
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd

section Witness
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Verified Linux mainnet production link locations. -/
private def wBase : Val := 0x4c2790#64
private def wShaShortBase : Val := 0x4bb7f0#64
private def wCryptoShaBase : Val := 0x6c3e20#64
private def dispSha : Val := wShaShortBase - (wBase + 0x86#64)
private def dispCrypto : Val := wCryptoShaBase - (wShaShortBase + 59#64)
private abbrev shaShortBytes := lantern_sha256_short.linkedBytes
private theorem shaShortLinkedBytes_size : (shaShortBytes dispCrypto).size = 69 := Array.size_ofFn
private theorem shaImage_size : Crypto.X86_64.image.size = 1200 := by decide +kernel
private def wRsp : Val := 0x900008#64
private def wRet : Val := 0xa00000#64
private def wArgs : Args := ⟨0x700000, 0x702000⟩
private def wShaBytes : ByteArray := ByteArray.mk Crypto.X86_64.image

private theorem wShaBytes_size : wShaBytes.size = 1200 := by
  change Crypto.X86_64.image.size = 1200; exact shaImage_size

private theorem wShaBytes_getElem (i : Nat) (hi : i < 1200) :
    wShaBytes[i]'(by rw [wShaBytes_size]; exact hi) = Crypto.X86_64.image[i]'(by rw [shaImage_size]; exact hi) :=
  rfl

private theorem canon_lt47 (x : Val) (hlt : x.toNat < 2 ^ 47) : canonical x = true := by
  have hsh : x >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rfl
  simp [canonical, hsh]

private def mkTriCodeMem (b1 : Val) (c1 : ByteArray) (b2 : Val) (c2 : ByteArray) (b3 : Val) (c3 : ByteArray) : Mem :=
  { bytes :=
      (List.finRange c1.size).map (fun j => (b1 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c1[j.val].toNat)) ++
      (List.finRange c2.size).map (fun j => (b2 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c2[j.val].toNat)) ++
      (List.finRange c3.size).map (fun j => (b3 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c3[j.val].toNat)) }

private theorem find?_finRange_bytes_mem {c : ByteArray} {b : Val}
    (hfit : b.toNat + c.size ≤ 2 ^ 64)
    (l : List (Fin c.size)) (k : Fin c.size) (hk : k ∈ l) :
    (l.map fun i => (b + BitVec.ofNat 64 i.val, BitVec.ofNat 8 c[i.val].toNat)).find?
      (fun p => p.1 == b + BitVec.ofNat 64 k.val) =
      some (b + BitVec.ofNat 64 k.val, BitVec.ofNat 8 c[k.val].toNat) := by
  induction l with
  | nil => cases hk
  | cons a as ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases heq : a = k
    · subst heq; simp
    · have hne : (b + BitVec.ofNat 64 a.val == b + BitVec.ofNat 64 k.val) = false := by
        rw [beq_eq_false_iff_ne]
        intro haddr
        apply heq; apply Fin.ext
        have ht := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp haddr)
        have ha : a.val < 2 ^ 64 := by have := a.isLt; omega
        have hk' : k.val < 2 ^ 64 := by have := k.isLt; omega
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk'] at ht
        exact ht
      rw [hne]
      exact ih (List.mem_of_ne_of_mem (Ne.symm heq) hk)

private theorem find?_finRange_bytes_none {c : ByteArray} {b p : Val}
    (hne : ∀ j : Fin c.size, b + BitVec.ofNat 64 j.val ≠ p)
    (l : List (Fin c.size)) :
    (l.map fun i => (b + BitVec.ofNat 64 i.val, BitVec.ofNat 8 c[i.val].toNat)).find?
      (fun q => q.1 == p) = none := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.find?_cons]
    have hneq : (b + BitVec.ofNat 64 a.val == p) = false := beq_false_of_ne (hne a)
    rw [hneq]; exact ih

private def wTriMem : Mem :=
  mkTriCodeMem wBase (linkedBytes dispSha) wShaShortBase (shaShortBytes dispCrypto) wCryptoShaBase wShaBytes

private def wMem : Mem := wTriMem.writeSize .q wRsp wRet

private theorem wMem_callerLoaded : bytesLoaded (linkedBytes dispSha) wBase wMem := by
  have hfit1 : wBase.toNat + (linkedBytes dispSha).size ≤ 2 ^ 64 := by rw [linkedBytes_size]; decide
  have hload0 : bytesLoaded (linkedBytes dispSha) wBase wTriMem := by
    refine ⟨hfit1, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 231 := by simpa [linkedBytes_size] using k.isLt
      apply canon_lt47
      have h0 : (wBase : Val).toNat = 0x4c2790 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [Mem.read, wTriMem, mkTriCodeMem, List.append_assoc, List.find?_append]
      rw [find?_finRange_bytes_mem hfit1 _ k (List.mem_finRange k)]; simp
  apply bytesLoaded_preserved _ hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [wMem, Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  intro hw; unfold Within at hw hp
  have h0 : (wBase : Val).toNat = 0x4c2790 := rfl
  have hr0 : (wRsp : Val).toNat = 0x900008 := rfl
  rw [linkedBytes_size, h0] at hp; rw [hr0] at hw; omega

private theorem wMem_shaShortLoaded : bytesLoaded (shaShortBytes dispCrypto) wShaShortBase wMem := by
  have hfit2 : wShaShortBase.toNat + (shaShortBytes dispCrypto).size ≤ 2 ^ 64 := by
    rw [shaShortLinkedBytes_size]; decide
  have hload0 : bytesLoaded (shaShortBytes dispCrypto) wShaShortBase wTriMem := by
    refine ⟨hfit2, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 69 := by simpa [shaShortLinkedBytes_size] using k.isLt
      apply canon_lt47
      have h0 : (wShaShortBase : Val).toNat = 0x4bb7f0 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [Mem.read, wTriMem, mkTriCodeMem, List.append_assoc, List.find?_append]
      have hnone1 : ((List.finRange (linkedBytes dispSha).size).map
          (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes dispSha)[j.val].toNat))).find?
          (fun q => q.1 == wShaShortBase + BitVec.ofNat 64 k.val) = none := by
        apply find?_finRange_bytes_none; intro j hbeq
        have hj : j.val < 231 := by simpa [linkedBytes_size] using j.isLt
        have hk : k.val < 69 := by simpa [shaShortLinkedBytes_size] using k.isLt
        have heq := congrArg BitVec.toNat hbeq
        have hb0 : (wBase : Val).toNat = 0x4c2790 := rfl
        have hs0 : (wShaShortBase : Val).toNat = 0x4bb7f0 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_add, hb0, hs0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        omega
      rw [hnone1, find?_finRange_bytes_mem hfit2 _ k (List.mem_finRange k)]; simp
  apply bytesLoaded_preserved _ hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [wMem, Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  intro hw; unfold Within at hw hp
  have hs0 : (wShaShortBase : Val).toNat = 0x4bb7f0 := rfl
  have hr0 : (wRsp : Val).toNat = 0x900008 := rfl
  rw [shaShortLinkedBytes_size, hs0] at hp; rw [hr0] at hw; omega

private theorem wMem_cryptoLoaded : Crypto.X86_64.ImageLoaded wCryptoShaBase wMem := by
  have hfit3 : wCryptoShaBase.toNat + wShaBytes.size ≤ 2 ^ 64 := by rw [wShaBytes_size]; decide
  have hload0 : Crypto.X86_64.ImageLoaded wCryptoShaBase wTriMem := by
    intro i hi
    have hi1200 : i < 1200 := by simpa [shaImage_size] using hi
    let k : Fin wShaBytes.size := ⟨i, by rw [wShaBytes_size]; exact hi1200⟩
    simp only [Mem.read, wTriMem, mkTriCodeMem, List.append_assoc, List.find?_append]
    have hnone1 : ((List.finRange (linkedBytes dispSha).size).map
        (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes dispSha)[j.val].toNat))).find?
        (fun q => q.1 == wCryptoShaBase + BitVec.ofNat 64 i) = none := by
      apply find?_finRange_bytes_none; intro j hbeq
      have hj : j.val < 231 := by simpa [linkedBytes_size] using j.isLt
      have heq := congrArg BitVec.toNat hbeq
      have hb0 : (wBase : Val).toNat = 0x4c2790 := rfl
      have hc0 : (wCryptoShaBase : Val).toNat = 0x6c3e20 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_add, hb0, hc0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega
    have hnone2 : ((List.finRange (shaShortBytes dispCrypto).size).map
        (fun j => (wShaShortBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (shaShortBytes dispCrypto)[j.val].toNat))).find?
        (fun q => q.1 == wCryptoShaBase + BitVec.ofNat 64 i) = none := by
      apply find?_finRange_bytes_none; intro j hbeq
      have hj : j.val < 69 := by simpa [shaShortLinkedBytes_size] using j.isLt
      have heq := congrArg BitVec.toNat hbeq
      have hs0 : (wShaShortBase : Val).toNat = 0x4bb7f0 := rfl
      have hc0 : (wCryptoShaBase : Val).toNat = 0x6c3e20 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_add, hs0, hc0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega
    rw [hnone1, hnone2, find?_finRange_bytes_mem hfit3 _ k (List.mem_finRange k)]
    simp only [Option.none_or]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _), UInt8.toNat_toBitVec,
      getElem!_pos Crypto.X86_64.image i hi]
    exact congrArg UInt8.toNat (wShaBytes_getElem i hi1200)
  apply shaLoaded_preserved _ (by rw [show (wCryptoShaBase : Val).toNat = 0x6c3e20 from rfl]; decide) hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [wMem, Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  intro hw; unfold Within at hw hp
  have hc0 : (wCryptoShaBase : Val).toNat = 0x6c3e20 := rfl
  have hr0 : (wRsp : Val).toNat = 0x900008 := rfl
  rw [hc0] at hp; rw [hr0] at hw; omega

private def wCpu : Cpu :=
  { (default : Cpu) with
    rip := wBase
    regs := ((Regs.set default .rdi (BitVec.ofNat 64 wArgs.tree)).set .rsi
      (BitVec.ofNat 64 wArgs.leaf)).set .rsp wRsp
    mem := wMem
    flags := { (default : Flags) with df := false }
    ms := none }

private def wEnv : Env :=
  let layout : Env :=
    { base := wShaShortBase
      textSize := 2132704
      fetch := fun _ => none
      loaded := fun mem =>
        bytesLoaded (shaShortBytes dispCrypto) wShaShortBase mem ∧
        bytesLoaded (linkedBytes dispSha) wBase mem ∧
        Crypto.X86_64.ImageLoaded wCryptoShaBase mem
      valid := True
      calleeName := fun a =>
        if a == wShaShortBase then "lantern_sha256_short"
        else if a == wCryptoShaBase then "crypto_sha256"
        else ""
      cpu := wCpu
      authority :=
        { readable := fun _ => True
          writable := fun p => Within wArgs.tree TREE_BYTES p ∨ (p - (wRsp + 8#64 - 864#64)).toNat < 864
          executable := fun p => (p - wShaShortBase).toNat < 2132704 }
      bound := 864
      entryOffset := 28576 }
  { layout with fetch := linkedFetch layout }

theorem linkedNonVacuity : ∃ e m a, spec.entry m a ∧ linkedMachine.admissible e m a := by
  refine ⟨wEnv, wMem.read, wArgs, ?_, ?_, ?_, rfl⟩
  · show entry wMem.read wArgs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold wArgs; dsimp only
    · unfold Fits TREE_BYTES MERKLE_DEPTH wArgs; dsimp only; omega
    · unfold wArgs; dsimp only
    · unfold Fits wArgs; dsimp only; omega
    · unfold Apart TREE_BYTES MERKLE_DEPTH wArgs; dsimp only; left; omega
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, rfl, rfl⟩
    intro p hp
    apply canon_lt47
    have hc0 : (crypto wEnv).toNat = 0x6c3e20 := rfl
    have hlt2 : p.toNat < 0x6c3e20 + 1200 := by
      have := hp.2; dsimp only [Crypto.X86_64.imageRegion] at this
      rw [hc0, shaImage_size] at this
      exact this
    omega
  · refine
      { valid := trivial
        loaded := ⟨wMem_shaShortLoaded, wMem_callerLoaded, wMem_cryptoLoaded⟩
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        argValues := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | _ + 2 => change _ < 2 at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          change canonical (wMem.readSize .q wRsp) = true
          have h1 : wMem.readSize .q wRsp = wRet := by
            rw [wMem]
            exact readSize_q_writeSize_q wTriMem wRsp wRet (by unfold Fits; decide)
          rw [h1]; decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun p hc => ⟨trivial, hc⟩
        stackPerm := fun p hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hstk
      change (p - (wRsp + 8#64 - BitVec.ofNat 64 864)).toNat < 864 at hstk
      have hlo : (wRsp + 8#64 - BitVec.ofNat 64 864).toNat = 0x8ffcb0 := by decide
      have hsub : p.toNat < 2 ^ 64 := p.isLt
      have hstk_rng : 0x8ffcb0 ≤ p.toNat ∧ p.toNat < 0x8ffcb0 + 864 := by
        rw [BitVec.toNat_sub, hlo] at hstk
        by_cases hge : 0x8ffcb0 ≤ p.toNat
        · have : (2 ^ 64 - 0x8ffcb0 + p.toNat) % 2 ^ 64 = p.toNat - 0x8ffcb0 := by
            have h1 : 2 ^ 64 - 0x8ffcb0 + p.toNat = 2 ^ 64 + (p.toNat - 0x8ffcb0) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [this] at hstk; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hstk; omega
      refine ⟨?_, ?_, ?_⟩
      · intro hcode
        change (p - wShaShortBase).toNat < 2132704 at hcode
        have hb0 : (wShaShortBase : Val).toNat = 0x4bb7f0 := rfl
        rw [BitVec.toNat_sub, hb0] at hcode
        have : (2 ^ 64 - 0x4bb7f0 + p.toNat) % 2 ^ 64 = p.toNat - 0x4bb7f0 := by
          have h1 : 2 ^ 64 - 0x4bb7f0 + p.toNat = 2 ^ 64 + (p.toNat - 0x4bb7f0) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hcode; omega
      · change ¬(Within wArgs.tree TREE_BYTES p ∨ Within wArgs.leaf 32 p)
        unfold Within TREE_BYTES MERKLE_DEPTH wArgs; dsimp only; omega
      · change ¬Within wArgs.tree TREE_BYTES p
        unfold Within TREE_BYTES MERKLE_DEPTH wArgs; dsimp only; omega
    · intro p hw hcode
      change Within wArgs.tree TREE_BYTES p at hw
      unfold Within TREE_BYTES MERKLE_DEPTH wArgs at hw; dsimp only at hw
      change (p - wShaShortBase).toNat < 2132704 at hcode
      have hsub : p.toNat < 2 ^ 64 := p.isLt
      have hb0 : (wShaShortBase : Val).toNat = 0x4bb7f0 := rfl
      rw [BitVec.toNat_sub, hb0] at hcode
      have : (2 ^ 64 - 0x4bb7f0 + p.toNat) % 2 ^ 64 = p.toNat - 0x4bb7f0 := by
        have h1 : 2 ^ 64 - 0x4bb7f0 + p.toNat = 2 ^ 64 + (p.toNat - 0x4bb7f0) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hcode; omega

end Witness

end Lantern.Proofs.X86_64.lantern_merkle_add
