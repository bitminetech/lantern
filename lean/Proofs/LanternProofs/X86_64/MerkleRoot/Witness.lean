import LanternProofs.X86_64.MerkleRoot.Program

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

private theorem shaImage_size : Crypto.X86_64.image.size = 1200 := by decide +kernel

attribute [local irreducible] Crypto.X86_64.image

private theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 70 :=
  Array.size_ofFn

private theorem bytesLoaded_preserved (bytes : ByteArray) (base : Val) (mem mem' : Mem)
    (hload : bytesLoaded bytes base mem)
    (hpres : ∀ p, (p - base).toNat < bytes.size → mem'.read p = mem.read p) :
    bytesLoaded bytes base mem' := by
  refine ⟨hload.1, fun k => ?_⟩
  have h1 := hload.2 k
  have hdelta : ((base + BitVec.ofNat 64 k.val) - base).toNat = k.val := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hload.1; have := k.isLt; omega)]
  exact ⟨h1.1, (hpres _ (by rw [hdelta]; exact k.isLt)).trans h1.2⟩

private theorem imageLoaded_preserved (shaBase : Val) (mem mem' : Mem)
    (hv : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64)
    (hload : Crypto.X86_64.ImageLoaded shaBase mem)
    (hpres : ∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → mem'.read p = mem.read p) :
    Crypto.X86_64.ImageLoaded shaBase mem' := by
  intro i hi
  have hin := Crypto.ARM64.Imported.caller_region_contains_offset (Crypto.X86_64.imageRegion shaBase) hv i hi
  exact (hpres _ hin).trans (hload i hi)

section Witness

private def wBase : Val := 0x100000#64
private def wShaBase : Val := wBase + 1024#64
private def wTextSize : Nat := 1024 + 1200
private def wRsp : Val := 0x400008#64
private def wRet : Val := 0x400000#64
private def wArgs : Args := ⟨0x200080,0x210000,0x200080,0x320000,1,1⟩
private def wShaBytes : ByteArray := ByteArray.mk Crypto.X86_64.image

private theorem wShaBytes_size : wShaBytes.size = 1200 := by
  change Crypto.X86_64.image.size = 1200
  exact shaImage_size

private theorem wShaBytes_getElem (i : Nat) (hi : i < 1200) :
    wShaBytes[i]'(by rw [wShaBytes_size]; exact hi) = Crypto.X86_64.image[i]'(by rw [shaImage_size]; exact hi) :=
  rfl

private theorem canon_lt47 (x : Val) (hlt : x.toNat < 2 ^ 47) : canonical x = true := by
  have hsh : x >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rfl
  simp [canonical, hsh]

private def mkDualCodeMem (b1 : Val) (c1 : ByteArray) (b2 : Val) (c2 : ByteArray) : Mem :=
  { bytes :=
      (List.finRange c1.size).map (fun j => (b1 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c1[j.val].toNat)) ++
      (List.finRange c2.size).map (fun j => (b2 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c2[j.val].toNat)) }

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

private theorem mkDualCodeMem_bytesLoaded :
    bytesLoaded (linkedBytes 966#64) wBase
      ((mkDualCodeMem wBase (linkedBytes 966#64) wShaBase wShaBytes).writeSize .q wRsp wRet) := by
  have hfit1 : wBase.toNat + (linkedBytes 966#64).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hload0 : bytesLoaded (linkedBytes 966#64) wBase
      (mkDualCodeMem wBase (linkedBytes 966#64) wShaBase wShaBytes) := by
    refine ⟨hfit1, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 70 := by simpa [linkedBytes_size] using k.isLt
      have hk64 : k.val < 2 ^ 64 := by omega
      apply canon_lt47
      have h0 : (0x100000#64 : Val).toNat = 0x100000 := rfl
      change (0x100000#64 + BitVec.ofNat 64 k.val).toNat < 2 ^ 47
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [Mem.read, mkDualCodeMem, List.find?_append]
      rw [find?_finRange_bytes_mem hfit1 _ k (List.mem_finRange k)]
      simp
  apply bytesLoaded_preserved _ _ _ _ hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  have hlt : (p - wBase).toNat < 70 := by simpa [linkedBytes_size] using hp
  change (p - 0x100000#64).toNat < 70 at hlt
  change (0x400008#64 : Val).toNat ≤ p.toNat at h1
  change p.toNat < (0x400008#64 : Val).toNat + 8 at h2
  bv_omega

private theorem mkDualCodeMem_imageLoaded :
    Crypto.X86_64.ImageLoaded wShaBase
      ((mkDualCodeMem wBase (linkedBytes 966#64) wShaBase wShaBytes).writeSize .q wRsp wRet) := by
  have hfit1 : wBase.toNat + (linkedBytes 966#64).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hfit2 : wShaBase.toNat + wShaBytes.size ≤ 2 ^ 64 := by
    have hs0 : wShaBase.toNat = 0x100400 := rfl
    rw [hs0, wShaBytes_size]; decide
  have hload0 : Crypto.X86_64.ImageLoaded wShaBase
      (mkDualCodeMem wBase (linkedBytes 966#64) wShaBase wShaBytes) := by
    intro i hi
    have hi1200 : i < 1200 := by rw [← shaImage_size]; exact hi
    have hi' : i < wShaBytes.size := by rw [wShaBytes_size]; exact hi1200
    let k : Fin wShaBytes.size := ⟨i, hi'⟩
    simp only [Mem.read, mkDualCodeMem, List.find?_append]
    have hnone : ((List.finRange (linkedBytes 966#64).size).map
        (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes 966#64)[j.val].toNat))).find?
        (fun p => p.1 == wShaBase + BitVec.ofNat 64 i) = none := by
      rw [List.find?_eq_none]
      rintro ⟨a, v⟩ hm hbeq
      simp only [List.mem_map, List.mem_finRange, true_and] at hm
      rcases hm with ⟨j, hj⟩
      have ha : a = wBase + BitVec.ofNat 64 j.val := congrArg Prod.fst hj.symm
      rw [beq_iff_eq] at hbeq
      rw [ha] at hbeq
      have hj70 : j.val < 70 := by simpa [linkedBytes_size] using j.isLt
      have hj64 : j.val < 2 ^ 64 := by omega
      have hi64 : i < 2 ^ 64 := by omega
      have hb0 : (wBase : Val).toNat = 0x100000 := rfl
      have hs0 : (wShaBase : Val).toNat = 0x100400 := rfl
      have heq := congrArg BitVec.toNat hbeq
      rw [BitVec.toNat_add, BitVec.toNat_add, hb0, hs0,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hi64,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega
    rw [hnone]
    rw [find?_finRange_bytes_mem hfit2 (List.finRange wShaBytes.size) k (List.mem_finRange k)]
    have helem : (wShaBytes[k.val]).toNat = (Crypto.X86_64.image[i]!).toNat := by
      rw [getElem!_pos Crypto.X86_64.image i hi]
      exact congrArg UInt8.toNat (wShaBytes_getElem i hi1200)
    simp [helem]
  apply imageLoaded_preserved _ _ _ (by rw [shaImage_size]; decide) hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  have hs0 : wShaBase.toNat = 0x100400 := rfl
  have hr0 : wRsp.toNat = 0x400008 := rfl
  have hlt1 : 0x100400 ≤ p.toNat := by rw [← hs0]; exact hp.1
  have hlt2 : p.toNat < 0x100400 + 1200 := by
    have := hp.2; dsimp only [Crypto.X86_64.imageRegion] at this; rw [hs0, shaImage_size] at this; exact this
  rw [hr0] at h1 h2
  omega

private def wOriginal : Mem :=
  (mkDualCodeMem wBase (linkedBytes 966#64) wShaBase wShaBytes).writeSize .q wRsp wRet

private def wFront : Val := 0x100270#64
private def wMapped : Mem :=
  { bytes := (List.finRange imageBytes.size).map
      (fun j => (wFront + BitVec.ofNat 64 j.val, BitVec.ofNat 8 imageBytes[j.val].toNat)) ++ wOriginal.bytes }

private theorem frontLoaded : bytesLoaded imageBytes wFront wMapped := by
  have fit : wFront.toNat + imageBytes.size ≤ 2^64 := by rw [bodySize];decide
  refine ⟨fit,fun k => ⟨?_,?_⟩⟩
  · apply canon_lt47
    have hk : k.val < 303 := k.isLt
    change (0x100270#64 + BitVec.ofNat 64 k.val).toNat < 2^47
    bv_omega
  · simp only [Mem.read,wMapped,List.find?_append]
    rw [find?_finRange_bytes_mem fit _ k (List.mem_finRange k)]
    simp

private theorem mapped (p : Val) (hp : p.toNat < 0x100270 ∨ 0x100270+303 ≤ p.toNat) :
    wMapped.read p = wOriginal.read p := by
  have none : ((List.finRange imageBytes.size).map
      (fun j => (wFront + BitVec.ofNat 64 j.val, BitVec.ofNat 8 imageBytes[j.val].toNat))).find?
        (fun x => x.1 == p) = Option.none := by
    rw [List.find?_eq_none]
    rintro ⟨a,v⟩ hm eq
    obtain ⟨k,_,hk⟩ := List.mem_map.mp hm
    have ha : a = wFront + BitVec.ofNat 64 k.val := congrArg Prod.fst hk.symm
    have he : a = p := beq_iff_eq.mp eq
    rw [← he,ha] at hp
    have bound : k.val < 303 := k.isLt
    unfold wFront at hp
    bv_omega
  simp only [Mem.read,wMapped,List.find?_append,none]
  rfl

private def zdata : ByteArray :=
  ByteArray.mk (Array.ofFn fun j : Fin 1280 => MerkleZeros.rootByte j.val)
private theorem zsize : zdata.size = 1280 := Array.size_ofFn
private def zbase := addr wArgs.zeros
private def filled : Mem :=
  { bytes := (List.finRange zdata.size).map
      (fun j => (zbase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 zdata[j.val].toNat)) ++ wMapped.bytes }

private theorem filledSame (p : Val) (hp : p.toNat < 0x210000 ∨ 0x210000+1280 ≤ p.toNat) :
    filled.read p = wMapped.read p := by
  have none : ((List.finRange zdata.size).map
      (fun j => (zbase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 zdata[j.val].toNat))).find?
        (fun x => x.1 == p) = Option.none := by
    rw [List.find?_eq_none]
    rintro ⟨a,v⟩ hm eq
    obtain ⟨k,_,hk⟩ := List.mem_map.mp hm
    have ha : a = zbase + BitVec.ofNat 64 k.val := congrArg Prod.fst hk.symm
    have he : a = p := beq_iff_eq.mp eq
    rw [← he,ha] at hp
    have bound : k.val < 1280 := by rw [← zsize];exact k.isLt
    change (0x210000#64 + BitVec.ofNat 64 k.val).toNat < 0x210000 ∨
      0x210000+1280 ≤ (0x210000#64 + BitVec.ofNat 64 k.val).toNat at hp
    bv_omega
  simp only [Mem.read,filled,List.find?_append,none]
  rfl

private def wMem : Mem := filled.writeSize .q (addr wArgs.depth) (addr wArgs.count)

private theorem countApart (p : Val) (hp : p.toNat < 0x200080 ∨ 0x200088 ≤ p.toNat) :
    wMem.read p = filled.read p := by
  unfold wMem
  rw [Mem.writeSize, Size.bytes]
  apply writeSize_q_unchanged _ _ _ (by unfold Fits wArgs; decide)
  change ¬(0x200080 ≤ p.toNat ∧ p.toNat < 0x200088)
  omega

private theorem witnessLengthApart (p : Val) (hp : p.toNat < 0x200080 ∨ 0x210000+1280 ≤ p.toNat) :
    wMem.read p = wMapped.read p :=
  (countApart p (by omega)).trans (filledSame p (by omega))

private theorem zerosLoaded : MerkleZeros.ZeroRoots wMem.read wArgs.zeros := by
  intro i hi
  let k : Fin zdata.size := ⟨i,by rw [zsize];exact hi⟩
  have fit : zbase.toNat + zdata.size ≤ 2^64 := by rw [zsize];decide
  have hp : (addr (wArgs.zeros+i)).toNat = 0x210000+i := by
    simp only [addr,wArgs,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 0x210000+i < 2^64)]
  unfold byteAt
  rw [countApart _ (Or.inr (by omega))]
  have loc : addr (wArgs.zeros+i) = zbase + BitVec.ofNat 64 k.val := BitVec.ofNat_add _ _
  rw [loc]
  simp only [Mem.read,filled,List.find?_append]
  rw [find?_finRange_bytes_mem fit _ k (List.mem_finRange k)]
  have val : zdata[k.val] = MerkleZeros.rootByte i := by
    change (Array.ofFn fun j : Fin 1280 => MerkleZeros.rootByte j.val)[i]'(by rw [Array.size_ofFn];exact hi) = _
    rw [Array.getElem_ofFn]
  simp
  exact val

private def wRegs : Regs :=
  ((((Regs.set default .rsp wRsp).set .rdi (addr wArgs.tree)).set .rsi (addr wArgs.zeros)).set
    .rdx (addr wArgs.depth)).set .rcx (addr wArgs.out)

private def wCpu : Cpu :=
  { rip := wFront
    regs := wRegs
    flags := { df := false }
    mem := wMem }

private def wTail : Env :=
  { base := wBase
    textSize := wTextSize
    fetch := fetchWithSha (fetchAt (linkedBytes 966#64) (shaOps 966#64) wBase) wShaBase
    loaded := fun mem => bytesLoaded (linkedBytes 966#64) wBase mem ∧ Crypto.X86_64.ImageLoaded wShaBase mem
    valid := True
    calleeName := fun p => if p = wShaBase then "crypto_sha256" else if p = wBase then "lantern_sr_hash" else ""
    cpu := wCpu
    authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
    bound := 528
    entryOffset := 0 }

private def wEnv : Env :=
  { wTail with
    entryOffset := 624
    bound := 784
    fetch := fetch wTail
    loaded := fun mem => bytesLoaded imageBytes wFront mem ∧ tailLoaded wTail mem }

private def wMemory : Lantern.Reference.Memory := fun p => wMem.read p

end Witness


theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv,wMemory,wArgs,?_,?_⟩
  · change Entry wMemory wArgs
    have count : u64At wMemory wArgs.depth = wArgs.count := by
      change u64At wMem.read wArgs.depth = wArgs.count
      unfold u64At wMem Mem.writeSize Size.bytes
      exact readLE_write8 _ wArgs.depth (addr wArgs.count) (by unfold Fits;decide)
    refine ⟨?_,?_,?_,?_,by decide,by decide,by decide,by decide,?_,?_,?_,count,count,by decide,zerosLoaded⟩
    all_goals simp only [Fits,Apart,wArgs]; decide
  · change admitted wEnv wMemory wArgs
    refine ⟨⟨rfl,by decide,?_,rfl,rfl,rfl⟩,?_,rfl⟩
    · refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, ?_, rfl, rfl⟩
      intro p hp
      apply canon_lt47
      change (Crypto.X86_64.imageRegion wShaBase).Contains p at hp
      have hs0 : wShaBase.toNat = 0x100400 := rfl
      have h2 := hp.2
      dsimp only [Crypto.X86_64.imageRegion] at h2
      rw [hs0, shaImage_size] at h2
      omega
    · refine
        { valid := trivial
          loaded := ?_
          live := rfl
          pc := rfl
          memory := fun _ => rfl
          argCount := by simp [argsList]
          argFit := by simp [argsList, wArgs]
          argValues := ?_
          direction := rfl
          aligned := by decide
          stackFits := by decide
          returnCanonical := ?_
          stackApart := ?_
          dataApart := ?_
          codePerm := fun _ _ => ⟨trivial, trivial⟩
          stackPerm := fun _ _ => ⟨trivial, trivial⟩
          readPerm := fun _ _ => trivial
          writePerm := fun _ _ => ⟨trivial, trivial⟩ }
      · refine ⟨bytesLoaded_preserved _ _ _ _ frontLoaded ?_,
          bytesLoaded_preserved _ _ _ _ mkDualCodeMem_bytesLoaded ?_,
          imageLoaded_preserved _ _ _ (by rw [shaImage_size];decide) mkDualCodeMem_imageLoaded ?_⟩
        · intro p hp
          apply witnessLengthApart
          rw [bodySize] at hp
          change (p - 0x100270#64).toNat < 303 at hp
          left;bv_omega
        · intro p hp
          rw [linkedBytes_size] at hp
          change (p - 0x100000#64).toNat < 70 at hp
          exact (witnessLengthApart p (Or.inl (by bv_omega))).trans (mapped p (Or.inl (by bv_omega)))
        · intro p hp
          have h1 : 0x100400 ≤ p.toNat := hp.1
          have h2 := hp.2
          dsimp only [Crypto.X86_64.imageRegion] at h2
          rw [show (shaAddress wTail).toNat = 0x100400 from rfl,shaImage_size] at h2
          exact (witnessLengthApart p (Or.inl (by omega))).trans (mapped p (Or.inr (by omega)))
      · intro i hi
        simp only [argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          simp [wEnv, wTail, wCpu, wRegs, sysvArgRegs, argsList, Regs.get, Regs.set]
      · have hret_read : wMem.readSize .q wRsp = wRet := by
          apply BitVec.eq_of_toNat_eq
          have h1 : (wMem.readSize .q (addr wRsp.toNat)).toNat = u64At wMem.read wRsp.toNat :=
            readSize_q_u64At wMem wMem.read wRsp.toNat (fun _ => rfl) (by unfold Fits; decide)
          have h2 : u64At wMem.read wRsp.toNat = wRet.toNat := by
            have hSame : wMem.readN wRsp 8 = wOriginal.readN wRsp 8 := by
              apply Mem.readN_congr
              intro i hi
              refine (witnessLengthApart _ ?_).trans (mapped _ (Or.inr (by unfold wRsp; bv_omega)))
              right
              change 0x210000+1280 ≤ (0x400008#64 + BitVec.ofNat 64 i).toNat
              bv_omega
            have hOld := readSize_q_u64At wOriginal wOriginal.read wRsp.toNat
              (fun _ => rfl) (by unfold Fits; decide)
            have hOldRead : u64At wOriginal.read wRsp.toNat = wRet.toNat := by
              unfold u64At wOriginal Mem.writeSize Size.bytes
              exact readLE_write8 _ wRsp.toNat wRet (by unfold Fits; decide)
            rw [← h1, ← hOldRead, ← hOld]
            exact congrArg BitVec.toNat hSame
          change (wMem.readSize .q (addr wRsp.toNat)).toNat = wRet.toNat
          exact h1.trans h2
        change canonical (wMem.readSize .q wRsp) = true
        rw [hret_read]
        decide
      · intro p hstk
        change (p - (wRsp + 8#64 - 784#64)).toNat < 784 at hstk
        have hp_range : 0x3ffd00 ≤ p.toNat ∧ p.toNat < 0x400010 := by
          change (p - (0x400008#64 + 8#64 - 784#64)).toNat < 784 at hstk
          bv_omega
        refine ⟨?_, ?_, ?_⟩
        · intro hcd
          change (p - wBase).toNat < wTextSize at hcd
          change (p - 0x100000#64).toNat < 1024 + 1200 at hcd
          bv_omega
        · simp only [Readable,Within,wArgs];omega
        · simp only [Writable,Within,wArgs];omega
      · intro p hw hcd
        change Writable wArgs p at hw
        change (p - 0x100000#64).toNat < 1024 + 1200 at hcd
        simp only [Writable,Within,wArgs] at hw
        bv_omega

end Lantern.X86_64.MerkleRoot
