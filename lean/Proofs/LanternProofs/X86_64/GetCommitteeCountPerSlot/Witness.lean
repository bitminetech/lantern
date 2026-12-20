import LanternProofs.GetCommitteeCountPerSlot.Sample
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Fetch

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



set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

private def loc : Layout := ⟨0x82000000,128,256,384,576,896,1536 + 1200⟩

private theorem ordered : Ordered loc .minimal := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> first | decide | unfold Fits;decide
private theorem targets : Targets loc .minimal := by
  refine ⟨?_,?_,?_⟩ <;> unfold lantern_get_seed.SignedRel32 <;> decide

private theorem find?_finRange_bytes_mem {bytes : ByteArray} {base : Val}
    (hfit : base.toNat + bytes.size ≤ 2 ^ 64)
    (ks : List (Fin bytes.size)) (k : Fin bytes.size) (hk : k ∈ ks) :
    (ks.map (fun j => (base + BitVec.ofNat 64 j.val, BitVec.ofNat 8 bytes[j.val].toNat))).find?
      (fun p => p.1 == base + BitVec.ofNat 64 k.val) =
      some (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bytes[k.val].toNat) := by
  induction ks with
  | nil => cases hk
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases heq : hd = k
    · subst heq; simp
    · have hne : (base + BitVec.ofNat 64 hd.val == base + BitVec.ofNat 64 k.val) = false := by
        rw [beq_eq_false_iff_ne]; intro ht; apply heq; apply Fin.ext
        have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp ht)
        have ha : hd.val < 2 ^ 64 := by have := hd.isLt; omega
        have hk' : k.val < 2 ^ 64 := by have := k.isLt; omega
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk'] at h1
        exact h1
      rw [hne]; exact ih (List.mem_of_ne_of_mem (Ne.symm heq) hk)

private theorem find?_finRange_bytes_none {bytes : ByteArray} {base p : Val}
    (hfit : base.toNat + bytes.size ≤ 2 ^ 64)
    (hout : p.toNat < base.toNat ∨ base.toNat + bytes.size ≤ p.toNat)
    (ks : List (Fin bytes.size)) :
    (ks.map (fun j => (base + BitVec.ofNat 64 j.val, BitVec.ofNat 8 bytes[j.val].toNat))).find?
      (fun x => x.1 == p) = none := by
  induction ks with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    have hne : (base + BitVec.ofNat 64 hd.val == p) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h1 := congrArg BitVec.toNat heq
      have hlt : hd.val < bytes.size := hd.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    rw [hne]; exact ih

private theorem canon_lt47 (x : Val) (hlt : x.toNat < 2 ^ 47) : canonical x = true := by
  have hsh : x >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
  simp [canonical, hsh]


open lantern_get_seed (dispMix dispSha dispCrypto mixBytes shaShortBytes)

private def addText (b : Val) (t : ByteArray) (m : Mem) : Mem :=
  {bytes := (List.finRange t.size).map (fun j =>
    (b + BitVec.ofNat 64 j.val,BitVec.ofNat 8 t[j.val].toNat)) ++ m.bytes}

private theorem loadedAdd (b : Val) (t : ByteArray) (m : Mem)
    (h : b.toNat + t.size ≤ 2^47) : bytesLoaded t b (addText b t m) := by
  have fit : b.toNat + t.size ≤ 2^64 := by omega
  refine ⟨fit,fun k => ⟨?_,?_⟩⟩
  · apply canon_lt47
    have := k.isLt
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [Mem.read,addText,List.find?_append]
    rw [find?_finRange_bytes_mem fit _ k (List.mem_finRange k)]
    simp

private theorem readBefore {b : Val} {t : ByteArray} {m : Mem} {p : Val}
    (h : b.toNat + t.size ≤ 2^47) (low : p.toNat < b.toNat) :
    (addText b t m).read p = m.read p := by
  have fit : b.toNat + t.size ≤ 2^64 := by omega
  simp only [Mem.read,addText,List.find?_append,find?_finRange_bytes_none fit (.inl low)]
  rfl

private theorem keepLoaded {b q : Val} {t u : ByteArray} {m : Mem}
    (h : b.toNat + t.size ≤ 2^47) (low : q.toNat + u.size ≤ b.toNat)
    (w : bytesLoaded u q m) : bytesLoaded u q (addText b t m) := by
  refine ⟨w.1,fun k => ⟨(w.2 k).1,?_⟩⟩
  refine (readBefore h ?_).trans (w.2 k).2
  have := k.isLt
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

private def au : Authority := ⟨fun _ => True,fun _ => True,fun _ => True⟩
private def se := seedBase loc default au
private def initial : Mem := {bytes := [(0x81000001,32),(0x81001129,32),(0x81003000,24),(0x81003002,16),(0x8180000b,132)]}

private def bmix : Val := 0x82000000
private def tmix : ByteArray := mixBytes .minimal
private def mmix := addText bmix tmix initial
private theorem lmix : tmix.size = 40 := lantern_get_seed.mixBytes_size .minimal
private theorem fmix : bmix.toNat + tmix.size ≤ 2^47 := by rw [lmix];decide
private def bshort : Val := 0x82000080
private def tshort : ByteArray := shaShortBytes (dispCrypto se)
private def mshort := addText bshort tshort mmix
private theorem lshort : tshort.size = 69 := lantern_get_seed.shaShortLinkedBytes_size (dispCrypto se)
private theorem fshort : bshort.toNat + tshort.size ≤ 2^47 := by rw [lshort];decide
private def bseed : Val := 0x82000100
private def tseed : ByteArray := lantern_get_seed.linkedBytes .minimal (dispMix se) (dispSha se)
private def mseed := addText bseed tseed mshort
private theorem lseed : tseed.size = 105 := lantern_get_seed.linkedBytes_size .minimal (dispMix se) (dispSha se)
private theorem fseed : bseed.toNat + tseed.size ≤ 2^47 := by rw [lseed];decide
private def bkey : Val := 0x82000180
private def tkey : ByteArray := lantern_committee_key.imageBytes .minimal
private def mkey := addText bkey tkey mseed
private theorem lkey : tkey.size = 166 := by decide +kernel
private theorem fkey : bkey.toNat + tkey.size ≤ 2^47 := by rw [lkey];decide
private def bfind : Val := 0x82000240
private def tfind : ByteArray := Lantern.X86_64.CommitteeFind.imageBytes
private def mfind := addText bfind tfind mkey
private theorem lfind : tfind.size = 189 := by decide +kernel
private theorem ffind : bfind.toNat + tfind.size ≤ 2^47 := by rw [lfind];decide
private def bcount : Val := 0x82000380
private def tcount : ByteArray := linkedBytes .minimal (deltas loc .minimal)
private def mcount := addText bcount tcount mfind
private theorem lcount : tcount.size = 515 := bodySize .minimal (deltas loc .minimal)
private theorem fcount : bcount.toNat + tcount.size ≤ 2^47 := by rw [lcount];decide
private def bcrypto : Val := 0x82000600
private def tcrypto : ByteArray := ByteArray.mk Crypto.X86_64.image
private def mcrypto := addText bcrypto tcrypto mcount
private theorem lcrypto : tcrypto.size = 1200 := lantern_get_seed.shaImage_size
private theorem fcrypto : bcrypto.toNat + tcrypto.size ≤ 2^47 := by rw [lcrypto];decide

private theorem low (p : Val) (hp : p.toNat < 0x82000000) :
    mcrypto.read p = initial.read p := by
  rw [mcrypto,readBefore fcrypto (by change p.toNat < 0x82000600;omega)]
  rw [mcount,readBefore fcount (by change p.toNat < 0x82000380;omega)]
  rw [mfind,readBefore ffind (by change p.toNat < 0x82000240;omega)]
  rw [mkey,readBefore fkey (by change p.toNat < 0x82000180;omega)]
  rw [mseed,readBefore fseed (by change p.toNat < 0x82000100;omega)]
  rw [mshort,readBefore fshort (by change p.toNat < 0x82000080;omega)]
  rw [mmix,readBefore fmix (by change p.toNat < 0x82000000;omega)]

private theorem mixLoaded : bytesLoaded tmix bmix mcrypto := by
  refine keepLoaded fcrypto (by rw [lmix];decide) ?_
  refine keepLoaded fcount (by rw [lmix];decide) ?_
  refine keepLoaded ffind (by rw [lmix];decide) ?_
  refine keepLoaded fkey (by rw [lmix];decide) ?_
  refine keepLoaded fseed (by rw [lmix];decide) ?_
  refine keepLoaded fshort (by rw [lmix];decide) ?_
  exact loadedAdd _ _ _ fmix

private theorem shortLoaded : bytesLoaded tshort bshort mcrypto := by
  refine keepLoaded fcrypto (by rw [lshort];decide) ?_
  refine keepLoaded fcount (by rw [lshort];decide) ?_
  refine keepLoaded ffind (by rw [lshort];decide) ?_
  refine keepLoaded fkey (by rw [lshort];decide) ?_
  refine keepLoaded fseed (by rw [lshort];decide) ?_
  exact loadedAdd _ _ _ fshort

private theorem seedLoaded : bytesLoaded tseed bseed mcrypto := by
  refine keepLoaded fcrypto (by rw [lseed];decide) ?_
  refine keepLoaded fcount (by rw [lseed];decide) ?_
  refine keepLoaded ffind (by rw [lseed];decide) ?_
  refine keepLoaded fkey (by rw [lseed];decide) ?_
  exact loadedAdd _ _ _ fseed

private theorem keyLoaded : bytesLoaded tkey bkey mcrypto := by
  refine keepLoaded fcrypto (by rw [lkey];decide) ?_
  refine keepLoaded fcount (by rw [lkey];decide) ?_
  refine keepLoaded ffind (by rw [lkey];decide) ?_
  exact loadedAdd _ _ _ fkey

private theorem findLoaded : bytesLoaded tfind bfind mcrypto := by
  refine keepLoaded fcrypto (by rw [lfind];decide) ?_
  refine keepLoaded fcount (by rw [lfind];decide) ?_
  exact loadedAdd _ _ _ ffind

private theorem countLoaded : bytesLoaded tcount bcount mcrypto := by
  refine keepLoaded fcrypto (by rw [lcount];decide) ?_
  exact loadedAdd _ _ _ fcount

private theorem cryptoLoaded : bytesLoaded tcrypto bcrypto mcrypto := by
  exact loadedAdd _ _ _ fcrypto

private theorem shaLoaded : Crypto.X86_64.ImageLoaded bcrypto mcrypto := by
  intro i hi
  have h := (cryptoLoaded.2 ⟨i,hi⟩).2
  rw [getElem!_pos Crypto.X86_64.image i hi]
  refine h.trans ?_
  change BitVec.ofNat 8 Crypto.X86_64.image[i].toNat = Crypto.X86_64.image[i].toBitVec
  apply BitVec.eq_of_toNat_eq; simp

private def cpu : Cpu :=
  { (default : Cpu) with
    rip := loc.entry
    regs := ((((Regs.set default .rdi (BitVec.ofNat 64 sample.state)).set .rsi
      (BitVec.ofNat 64 sample.epoch)).set .rcx (BitVec.ofNat 64 sample.scratch)).set .r8
      (BitVec.ofNat 64 sample.out)).set .rsp 0x81800008
    mem := mcrypto
    flags := { (default : Flags) with df := false }
    ms := none }

private def setup : Setup := ⟨loc,.minimal,cpu,au⟩
private theorem loaded : Loaded setup mcrypto :=
  ⟨countLoaded,keyLoaded,findLoaded,seedLoaded,mixLoaded,shortLoaded,shaLoaded⟩

private theorem seedImage : lantern_get_seed.HasCalleePreset (seedEnv loc .minimal cpu au) .minimal := by
  refine ⟨⟨by decide,by decide,by decide,by decide,
    by unfold lantern_get_seed.SignedRel32;decide,by unfold lantern_get_seed.SignedRel32;decide,
    by unfold lantern_get_seed.SignedRel32;decide⟩,rfl,by decide,by decide,by decide,?_,
    rfl,rfl,rfl,rfl,rfl⟩
  intro p hp
  apply canon_lt47
  have h := hp.2
  change p.toNat < 0x82000600 + 1200 at h
  omega

private theorem valid : Entry mcrypto.read sample := by
  apply sampleEntry
  intro p _ hi
  rw [low p (by omega)]
  by_cases h0 : p = 0x81000001
  · subst p;decide
  by_cases h1 : p = 0x81001129
  · subst p;decide
  by_cases h2 : p = 0x81003000
  · subst p;decide
  by_cases h3 : p = 0x81003002
  · subst p;decide

  have h4 : p ≠ 0x8180000b := by intro he;subst p;contradiction
  simp only [initial,Mem.read,sampleData,List.find?_cons,List.find?_nil,beq_iff_eq,
    h0,h1,h2,h3,beq_eq_false_iff_ne.mpr (Ne.symm h0),
    beq_eq_false_iff_ne.mpr (Ne.symm h1),
    beq_eq_false_iff_ne.mpr (Ne.symm h2),
    beq_eq_false_iff_ne.mpr (Ne.symm h3),
    beq_eq_false_iff_ne.mpr (Ne.symm h4),↓reduceIte]

private theorem ra : canonical (mcrypto.readSize .q 0x81800008) = true := by
  have read : ∀ i : Nat, i < 8 → mcrypto.read (0x81800008 + BitVec.ofNat 64 i) =
      initial.read (0x81800008 + BitVec.ofNat 64 i) := by
    intro i hi
    apply low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change (0x81800008 + i) % 2^64 < _
    omega
  have num := readSize_q_u64At mcrypto mcrypto.read 0x81800008 (fun _ => rfl) (by unfold Fits; decide)
  have same : u64At mcrypto.read 0x81800008 = u64At initial.read 0x81800008 := by
    apply sameRead
    intro i hi
    rw [addr,BitVec.ofNat_add]
    exact read i hi
  apply canon_lt47
  change (mcrypto.readSize .q (addr 0x81800008)).toNat < 2^47
  rw [num,same]
  decide

private theorem dataSafe (p : Val) (h : 0x81000000 ≤ p.toNat ∧ p.toNat < 0x81500000) :
    ¬stack setup.env p ∧ ¬code setup.env p := by
  change ¬(p - 0x817ffbe0).toNat < 1072 ∧ ¬(p - 0x82000000).toNat < 2736
  bv_omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨setup,mcrypto.read,sample,valid,rfl,ordered,targets,seedImage,?_,?_,?_⟩
  · refine ⟨trivial,loaded,rfl,rfl,fun _ => rfl,by decide,?_,?_,rfl,by decide,by decide,ra,
      ?_,?_,fun _ _ => ⟨trivial,trivial⟩,fun _ _ => ⟨trivial,trivial⟩,fun _ _ => trivial,
      fun _ _ => ⟨trivial,trivial⟩⟩
    · intro x hx
      simp only [argsList,sample,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega
    · intro i hi
      change i < 5 at hi
      have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
    · intro p h
      refine ⟨?_,fun r => (dataSafe p (sampleBounds p (.inl r))).1 h,
        fun w => (dataSafe p (sampleBounds p (.inr (.inl w)))).1 h⟩
      change (p - 0x817ffbe0).toNat < 1072 at h
      change ¬(p - 0x82000000).toNat < 2736
      bv_omega
    · exact fun p h => (dataSafe p (sampleBounds p (.inr (.inl h)))).2
  · exact fun p h => dataSafe p (sampleBounds p (.inr (.inr h)))
  · intro p h
    change Within 0 0 p at h
    unfold Within at h;omega

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
