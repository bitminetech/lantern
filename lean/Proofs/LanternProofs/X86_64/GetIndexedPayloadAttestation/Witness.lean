import LanternProofs.PayloadIndexSample
import LanternProofs.PayloadIndexSchedule
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Equal

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

private def witness : Mem := {bytes := [(0x2030000,40),(0x2030001,1)]}

private theorem mkCodeMem_find?_none (base : Val) (bytes : ByteArray) (p : Val)
    (hp : ∀ k : Fin bytes.size, base + BitVec.ofNat 64 k.val ≠ p) :
    (mkCodeMem base bytes).bytes.find? (fun x => x.1 == p) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [mkCodeMem, List.mem_map, List.mem_finRange] at hx
  rcases hx with ⟨k, _, rfl⟩
  simp [hp k]



private abbrev sortBytes := Lantern.X86_64.SortU64.imageBytes

private def sampleMem : Mem :=
  { bytes := witness.bytes ++ (mkCodeMem 0x4000 (imageBytes .minimal)).bytes ++
      (mkCodeMem 0x1080 sortBytes).bytes }

private theorem sampleAway (p : Val) (hp : 0x5000 ≤ p.toNat) :
    sampleMem.read p = witness.read p := by
  have away := mkCodeMem_find?_none 0x4000 (imageBytes .minimal) p (by
    intro k eq
    have : k.val < 265 := Nat.lt_of_lt_of_eq k.isLt (bodySize _)
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
    change 20480 ≤ (16384 + k.val % 2^64) % 2^64 at hp
    omega)
  have away' := mkCodeMem_find?_none 0x1080 sortBytes p (by
    intro k eq
    have : k.val < 115 := k.isLt
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
    change 20480 ≤ (4224 + k.val % 2^64) % 2^64 at hp
    omega)
  simp only [Mem.read,sampleMem,List.find?_append,away,away']
  simp

private theorem sampleSize : u64At sampleMem.read (0x2000000+196608) = 296 := by
  have e : u64At sampleMem.read (0x2000000+196608) = u64At witness.read (0x2000000+196608) := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro j hj
    apply sampleAway
    have := AddBuilderToRegistry.atByte (show Fits (0x2000000+196608) 8 by unfold Fits;decide) hj
    unfold Within at *
    omega
  rw [e]
  decide

private theorem codeMem : bytesLoaded (imageBytes .minimal) 0x4000 sampleMem := by
  have h := mkCodeMem_bytesLoaded 0x4000 (imageBytes .minimal)
    (by rw [bodySize];decide) (by rw [bodySize];decide)
  refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
  have small : k.val < 265 := Nat.lt_of_lt_of_eq k.isLt (bodySize _)
  have bound : ((0x4000:Val)+addr k.val).toNat < 0x5000 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    change (16384+k.val%2^64)%2^64 < 20480;omega
  have miss : witness.bytes.find? (fun x => x.1 == (0x4000:Val) + addr k.val) = none := by
    rw [List.find?_eq_none]
    intro x hx
    have hw : ∀ y ∈ witness.bytes, 0x2000000 ≤ y.1.toNat := by decide
    have := hw _ hx
    intro eq
    rw [beq_iff_eq.mp eq] at this
    omega
  have away := mkCodeMem_find?_none 0x1080 sortBytes ((0x4000:Val)+addr k.val) (by
    intro l eq
    have : l.val < 115 := l.isLt
    have nz := congrArg BitVec.toNat eq
    change (4224+l.val%2^64)%2^64 = (16384+k.val%2^64)%2^64 at nz
    omega)
  unfold addr at miss away
  simp only [sampleMem,Mem.read,List.find?_append,miss,away,Option.none_or,Option.or_none]
  exact (h.2 k).2

private theorem sortMem : bytesLoaded sortBytes 0x1080 sampleMem := by
  have sz : sortBytes.size = 115 := by decide
  have h := mkCodeMem_bytesLoaded 0x1080 sortBytes (by rw [sz];decide) (by rw [sz];decide)
  refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
  have small : k.val < 115 := k.isLt
  have bound : ((0x1080:Val)+addr k.val).toNat < 0x2000 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    change (4224+k.val%2^64)%2^64 < 8192;omega
  have miss : witness.bytes.find? (fun x => x.1 == (0x1080:Val) + addr k.val) = none := by
    rw [List.find?_eq_none]
    intro x hx
    have hw : ∀ y ∈ witness.bytes, 0x2000000 ≤ y.1.toNat := by decide
    have := hw _ hx
    intro eq
    rw [beq_iff_eq.mp eq] at this
    omega
  have away := mkCodeMem_find?_none 0x4000 (imageBytes .minimal) ((0x1080:Val)+addr k.val) (by
    intro l eq
    have : l.val < 265 := Nat.lt_of_lt_of_eq l.isLt (bodySize _)
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at bound
    change (16384+l.val%2^64)%2^64 < 8192 at bound;omega)
  unfold addr at miss away
  simp only [sampleMem,Mem.read,List.find?_append,miss,away,Option.none_or]
  exact (h.2 k).2

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x4000
  let args := sampleArgs sampleMem.read 0x2000000
  let mem := sampleMem
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.vote)).set .rdx
      (addr args.config)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, linkedFetch args base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := sampleEntry _ (by decide) rfl sampleSize
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  have text (q : Val) (h : code e q) : 0x4000 ≤ q.toNat ∧ q.toNat < 0x5000 := by
    change (q - 0x4000#64).toNat < 265 at h
    bv_omega

  have loc : childBase e = 0x1080 := by change (0x4000 : Val) - 12160 = 0x1080;decide
  have placed : bytesLoaded sortBytes (childBase e) sampleMem := by rw [loc];exact sortMem
  have sep : ∀ p, code (child e e.cpu) p → ¬Writable args p ∧ ¬stack e p := by
    intro p hc
    change (p - childBase e).toNat < 115 at hc
    rw [loc] at hc
    have low : p.toNat < 8192 := by bv_omega
    exact ⟨fun hw => by have := sampleWrite p hw;omega,fun hs => by have := hstack p hs;omega⟩
  refine ⟨e,mem.read,args,ent,⟨bodySize .minimal,rfl,rfl,rfl,rfl,placed,fun _ _ => ⟨trivial,trivial⟩,sep⟩,?_,rfl⟩
  · refine { valid := trivial
             loaded := codeMem
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by
               change canonical (sampleMem.readSize .q 0x10008) = true
               have same : sampleMem.readSize .q 0x10008 = witness.readSize .q 0x10008 := by
                 unfold Mem.readSize
                 apply Mem.readN_congr; intro j hj; change j < 8 at hj
                 apply sampleAway;rw [BitVec.toNat_add,BitVec.toNat_ofNat]
                 change 20480 ≤ (65544+j%2^64)%2^64
                 omega
               rw [same];decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial,trivial⟩
             stackPerm := fun _ _ => ⟨trivial,trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial,trivial⟩ }
    · intro x hx
      simp only [argsList,args,sampleArgs,fixture,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega
    · intro i hi
      change i < 4 at hi
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega
    · intro p hp
      have := hstack p hp
      refine ⟨fun hc => ?_,?_,?_⟩
      · have := text p hc;omega

      · intro r;have := sampleBounds p r;omega
      · intro w;have := sampleWrite p w;omega
    · intro p hp hc
      have := text p hc
      have := sampleWrite p hp
      omega

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
