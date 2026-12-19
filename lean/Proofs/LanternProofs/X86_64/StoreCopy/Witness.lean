import LanternProofs.StoreResizeSchedule
import LanternProofs.X86_64.StoreCopy.Equal

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


private def witness : Mem :=
  { bytes := [(0x2000000,176),(0x2000001,8),(0x2000108,176),(0x2000109,8),(0x2000118,176),(0x2000119,8),(0x2400800,176),(0x2400801,8)] }

private theorem mkCodeMem_find?_none (base : Val) (bytes : ByteArray) (p : Val)
    (hp : ∀ k : Fin bytes.size, base + BitVec.ofNat 64 k.val ≠ p) :
    (mkCodeMem base bytes).bytes.find? (fun x => x.1 == p) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [mkCodeMem, List.mem_map, List.mem_finRange] at hx
  rcases hx with ⟨k, _, rfl⟩
  simp [hp k]


private def sampleMem : Mem :=
  { bytes := witness.bytes ++ (mkCodeMem 0x1000 (imageBytes .mainnet)).bytes }

private def sampleArgs : Args := ⟨.mainnet,0x2000000,0x2400000,0x2400800,2224,2224,0,0,0,0,2224,2224⟩

private theorem sampleAway (p : Val) (hp : 0x2000 ≤ p.toNat) :
    sampleMem.read p = witness.read p := by
  have away := mkCodeMem_find?_none 0x1000 (imageBytes .mainnet) p (by
    intro k eq
    have : k.val < 256 := by exact Nat.lt_of_lt_of_eq k.isLt (bodySize _)
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
    change 0x2000 ≤ (4096 + k.val % 2^64) % 2^64 at hp
    omega)
  simp only [Mem.read,sampleMem,List.find?_append,away]
  simp

private theorem validSample : Entry sampleMem.read sampleArgs := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide | unfold Fits; decide | unfold Apart; decide | intro j hj; exact (Nat.not_lt_zero j hj).elim

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args := sampleArgs
  let mem := sampleMem
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.store)).set .rsi (addr args.room)).set .rdx
      (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .mainnet).size, fetchAt (imageBytes .mainnet) (instrAt .mainnet) base, bytesLoaded (imageBytes .mainnet) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := validSample
  have hload : bytesLoaded (imageBytes .mainnet) base mem := by
    have h := mkCodeMem_bytesLoaded base (imageBytes .mainnet)
      (by rw [bodySize]; decide) (by rw [bodySize]; decide)
    refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
    have small : k.val < 256 := Nat.lt_of_lt_of_eq k.isLt (bodySize _)
    have neq (v : Val) (hv : 0x2000000 ≤ v.toNat) :
        v ≠ base + BitVec.ofNat 64 k.val := by
      intro hh
      rw [hh,BitVec.toNat_add,BitVec.toNat_ofNat] at hv
      change 0x2000000 ≤ (4096 + k.val % 2^64) % 2^64 at hv
      omega
    have eq := (h.2 k).2
    have miss : witness.bytes.find? (fun x => x.1 == base + BitVec.ofNat 64 k.val) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have hw : ∀ y ∈ witness.bytes, 0x2000000 ≤ y.1.toNat := by decide
      exact fun eq => neq _ (hw _ hx) (beq_iff_eq.mp eq)
    simp only [mem,sampleMem,Mem.read,List.find?_append,miss,Option.none_or]
    exact eq
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  have text (q : Val) (h : code e q) : 0x1000 ≤ q.toNat ∧ q.toNat < 0x2000 := by
    change (q - 0x1000#64).toNat < 256 at h
    bv_omega
  refine ⟨e,mem.read,args,ent,⟨bodySize .mainnet,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
  · refine { valid := trivial
             loaded := hload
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
                 change 8192 ≤ (65544+j%2^64)%2^64
                 omega
               rw [same];decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial,trivial⟩
             stackPerm := fun _ _ => ⟨trivial,trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial,trivial⟩ }
    · intro x hx
      simp only [argsList,args,sampleArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega
    · intro i hi
      change i < 3 at hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => omega
    · intro p hp
      have := hstack p hp
      refine ⟨fun hc => ?_,?_,?_⟩
      · have := text p hc;omega
      all_goals simp only [Readable,Writable,live,StoreSize.fixedBytes,StoreSize.validatorStride,Lantern.Reference.StoreCopy.start,allocated,Nat.zero_mul,Within,args,sampleArgs];omega
    · intro p hp hc
      have := text p hc
      simp only [Writable,live,StoreSize.fixedBytes,StoreSize.validatorStride,Lantern.Reference.StoreCopy.start,allocated,Nat.zero_mul,Within,args,sampleArgs] at hp
      omega





end Lantern.Proofs.X86_64.StoreCopy
