import LanternProofs.X86_64.StorePrune.Public

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
set_option linter.unusedSimpArgs false

private def witness : Mem :=
  { bytes := [(0x2000000,240),
    (0x2000001,10),
    (0x2000108,176),
    (0x2000109,8),
    (0x2000110,1),
    (0x2000118,240),
    (0x2000119,10),
    (0x2000900,255),
    (0x2000901,255),
    (0x2000902,255),
    (0x2000903,255),
    (0x2000904,255),
    (0x2000905,255),
    (0x2000906,255),
    (0x2000907,255),
    (0x2400000,32),
    (0x2400002,16)] }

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

private def sample : Args := ⟨.mainnet,0x2000000,0x2400000,2800,1048608,1,2800,0⟩

private theorem sampleAway (p : Val) (hp : 0x2000 ≤ p.toNat) :
    sampleMem.read p = witness.read p := by
  have away := mkCodeMem_find?_none 0x1000 (imageBytes .mainnet) p (by
    intro k eq
    have : k.val < 436 := by exact Nat.lt_of_lt_of_eq k.isLt (bodySize _)
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
    change 0x2000 ≤ (4096 + k.val % 2^64) % 2^64 at hp
    omega)
  simp only [Mem.read,sampleMem,List.find?_append,away]
  simp

private theorem validSample : Entry sampleMem.read sample := by
  refine ⟨by unfold Fits;decide, by unfold Fits;decide, rfl,rfl,by unfold Apart;decide,
    by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide,?_,?_⟩
  · intro i hi
    have : i = 0 := by change i < 1 at hi;omega
    subst i
    exact Or.inl rfl
  · intro i hi
    have : i = 0 := by change i < 1 at hi;omega
    subst i
    exact Or.inr (by decide)

private theorem bounds (p : Val) (hp : Readable sample p ∨ Writable sample p) :
    0x2000000 ≤ p.toNat := by
  simp only [sample,Readable,Writable,Changed,base,fixed,StoreSize.fixedBytes,stride,
    StoreSize.stride_mainnet,Within,table,boundary,required,Nat.not_lt_zero,false_and,exists_false,or_false] at hp
  omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args := sample
  let mem := sampleMem
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.store)).set .rsi (addr args.scratch)).set .rsp 0x10008 }
  let demo : Setup := ⟨base,.mainnet,c,⟨fun _ => True, fun _ => True, fun _ => True⟩⟩
  let e := demo.env
  have ent : Entry mem.read args := validSample
  have hload : bytesLoaded (imageBytes .mainnet) base mem := by
    have h := mkCodeMem_bytesLoaded base (imageBytes .mainnet)
      (by rw [bodySize]; decide) (by rw [bodySize]; decide)
    refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
    have small : k.val < 436 := Nat.lt_of_lt_of_eq k.isLt (bodySize _)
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
  have hstack (q : Val) (h : stack e q) : 0xffb0 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 96#64)).toNat < 96 at h
    rw [show (0x10008#64 + 8 - 96#64 : Val) = 0xffb0#64 from rfl] at h
    bv_omega
  have text (q : Val) (h : code e q) : 0x1000 ≤ q.toNat ∧ q.toNat < 0x2000 := by
    change (q - 0x1000#64).toNat < 436 at h
    bv_omega
  refine ⟨demo,mem.read,args,ent,rfl,by unfold Fits;decide,?_,?_,?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := rfl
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
      simp only [argsList,args,sample,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega
    · intro i hi
      change i < 2 at hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => omega
    · intro p hp
      have := hstack p hp
      refine ⟨fun hc => ?_,?_,?_⟩
      · have := text p hc;omega
      · intro h
        have := bounds p (.inl h);omega
      · intro h
        have := bounds p (.inr h);omega
    · intro p hp hc
      have := text p hc
      have := bounds p (.inr hp);omega
  · intro p hp
    change Within 0x2400000 1048608 p at hp
    unfold Within at hp
    exact ⟨fun h => by have := hstack p h;omega, fun h => by have := text p h;omega⟩
  · intro p hp h
    change Within 0x2000000 2800 p at hp
    unfold Within at hp
    have := text p h;omega

end Lantern.Proofs.X86_64.StorePrune
