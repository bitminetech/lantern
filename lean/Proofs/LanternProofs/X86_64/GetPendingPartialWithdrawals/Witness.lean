import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Equal

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetPendingPartialWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


private def sampleArgs : Args := ⟨.gloas,3135296,.mainnet,0x2000000,0x2400000,0x2400040,0x2400080,0x2400400,3135296,0,0,0,0,0,0,800⟩
private def witness : Mem :=
  { bytes := [(0x2000000,160),(0x2000001,215),(0x2000002,47),(0x2080128,64),(0x2080129,215),(0x208012a,47),(0x2080138,64),(0x2080139,215),(0x208013a,47),(0x2400080,32),(0x2400081,3)] }

private theorem mkCodeMem_find?_none (base : Val) (bytes : ByteArray) (p : Val)
    (hp : ∀ k : Fin bytes.size, base + BitVec.ofNat 64 k.val ≠ p) :
    (mkCodeMem base bytes).bytes.find? (fun x => x.1 == p) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [mkCodeMem, List.mem_map, List.mem_finRange] at hx
  rcases hx with ⟨k, _, rfl⟩
  simp [hp k]


private def sampleMem : Mem :=
  { bytes := witness.bytes ++ (mkCodeMem 0x1000 (imageBytes .gloas)).bytes }

private theorem sampleAway (p : Val) (hp : 0x2000 ≤ p.toNat) :
    sampleMem.read p = witness.read p := by
  have away := mkCodeMem_find?_none 0x1000 (imageBytes .gloas) p (by
    intro k eq
    have : k.val < 483 := by exact Nat.lt_of_lt_of_eq k.isLt (bodySize _)
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
    change 0x2000 ≤ (4096 + k.val % 2^64) % 2^64 at hp
    omega)
  simp only [Mem.read,sampleMem,List.find?_append,away]
  simp

private theorem validSample : Entry sampleMem.read sampleArgs := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide | unfold Fits; decide | intro q r; simp only [Readable,field,base,Writable,extent,show GetBuilderWithdrawals.listBytes .mainnet = 792 from rfl,show validatorsOffset .mainnet = 0x80128 from rfl,pool,queueBase,cursorAddr,show cursorOffset .mainnet .gloas = 0x29c2d8 from rfl,Within,sampleArgs] at *; omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args := sampleArgs
  let mem := sampleMem
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.number)).set .rdx
      (addr args.prior)).set .rcx (addr args.scratch)).set .r8 (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .gloas).size, fetchAt (imageBytes .gloas) (instrAt .gloas) base, bytesLoaded (imageBytes .gloas) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := validSample
  have hload : bytesLoaded (imageBytes .gloas) base mem := by
    have h := mkCodeMem_bytesLoaded base (imageBytes .gloas)
      (by rw [bodySize]; decide) (by rw [bodySize]; decide)
    refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
    have small : k.val < 483 := Nat.lt_of_lt_of_eq k.isLt (bodySize _)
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
    change (q - 0x1000#64).toNat < 483 at h
    bv_omega
  refine ⟨e,mem.read,args,ent,⟨bodySize .gloas,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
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
      change i < 5 at hi
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | _ + 5 => omega
    · intro p hp
      have := hstack p hp
      refine ⟨fun hc => ?_,?_,?_⟩
      · have := text p hc;omega
      all_goals simp only [Readable,field,base,Writable,extent,show GetBuilderWithdrawals.listBytes .mainnet = 792 from rfl,show validatorsOffset .mainnet = 0x80128 from rfl,pool,queueBase,cursorAddr,show cursorOffset .mainnet .gloas = 0x29c2d8 from rfl,Within,args,sampleArgs];omega
    · intro p hp hc
      have := text p hc
      simp only [Writable,extent,show GetBuilderWithdrawals.listBytes .mainnet = 792 from rfl,show validatorsOffset .mainnet = 0x80128 from rfl,pool,queueBase,cursorAddr,show cursorOffset .mainnet .gloas = 0x29c2d8 from rfl,Within,args,sampleArgs] at hp
      omega




end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
