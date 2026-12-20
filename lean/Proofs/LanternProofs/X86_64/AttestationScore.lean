import LanternProofs.X86_64.AttestationScore.Equal
namespace Lantern.X86_64.AttestationScore

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AttestationScore Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

private def sampleArgs : Args :=
  ⟨.minimal,.gloas,0x2000038,0x2003000,0x2100000,2552,1,0,2552,0⟩

private theorem sampleRead {q : Val} (hr : Readable sampleArgs q) :
    0x2000000 ≤ q.toNat ∧ q.toNat < 0x2012000 := by
  change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 2552) ∨
        (0x2003000 ≤ q.toNat ∧ q.toNat < 0x2003000 + 16) at hr
  omega

private theorem sampleWrite {q : Val} (hw : Writable sampleArgs q) :
    0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008 := by
  change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8) at hw
  omega

private theorem mkCodeMem_find?_none (base : Val) (bytes : ByteArray) (p : Val)
    (hp : ∀ k : Fin bytes.size, base + BitVec.ofNat 64 k.val ≠ p) :
    (mkCodeMem base bytes).bytes.find? (fun x => x.1 == p) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [mkCodeMem, List.mem_map, List.mem_finRange] at hx
  rcases hx with ⟨k, _, rfl⟩
  simp [hp k]


private def witness : Mem :=
  { bytes := [(0x2000038,248),(0x2000039,9),(0x200003a,0),(0x200003b,0),(0x200003c,0),
    (0x200003d,0),(0x200003e,0),(0x200003f,0),(0x2000140,176),(0x2000141,8),
    (0x2000142,0),(0x2000143,0),(0x2000144,0),(0x2000145,0),(0x2000146,0),
    (0x2000147,0),(0x2000148,1),(0x2000149,0),(0x200014a,0),(0x200014b,0),
    (0x200014c,0),(0x200014d,0),(0x200014e,0),(0x200014f,0),(0x2000150,248),
    (0x2000151,9),(0x2000152,0),(0x2000153,0),(0x2000154,0),(0x2000155,0),
    (0x2000156,0),(0x2000157,0),(0x2000158,0),(0x2000159,0),(0x200015a,0),
    (0x200015b,0),(0x200015c,0),(0x200015d,0),(0x200015e,0),(0x200015f,0),
    (0x2000938,255),(0x2000939,255),(0x200093a,255),(0x200093b,255),(0x200093c,255),
    (0x200093d,255),(0x200093e,255),(0x200093f,255)] }

private def sampleMem : Mem :=
  { bytes := witness.bytes ++ (mkCodeMem 0x1000 (imageBytes .minimal)).bytes }

private theorem sampleAway (p : Val) (hp : 0x2000 ≤ p.toNat) :
    sampleMem.read p = witness.read p := by
  have away := mkCodeMem_find?_none 0x1000 (imageBytes .minimal) p (by
    intro k eq
    have : k.val < 306 := by exact Nat.lt_of_lt_of_eq k.isLt (bodySize _)
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
    change 0x2000 ≤ (4096 + k.val % 2^64) % 2^64 at hp
    omega)
  simp only [Mem.read,sampleMem,List.find?_append,away]
  simp

private theorem validSample : Entry sampleMem.read sampleArgs := by
    refine ⟨by unfold Fits; decide, rfl, by unfold Fits; decide, rfl, by unfold Fits; decide,
      rfl, by unfold Apart; decide, by unfold Apart; decide, rfl, rfl, rfl, rfl, rfl, rfl,
      by decide, by decide, by decide, rfl, by decide, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have eq : j = 0 := by change j < 1 at hj; omega
      subst j
      exact Or.inl rfl
    · intro i hi
      exact False.elim (Nat.not_lt_zero i hi)
    · intro j hj
      have eq : j = 0 := by change j < 1 at hj; omega
      subst j
      exact Or.inr (by decide)
    · intro j hj _ hn
      have eq : j = 0 := by change j < 1 at hj; omega
      subst j
      exact False.elim (hn rfl)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args := sampleArgs
  let mem := sampleMem
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.store)).set .rsi (addr args.query)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := validSample
  have hload : bytesLoaded (imageBytes .minimal) base mem := by
    have h := mkCodeMem_bytesLoaded base (imageBytes .minimal)
      (by rw [bodySize]; decide) (by rw [bodySize]; decide)
    refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
    have small : k.val < 306 := Nat.lt_of_lt_of_eq k.isLt (bodySize _)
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
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩, ?_⟩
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
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize]; bv_omega
      · intro hr;have := sampleRead hr;omega
      · intro hw;have := sampleWrite hw;omega
    · intro p hp
      have := sampleWrite hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.AttestationScore
