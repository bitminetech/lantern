import LanternProofs.X86_64.SrLayout.Equal
namespace Lantern.X86_64.SrLayout

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SrLayout Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

private def sampleArgs : Args := ⟨.minimal,.phase0,0x2000038,0x2010000,0x2100000,0,0⟩
private theorem sampleRead {q : Val} (hr : Readable sampleArgs q) :
    0x2000000 ≤ q.toNat ∧ q.toNat < 0x2012000 := by
  change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) ∨
    (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 792) at hr
  omega

private theorem sampleWrite {q : Val} (hw : Writable sampleArgs q) :
    0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008 := by
  change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8) ∨
    (0 ≤ q.toNat ∧ q.toNat < 0) at hw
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
  { bytes := [(0x2010000,24),
    (0x2010001,3),
    (0x2010030,128),
    (0x2010045,1),
    (0x2010048,3),
    (0x2010050,2),
    (0x2010075,1),
    (0x2010078,3),
    (0x2010080,2),
    (0x20100a5,1),
    (0x20100a8,31),
    (0x20100b0,5),
    (0x20100d5,1),
    (0x20100d8,31),
    (0x20100e0,5),
    (0x2010105,1),
    (0x2010118,64),
    (0x2010135,1),
    (0x2010148,64),
    (0x2010165,1),
    (0x2010178,64),
    (0x2010195,1),
    (0x20101a8,16),
    (0x20101c5,1),
    (0x20101d9,16),
    (0x20101f5,1),
    (0x2010208,32),
    (0x2010210,72),
    (0x2010225,1),
    (0x201023a,1),
    (0x2010240,64),
    (0x2010255,1),
    (0x201026a,4),
    (0x2010270,192),
    (0x2010285,1),
    (0x201029a,1),
    (0x20102a0,24),
    (0x20102b5,1),
    (0x20102ca,1),
    (0x20102d0,16),
    (0x20102e5,1),
    (0x20102f8,4),
    (0x2010315,1)] }

private def sampleMem : Mem :=
  { bytes := witness.bytes ++ (mkCodeMem 0x1000 imageBytes).bytes }

private theorem sampleAway (p : Val) (hp : 0x2000 ≤ p.toNat) :
    sampleMem.read p = witness.read p := by
  have away := mkCodeMem_find?_none 0x1000 imageBytes p (by
    intro k eq
    have : k.val < 261 := by exact Nat.lt_of_lt_of_eq k.isLt bodySize
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
    change 0x2000 ≤ (4096 + k.val % 2^64) % 2^64 at hp
    omega)
  simp only [Mem.read,sampleMem,List.find?_append,away]
  simp

private theorem validSample : Entry witness.read sampleArgs := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | skip
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem liftEncoded (p : Nat) (rs : List Row) (hp : 0x2000 ≤ p) (hi : p+48*rs.length ≤ 2^64)
    (hr : Encoded witness.read p rs) : Encoded sampleMem.read p rs := by
  induction rs generalizing p with
  | nil => trivial
  | cons z rest ih =>
    rw [List.length_cons] at hi
    have eq (i : Nat) (le : i ≤ 40) : u64At sampleMem.read (p+i) = u64At witness.read (p+i) := by
      apply SaturatingSub.u64At_of_sameBytes
      intro j hj
      exact sampleAway _ (by rw [addrNat (by omega)];omega)
    have head := hr.1
    refine ⟨?_,ih (p+48) (by omega) (by omega) hr.2⟩
    unfold Row.encoded
    rw [show u64At sampleMem.read p = u64At witness.read p from eq 0 (by decide),
      eq 8 (by decide),eq 16 (by decide),eq 24 (by decide),eq 32 (by decide),eq 40 (by decide)]
    exact head

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args := sampleArgs
  let mem := sampleMem
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.validators)).set .rsi (addr args.table)).set .rdx
      (addr args.size)).set .rcx 0).set .rsp 0x10008 }
  let e : Env := ⟨base, imageBytes.size, fetchAt imageBytes instrAt base, bytesLoaded imageBytes base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 96, 0⟩
  have ent : Entry mem.read args := by
    have eq {p : Nat} (hp : 0x2000 ≤ p) (hi : p + 8 ≤ 2^64) : u64At mem.read p = u64At witness.read p := by
      apply SaturatingSub.u64At_of_sameBytes
      intro j hj
      exact sampleAway _ (by rw [addrNat (by omega)];omega)
    refine { validSample with
      countEq := (eq (p:=args.validators) (by decide) (by decide)).trans validSample.countEq
      tableEq := (eq (p:=args.table) (by decide) (by decide)).trans validSample.tableEq
      reserved := ⟨(eq (p:=args.table+8) (by decide) (by decide)).trans validSample.reserved.1,
        (eq (p:=args.table+16) (by decide) (by decide)).trans validSample.reserved.2⟩
      encoded := liftEncoded _ _ (by decide) (by decide) validSample.encoded }
  have hload : bytesLoaded imageBytes base mem := by
    have h := mkCodeMem_bytesLoaded base imageBytes
      (by rw [bodySize]; decide) (by rw [bodySize]; decide)
    refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
    have small : k.val < 261 := Nat.lt_of_lt_of_eq k.isLt bodySize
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
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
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
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < imageBytes.size)
        rw [bodySize]; bv_omega
      · intro hr;have := sampleRead hr;omega
      · intro hw;have := sampleWrite hw;omega
    · intro p hp
      have := sampleWrite hp
      change ¬((p - 0x1000#64).toNat < imageBytes.size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.SrLayout
