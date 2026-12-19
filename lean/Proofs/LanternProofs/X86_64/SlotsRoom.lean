import LanternProofs.X86_64.SlotsRoom.Equal
namespace Lantern.X86_64.SlotsRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SlotsRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

private def sampleArgs : Args :=
  ⟨.minimal,.altair,0x2000038,10328,0x2003050,0x2003000,0x2003058,0x2100000,0x2010000,
    0,0,80,0,0,[⟨⟨4280,4368,32,1⟩,10328,10328,0⟩],0,0,[]⟩

private theorem sampleRead {q : Val} (hr : Readable sampleArgs q) :
    0x2000000 ≤ q.toNat ∧ q.toNat < 0x2012000 := by
  change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 10328) ∨
    (0x2003050 ≤ q.toNat ∧ q.toNat < 0x2003050 + 8) ∨
        (0x2003000 ≤ q.toNat ∧ q.toNat < 0x2003000 + 8) ∨
        (0x2003058 ≤ q.toNat ∧ q.toNat < 0x2003058 + 8) ∨
    (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 104) at hr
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
  { bytes := [(0x2000038,88),(0x2000039,40),(0x200003a,0),(0x200003b,0),(0x200003c,0),(0x200003d,0),
    (0x200003e,0),(0x200003f,0),(0x20010f0,88),(0x20010f1,40),(0x20010f2,0),(0x20010f3,0),
    (0x20010f4,0),(0x20010f5,0),(0x20010f6,0),(0x20010f7,0),(0x2001148,88),(0x2001149,40),
    (0x200114a,0),(0x200114b,0),(0x200114c,0),(0x200114d,0),(0x200114e,0),(0x200114f,0),
    (0x2001160,88),(0x2001161,40),(0x2001162,0),(0x2001163,0),(0x2001164,0),(0x2001165,0),
    (0x2001166,0),(0x2001167,0),(0x2001170,88),(0x2001171,40),(0x2001172,0),(0x2001173,0),
    (0x2001174,0),(0x2001175,0),(0x2001176,0),(0x2001177,0),(0x2001b80,88),(0x2001b81,40),
    (0x2001b82,0),(0x2001b83,0),(0x2001b84,0),(0x2001b85,0),(0x2001b86,0),(0x2001b87,0),
    (0x2001b90,88),(0x2001b91,40),(0x2001b92,0),(0x2001b93,0),(0x2001b94,0),(0x2001b95,0),
    (0x2001b96,0),(0x2001b97,0),(0x2001c20,88),(0x2001c21,40),(0x2001c22,0),(0x2001c23,0),
    (0x2001c24,0),(0x2001c25,0),(0x2001c26,0),(0x2001c27,0),(0x2003000,80),(0x2003001,0),
    (0x2003002,0),(0x2003003,0),(0x2003004,0),(0x2003005,0),(0x2003006,0),(0x2003007,0),
    (0x2010000,3),(0x2010001,0),(0x2010002,0),(0x2010003,0),(0x2010004,0),(0x2010005,0),
    (0x2010006,0),(0x2010007,0),(0x2010008,6),(0x2010009,0),(0x201000a,0),(0x201000b,0),
    (0x201000c,0),(0x201000d,0),(0x201000e,0),(0x201000f,0),(0x2010010,184),(0x2010011,16),
    (0x2010012,0),(0x2010013,0),(0x2010014,0),(0x2010015,0),(0x2010016,0),(0x2010017,0),
    (0x2010018,16),(0x2010019,17),(0x201001a,0),(0x201001b,0),(0x201001c,0),(0x201001d,0),
    (0x201001e,0),(0x201001f,0),(0x2010020,32),(0x2010021,0),(0x2010022,0),(0x2010023,0),
    (0x2010024,0),(0x2010025,0),(0x2010026,0),(0x2010027,0),(0x2010028,32),(0x2010029,0),
    (0x201002a,0),(0x201002b,0),(0x201002c,0),(0x201002d,0),(0x201002e,0),(0x201002f,0),
    (0x2010030,255),(0x2010031,255),(0x2010032,255),(0x2010033,255),(0x2010034,255),(0x2010035,255),
    (0x2010036,255),(0x2010037,7),(0x2010038,0),(0x2010039,0),(0x201003a,0),(0x201003b,0),
    (0x201003c,0),(0x201003d,0),(0x201003e,0),(0x201003f,0),(0x2010040,48),(0x2010041,17),
    (0x2010042,0),(0x2010043,0),(0x2010044,0),(0x2010045,0),(0x2010046,0),(0x2010047,0),
    (0x2010048,0),(0x2010049,0),(0x201004a,0),(0x201004b,0),(0x201004c,0),(0x201004d,0),
    (0x201004e,0),(0x201004f,0),(0x2010050,88),(0x2010051,0),(0x2010052,0),(0x2010053,0),
    (0x2010054,0),(0x2010055,0),(0x2010056,0),(0x2010057,0),(0x2010058,104),(0x2010059,14),
    (0x201005a,16),(0x201005b,0),(0x201005c,0),(0x201005d,0),(0x201005e,0),(0x201005f,0),
    (0x2010060,0),(0x2010061,0),(0x2010062,0),(0x2010063,0),(0x2010064,0),(0x2010065,0),
    (0x2010066,0),(0x2010067,0)] }

private def sampleMem : Mem :=
  { bytes := witness.bytes ++ (mkCodeMem 0x1000 (imageBytes 0x200eff9)).bytes }

private theorem sampleAway (p : Val) (hp : 0x2000 ≤ p.toNat) :
    sampleMem.read p = witness.read p := by
  have away := mkCodeMem_find?_none 0x1000 (imageBytes 0x200eff9) p (by
    intro k eq
    have : k.val < 265 := by exact Nat.lt_of_lt_of_eq k.isLt (bodySize _)
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
    change 0x2000 ≤ (4096 + k.val % 2^64) % 2^64 at hp
    omega)
  simp only [Mem.read,sampleMem,List.find?_append,away]
  simp

private theorem validSample : Entry sampleMem.read sampleArgs := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | rfl | skip
    · exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,
        ⟨by decide,rfl,by decide,rfl,by decide,rfl,rfl,rfl,by decide,by decide,by decide⟩,
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    · exact fun h => False.elim (h rfl)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args := sampleArgs
  let mem := sampleMem
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.slot)).set .rdx
      (addr args.scratch)).set .rcx (addr args.extra)).set .r8 (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes 0x200eff9).size, fetchAt (imageBytes 0x200eff9) (instrAt 0x200eff9) base, bytesLoaded (imageBytes 0x200eff9) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := validSample
  have hload : bytesLoaded (imageBytes 0x200eff9) base mem := by
    have h := mkCodeMem_bytesLoaded base (imageBytes 0x200eff9)
      (by rw [bodySize]; decide) (by rw [bodySize]; decide)
    refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
    have small : k.val < 265 := Nat.lt_of_lt_of_eq k.isLt (bodySize _)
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
  refine ⟨e, mem.read, args, ent, ⟨rfl,?_,rfl,rfl,?_,?_,?_,?_⟩, ?_⟩
  · change (imageBytes 0x200eff9).size = _
    rw [bodySize,bodySize]
  · rw [show displacement e args = 0x200eff9 by change (0x2010000#64 - (0x1000#64 + 7)) = _;decide]
  · rw [show displacement e args = 0x200eff9 by change (0x2010000#64 - (0x1000#64 + 7)) = _;decide]
  · change (0x1000#64).toNat + 265 ≤ 2^64;decide
  · rw [show displacement e args = 0x200eff9 by change (0x2010000#64 - (0x1000#64 + 7)) = _;decide];decide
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
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by change i < 5 at hi; omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes 0x200eff9).size)
        rw [bodySize]; bv_omega
      · intro hr;have := sampleRead hr;omega
      · intro hw;have := sampleWrite hw;omega
    · intro p hp
      have := sampleWrite hp
      change ¬((p - 0x1000#64).toNat < (imageBytes 0x200eff9).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.SlotsRoom
