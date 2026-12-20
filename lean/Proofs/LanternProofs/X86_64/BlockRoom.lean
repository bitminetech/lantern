import LanternProofs.X86_64.BlockRoom.Equal
namespace Lantern.X86_64.BlockRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

private def sampleArgs : Args :=
  ⟨.minimal,.altair,0x2000038,10328,0x2003000,512,0x2010000,
    fun _ => 10328,fun _ => 0,[],[],⟨0,0,0,0,0,0⟩,0,0,0,0⟩

private theorem sampleRead {q : Val} (hr : Readable sampleArgs q) :
    0x2000000 ≤ q.toNat ∧ q.toNat < 0x2012000 := by
  change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 10328) ∨
    (0x2003000 ≤ q.toNat ∧ q.toNat < 0x2003000 + 512) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 136) at hr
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
    (0x200003e,0),(0x200003f,0),(0x2000040,0),(0x2000041,0),(0x2000042,0),(0x2000043,0),
    (0x2000044,0),(0x2000045,0),(0x2000046,0),(0x2000047,0),(0x20010f0,88),(0x20010f1,40),
    (0x20010f2,0),(0x20010f3,0),(0x20010f4,0),(0x20010f5,0),(0x20010f6,0),(0x20010f7,0),
    (0x20010f8,0),(0x20010f9,0),(0x20010fa,0),(0x20010fb,0),(0x20010fc,0),(0x20010fd,0),
    (0x20010fe,0),(0x20010ff,0),(0x2001148,88),(0x2001149,40),(0x200114a,0),(0x200114b,0),
    (0x200114c,0),(0x200114d,0),(0x200114e,0),(0x200114f,0),(0x2001150,0),(0x2001151,0),
    (0x2001152,0),(0x2001153,0),(0x2001154,0),(0x2001155,0),(0x2001156,0),(0x2001157,0),
    (0x2001160,88),(0x2001161,40),(0x2001162,0),(0x2001163,0),(0x2001164,0),(0x2001165,0),
    (0x2001166,0),(0x2001167,0),(0x2001168,0),(0x2001169,0),(0x200116a,0),(0x200116b,0),
    (0x200116c,0),(0x200116d,0),(0x200116e,0),(0x200116f,0),(0x2001170,88),(0x2001171,40),
    (0x2001172,0),(0x2001173,0),(0x2001174,0),(0x2001175,0),(0x2001176,0),(0x2001177,0),
    (0x2001178,0),(0x2001179,0),(0x200117a,0),(0x200117b,0),(0x200117c,0),(0x200117d,0),
    (0x200117e,0),(0x200117f,0),(0x2001b80,88),(0x2001b81,40),(0x2001b82,0),(0x2001b83,0),
    (0x2001b84,0),(0x2001b85,0),(0x2001b86,0),(0x2001b87,0),(0x2001b88,0),(0x2001b89,0),
    (0x2001b8a,0),(0x2001b8b,0),(0x2001b8c,0),(0x2001b8d,0),(0x2001b8e,0),(0x2001b8f,0),
    (0x2001b90,88),(0x2001b91,40),(0x2001b92,0),(0x2001b93,0),(0x2001b94,0),(0x2001b95,0),
    (0x2001b96,0),(0x2001b97,0),(0x2001b98,0),(0x2001b99,0),(0x2001b9a,0),(0x2001b9b,0),
    (0x2001b9c,0),(0x2001b9d,0),(0x2001b9e,0),(0x2001b9f,0),(0x2001c20,88),(0x2001c21,40),
    (0x2001c22,0),(0x2001c23,0),(0x2001c24,0),(0x2001c25,0),(0x2001c26,0),(0x2001c27,0),
    (0x2001c28,0),(0x2001c29,0),(0x2001c2a,0),(0x2001c2b,0),(0x2001c2c,0),(0x2001c2d,0),
    (0x2001c2e,0),(0x2001c2f,0),(0x2003000,0),(0x2003001,2),(0x2003002,0),(0x2003003,0),
    (0x2003004,0),(0x2003005,0),(0x2003006,0),(0x2003007,0),(0x2003008,0),(0x2003009,0),
    (0x200300a,0),(0x200300b,0),(0x200300c,0),(0x200300d,0),(0x200300e,0),(0x200300f,0),
    (0x20030d0,0),(0x20030d1,2),(0x20030d2,0),(0x20030d3,0),(0x20030d4,0),(0x20030d5,0),
    (0x20030d6,0),(0x20030d7,0),(0x20030d8,0),(0x20030d9,0),(0x20030da,0),(0x20030db,0),
    (0x20030dc,0),(0x20030dd,0),(0x20030de,0),(0x20030df,0),(0x20030e0,0),(0x20030e1,2),
    (0x20030e2,0),(0x20030e3,0),(0x20030e4,0),(0x20030e5,0),(0x20030e6,0),(0x20030e7,0),
    (0x20030e8,0),(0x20030e9,0),(0x20030ea,0),(0x20030eb,0),(0x20030ec,0),(0x20030ed,0),
    (0x20030ee,0),(0x20030ef,0),(0x20030f0,0),(0x20030f1,2),(0x20030f2,0),(0x20030f3,0),
    (0x20030f4,0),(0x20030f5,0),(0x20030f6,0),(0x20030f7,0),(0x20030f8,0),(0x20030f9,0),
    (0x20030fa,0),(0x20030fb,0),(0x20030fc,0),(0x20030fd,0),(0x20030fe,0),(0x20030ff,0),
    (0x2003100,0),(0x2003101,2),(0x2003102,0),(0x2003103,0),(0x2003104,0),(0x2003105,0),
    (0x2003106,0),(0x2003107,0),(0x2003108,0),(0x2003109,0),(0x200310a,0),(0x200310b,0),
    (0x200310c,0),(0x200310d,0),(0x200310e,0),(0x200310f,0),(0x2003110,0),(0x2003111,2),
    (0x2003112,0),(0x2003113,0),(0x2003114,0),(0x2003115,0),(0x2003116,0),(0x2003117,0),
    (0x2003118,0),(0x2003119,0),(0x200311a,0),(0x200311b,0),(0x200311c,0),(0x200311d,0),
    (0x200311e,0),(0x200311f,0),(0x2010000,16),(0x2010001,17),(0x2010002,0),(0x2010003,0),
    (0x2010004,0),(0x2010005,0),(0x2010006,0),(0x2010007,0),(0x2010008,40),(0x2010009,17),
    (0x201000a,0),(0x201000b,0),(0x201000c,0),(0x201000d,0),(0x201000e,0),(0x201000f,0),
    (0x2010010,56),(0x2010011,17),(0x2010012,0),(0x2010013,0),(0x2010014,0),(0x2010015,0),
    (0x2010016,0),(0x2010017,0),(0x2010018,72),(0x2010019,27),(0x201001a,0),(0x201001b,0),
    (0x201001c,0),(0x201001d,0),(0x201001e,0),(0x201001f,0),(0x2010020,88),(0x2010021,27),
    (0x2010022,0),(0x2010023,0),(0x2010024,0),(0x2010025,0),(0x2010026,0),(0x2010027,0),
    (0x2010028,232),(0x2010029,27),(0x201002a,0),(0x201002b,0),(0x201002c,0),(0x201002d,0),
    (0x201002e,0),(0x201002f,0),(0x2010030,0),(0x2010031,0),(0x2010032,0),(0x2010033,0),
    (0x2010034,0),(0x2010035,0),(0x2010036,0),(0x2010037,0),(0x2010038,0),(0x2010039,0),
    (0x201003a,0),(0x201003b,0),(0x201003c,0),(0x201003d,0),(0x201003e,0),(0x201003f,0),
    (0x2010040,0),(0x2010041,0),(0x2010042,0),(0x2010043,0),(0x2010044,0),(0x2010045,0),
    (0x2010046,0),(0x2010047,0),(0x2010048,0),(0x2010049,0),(0x201004a,0),(0x201004b,0),
    (0x201004c,0),(0x201004d,0),(0x201004e,0),(0x201004f,0),(0x2010050,0),(0x2010051,0),
    (0x2010052,0),(0x2010053,0),(0x2010054,0),(0x2010055,0),(0x2010056,0),(0x2010057,0),
    (0x2010058,0),(0x2010059,0),(0x201005a,0),(0x201005b,0),(0x201005c,0),(0x201005d,0),
    (0x201005e,0),(0x201005f,0),(0x2010060,0),(0x2010061,0),(0x2010062,0),(0x2010063,0),
    (0x2010064,0),(0x2010065,0),(0x2010066,0),(0x2010067,0),(0x2010068,0),(0x2010069,0),
    (0x201006a,0),(0x201006b,0),(0x201006c,0),(0x201006d,0),(0x201006e,0),(0x201006f,0),
    (0x2010070,0),(0x2010071,0),(0x2010072,0),(0x2010073,0),(0x2010074,0),(0x2010075,0),
    (0x2010076,0),(0x2010077,0),(0x2010078,0),(0x2010079,0),(0x201007a,0),(0x201007b,0),
    (0x201007c,0),(0x201007d,0),(0x201007e,0),(0x201007f,0),(0x2010080,0),(0x2010081,0),
    (0x2010082,0),(0x2010083,0),(0x2010084,0),(0x2010085,0),(0x2010086,0),(0x2010087,0)] }

private def sampleMem : Mem :=
  { bytes := witness.bytes ++ (mkCodeMem 0x1000 (imageBytes 0x200eff9)).bytes }

private theorem sampleAway (p : Val) (hp : 0x2000 ≤ p.toNat) :
    sampleMem.read p = witness.read p := by
  have away := mkCodeMem_find?_none 0x1000 (imageBytes 0x200eff9) p (by
    intro k eq
    have : k.val < 868 := by exact Nat.lt_of_lt_of_eq k.isLt (bodySize _)
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
    change 0x2000 ≤ (4096 + k.val % 2^64) % 2^64 at hp
    omega)
  simp only [Mem.read,sampleMem,List.find?_append,away]
  simp

private theorem validSample : Entry sampleMem.read sampleArgs := by
    refine ⟨by unfold Fits; decide,by unfold Fits; decide,by unfold Fits; decide,rfl,rfl,rfl,rfl,rfl,by decide,by decide,?_,?_,?_,?_,?_⟩
    · intro i al hi
      have choices : i = 0 ∨ i = 8 ∨ i = 16 ∨ i = 24 ∨ i = 32 ∨ i = 40 ∨ i = 48 ∨ i = 56 ∨ i = 64 ∨ i = 72 ∨ i = 80 ∨ i = 88 ∨ i = 96 ∨ i = 104 ∨ i = 112 ∨ i = 120 ∨ i = 128 := by omega
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact ⟨⟨by decide,by decide,rfl,by decide⟩,⟨by decide,by decide,rfl,by decide⟩,by decide,rfl,by decide⟩
    · intro _
      refine ⟨rfl,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact ⟨⟨by decide,by decide,rfl,by decide⟩,⟨by decide,by decide,rfl,by decide⟩,by decide,rfl,by decide⟩
      · exact ⟨⟨by decide,by decide,rfl,by decide⟩,⟨by decide,by decide,rfl,by decide⟩,by decide,rfl,by decide⟩
      · intro i _ _
        exact Nat.zero_le _
      all_goals first | (intro h; exact False.elim ((by decide : sampleArgs.fork ≠ .phase0) h)) | (intro _; exact ⟨⟨by decide,by decide,rfl,by decide⟩,⟨by decide,by decide,rfl,by decide⟩,by decide,rfl,by decide⟩)
    · exact fun h => False.elim ((by decide : ¬sampleArgs.execution) h)
    · exact fun h => False.elim ((by decide : sampleArgs.fork ≠ .gloas) h)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args := sampleArgs
  let mem := sampleMem
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.state)).set .rsi (addr args.body)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes 0x200eff9).size, fetchAt (imageBytes 0x200eff9) (instrAt 0x200eff9) base, bytesLoaded (imageBytes 0x200eff9) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := validSample
  have hload : bytesLoaded (imageBytes 0x200eff9) base mem := by
    have h := mkCodeMem_bytesLoaded base (imageBytes 0x200eff9)
      (by rw [bodySize]; decide) (by rw [bodySize]; decide)
    refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
    have small : k.val < 868 := Nat.lt_of_lt_of_eq k.isLt (bodySize _)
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
  · change (0x1000#64).toNat + 868 ≤ 2^64;decide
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes 0x200eff9).size)
        rw [bodySize]; bv_omega
      · intro hr;have := sampleRead hr;omega
      · exact fun hw => hw
    · intro p hp
      exact False.elim hp

end Lantern.X86_64.BlockRoom
