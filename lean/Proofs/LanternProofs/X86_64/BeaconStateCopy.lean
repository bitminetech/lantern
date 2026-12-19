import LanternProofs.X86_64.BeaconStateCopy.Equal
namespace Lantern.X86_64.BeaconStateCopy

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.StateCopySize (rows addrNat)
open Lantern.Reference Lantern.Reference.BeaconStateCopy Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

private def sampleArgs : Args :=
  ⟨⟨.minimal,.phase0,0x2000038,7144,0x2003000,0x2100000,0x2010000,
    (rows .minimal .phase0).map fun r => ⟨r,7144,0,[],0⟩⟩,8192⟩

private theorem sampleRead {q : Val} (hr : Readable sampleArgs q) :
    0x2000000 ≤ q.toNat ∧ q.toNat < 0x2100008 := by
  change ((0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 7144) ∨
    (0x2003000 ≤ q.toNat ∧ q.toNat < 0x2003000+80) ∨
    (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 304)) ∨
      (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8) at hr
  omega

private theorem sampleWrite {q : Val} (hw : Writable sampleArgs q) :
    0x2100000 ≤ q.toNat ∧ q.toNat < 0x2102000 := by
  change (0x2100000 + 8 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 + (8192 - 8)) at hw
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
  { bytes := [(0x2100000,0),(0x2100001,32),(0x2100002,0),(0x2100003,0),(0x2100004,0),(0x2100005,0),(0x2100006,0),(0x2100007,0),
    (0x2000038,232),(0x2000039,27),(0x200003a,0),(0x200003b,0),(0x200003c,0),(0x200003d,0),
    (0x200003e,0),(0x200003f,0),(0x20010f0,232),(0x20010f1,27),(0x20010f2,0),(0x20010f3,0),
    (0x20010f4,0),(0x20010f5,0),(0x20010f6,0),(0x20010f7,0),(0x20010f8,0),(0x20010f9,0),
    (0x20010fa,0),(0x20010fb,0),(0x20010fc,0),(0x20010fd,0),(0x20010fe,0),(0x20010ff,0),
    (0x2001148,232),(0x2001149,27),(0x200114a,0),(0x200114b,0),(0x200114c,0),(0x200114d,0),
    (0x200114e,0),(0x200114f,0),(0x2001150,0),(0x2001151,0),(0x2001152,0),(0x2001153,0),
    (0x2001154,0),(0x2001155,0),(0x2001156,0),(0x2001157,0),(0x2001160,232),(0x2001161,27),
    (0x2001162,0),(0x2001163,0),(0x2001164,0),(0x2001165,0),(0x2001166,0),(0x2001167,0),
    (0x2001168,0),(0x2001169,0),(0x200116a,0),(0x200116b,0),(0x200116c,0),(0x200116d,0),
    (0x200116e,0),(0x200116f,0),(0x2001170,232),(0x2001171,27),(0x2001172,0),(0x2001173,0),
    (0x2001174,0),(0x2001175,0),(0x2001176,0),(0x2001177,0),(0x2001178,0),(0x2001179,0),
    (0x200117a,0),(0x200117b,0),(0x200117c,0),(0x200117d,0),(0x200117e,0),(0x200117f,0),
    (0x2001b80,232),(0x2001b81,27),(0x2001b82,0),(0x2001b83,0),(0x2001b84,0),(0x2001b85,0),
    (0x2001b86,0),(0x2001b87,0),(0x2001b88,0),(0x2001b89,0),(0x2001b8a,0),(0x2001b8b,0),
    (0x2001b8c,0),(0x2001b8d,0),(0x2001b8e,0),(0x2001b8f,0),(0x2001b90,232),(0x2001b91,27),
    (0x2001b92,0),(0x2001b93,0),(0x2001b94,0),(0x2001b95,0),(0x2001b96,0),(0x2001b97,0),
    (0x2001b98,0),(0x2001b99,0),(0x2001b9a,0),(0x2001b9b,0),(0x2001b9c,0),(0x2001b9d,0),
    (0x2001b9e,0),(0x2001b9f,0),(0x2003030,0),(0x2003031,0),(0x2003032,0),(0x2003033,0),
    (0x2003034,0),(0x2003035,0),(0x2003036,0),(0x2003037,0),(0x2003008,0),(0x2003009,0),
    (0x200300a,0),(0x200300b,0),(0x200300c,0),(0x200300d,0),(0x200300e,0),(0x200300f,0),
    (0x2003000,0),(0x2003001,0),(0x2003002,0),(0x2003003,0),(0x2003004,0),(0x2003005,0),
    (0x2003006,0),(0x2003007,0),(0x2003038,0),(0x2003039,0),(0x200303a,0),(0x200303b,0),
    (0x200303c,0),(0x200303d,0),(0x200303e,0),(0x200303f,0),(0x2010000,232),(0x2010001,27),
    (0x2010002,0),(0x2010003,0),(0x2010004,0),(0x2010005,0),(0x2010006,0),(0x2010007,0),
    (0x2010008,184),(0x2010009,16),(0x201000a,0),(0x201000b,0),(0x201000c,0),(0x201000d,0),
    (0x201000e,0),(0x201000f,0),(0x2010010,32),(0x2010011,0),(0x2010012,0),(0x2010013,0),
    (0x2010014,0),(0x2010015,0),(0x2010016,0),(0x2010017,0),(0x2010018,48),(0x2010019,0),
    (0x201001a,0),(0x201001b,0),(0x201001c,0),(0x201001d,0),(0x201001e,0),(0x201001f,0),
    (0x2010020,32),(0x2010021,0),(0x2010022,0),(0x2010023,0),(0x2010024,0),(0x2010025,0),
    (0x2010026,0),(0x2010027,0),(0x2010028,0),(0x2010029,0),(0x201002a,0),(0x201002b,0),
    (0x201002c,0),(0x201002d,0),(0x201002e,0),(0x201002f,0),(0x2010030,255),(0x2010031,255),
    (0x2010032,255),(0x2010033,255),(0x2010034,255),(0x2010035,255),(0x2010036,255),(0x2010037,7),
    (0x2010038,16),(0x2010039,17),(0x201003a,0),(0x201003b,0),(0x201003c,0),(0x201003d,0),
    (0x201003e,0),(0x201003f,0),(0x2010040,72),(0x2010041,0),(0x2010042,0),(0x2010043,0),
    (0x2010044,0),(0x2010045,0),(0x2010046,0),(0x2010047,0),(0x2010048,8),(0x2010049,0),
    (0x201004a,0),(0x201004b,0),(0x201004c,0),(0x201004d,0),(0x201004e,0),(0x201004f,0),
    (0x2010050,72),(0x2010051,0),(0x2010052,0),(0x2010053,0),(0x2010054,0),(0x2010055,0),
    (0x2010056,0),(0x2010057,0),(0x2010058,0),(0x2010059,0),(0x201005a,0),(0x201005b,0),
    (0x201005c,0),(0x201005d,0),(0x201005e,0),(0x201005f,0),(0x2010060,142),(0x2010061,227),
    (0x2010062,56),(0x2010063,142),(0x2010064,227),(0x2010065,56),(0x2010066,142),(0x2010067,3),
    (0x2010068,40),(0x2010069,17),(0x201006a,0),(0x201006b,0),(0x201006c,0),(0x201006d,0),
    (0x201006e,0),(0x201006f,0),(0x2010070,128),(0x2010071,0),(0x2010072,0),(0x2010073,0),
    (0x2010074,0),(0x2010075,0),(0x2010076,0),(0x2010077,0),(0x2010078,0),(0x2010079,0),
    (0x201007a,0),(0x201007b,0),(0x201007c,0),(0x201007d,0),(0x201007e,0),(0x201007f,0),
    (0x2010080,128),(0x2010081,0),(0x2010082,0),(0x2010083,0),(0x2010084,0),(0x2010085,0),
    (0x2010086,0),(0x2010087,0),(0x2010088,0),(0x2010089,0),(0x201008a,0),(0x201008b,0),
    (0x201008c,0),(0x201008d,0),(0x201008e,0),(0x201008f,0),(0x2010090,255),(0x2010091,255),
    (0x2010092,255),(0x2010093,255),(0x2010094,255),(0x2010095,255),(0x2010096,255),(0x2010097,1),
    (0x2010098,56),(0x2010099,17),(0x201009a,0),(0x201009b,0),(0x201009c,0),(0x201009d,0),
    (0x201009e,0),(0x201009f,0),(0x20100a0,8),(0x20100a1,0),(0x20100a2,0),(0x20100a3,0),
    (0x20100a4,0),(0x20100a5,0),(0x20100a6,0),(0x20100a7,0),(0x20100a8,0),(0x20100a9,0),
    (0x20100aa,0),(0x20100ab,0),(0x20100ac,0),(0x20100ad,0),(0x20100ae,0),(0x20100af,0),
    (0x20100b0,8),(0x20100b1,0),(0x20100b2,0),(0x20100b3,0),(0x20100b4,0),(0x20100b5,0),
    (0x20100b6,0),(0x20100b7,0),(0x20100b8,0),(0x20100b9,0),(0x20100ba,0),(0x20100bb,0),
    (0x20100bc,0),(0x20100bd,0),(0x20100be,0),(0x20100bf,0),(0x20100c0,255),(0x20100c1,255),
    (0x20100c2,255),(0x20100c3,255),(0x20100c4,255),(0x20100c5,255),(0x20100c6,255),(0x20100c7,31),
    (0x20100c8,72),(0x20100c9,27),(0x20100ca,0),(0x20100cb,0),(0x20100cc,0),(0x20100cd,0),
    (0x20100ce,0),(0x20100cf,0),(0x20100d0,0),(0x20100d1,0),(0x20100d2,0),(0x20100d3,0),
    (0x20100d4,0),(0x20100d5,0),(0x20100d6,0),(0x20100d7,0),(0x20100d8,56),(0x20100d9,0),
    (0x20100da,0),(0x20100db,0),(0x20100dc,0),(0x20100dd,0),(0x20100de,0),(0x20100df,0),
    (0x20100e0,168),(0x20100e1,1),(0x20100e2,0),(0x20100e3,0),(0x20100e4,0),(0x20100e5,0),
    (0x20100e6,0),(0x20100e7,0),(0x20100e8,0),(0x20100e9,0),(0x20100ea,0),(0x20100eb,0),
    (0x20100ec,0),(0x20100ed,0),(0x20100ee,0),(0x20100ef,0),(0x20100f0,9),(0x20100f1,198),
    (0x20100f2,91),(0x20100f3,217),(0x20100f4,231),(0x20100f5,144),(0x20100f6,154),(0x20100f7,0),
    (0x20100f8,88),(0x20100f9,27),(0x20100fa,0),(0x20100fb,0),(0x20100fc,0),(0x20100fd,0),
    (0x20100fe,0),(0x20100ff,0),(0x2010100,0),(0x2010101,0),(0x2010102,0),(0x2010103,0),
    (0x2010104,0),(0x2010105,0),(0x2010106,0),(0x2010107,0),(0x2010108,56),(0x2010109,0),
    (0x201010a,0),(0x201010b,0),(0x201010c,0),(0x201010d,0),(0x201010e,0),(0x201010f,0),
    (0x2010110,168),(0x2010111,1),(0x2010112,0),(0x2010113,0),(0x2010114,0),(0x2010115,0),
    (0x2010116,0),(0x2010117,0),(0x2010118,0),(0x2010119,0),(0x201011a,0),(0x201011b,0),
    (0x201011c,0),(0x201011d,0),(0x201011e,0),(0x201011f,0),(0x2010120,9),(0x2010121,198),
    (0x2010122,91),(0x2010123,217),(0x2010124,231),(0x2010125,144),(0x2010126,154),(0x2010127,0),
    (0x2010128,0),(0x2010129,0),(0x201012a,0),(0x201012b,0),(0x201012c,0),(0x201012d,0),
    (0x201012e,0),(0x201012f,0)] }

private def sampleMem : Mem :=
  { bytes := witness.bytes ++ (mkCodeMem 0x1000 (imageBytes 0x200eff9)).bytes }

private theorem sampleAway (p : Val) (hp : 0x2000 ≤ p.toNat) :
    sampleMem.read p = witness.read p := by
  have away := mkCodeMem_find?_none 0x1000 (imageBytes 0x200eff9) p (by
    intro k eq
    have : k.val < 278 := by exact Nat.lt_of_lt_of_eq k.isLt (bodySize _)
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
    change 0x2000 ≤ (4096 + k.val % 2^64) % 2^64 at hp
    omega)
  simp only [Mem.read,sampleMem,List.find?_append,away]
  simp

private theorem validSample : Entry sampleMem.read sampleArgs := by
    refine ⟨?_,by decide,rfl,by unfold Fits;decide,by unfold Apart;decide,by unfold Apart;decide,by unfold Apart;decide⟩
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | rfl | skip
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,rfl⟩⟩⟩⟩⟩⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args := sampleArgs
  let mem := sampleMem
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.room)).set .rdx
      (addr args.size)).set .rcx 0).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes 0x200eff9).size, fetchAt (imageBytes 0x200eff9) (instrAt 0x200eff9) base, bytesLoaded (imageBytes 0x200eff9) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := validSample
  have hload : bytesLoaded (imageBytes 0x200eff9) base mem := by
    have h := mkCodeMem_bytesLoaded base (imageBytes 0x200eff9)
      (by rw [bodySize]; decide) (by rw [bodySize]; decide)
    refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
    have small : k.val < 278 := Nat.lt_of_lt_of_eq k.isLt (bodySize _)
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
  · change (0x1000#64).toNat + 278 ≤ 2^64;decide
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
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

end Lantern.X86_64.BeaconStateCopy
