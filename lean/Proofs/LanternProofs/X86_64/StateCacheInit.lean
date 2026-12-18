import LanternProofs.X86_64.StateCacheInit.Equal
namespace Lantern.X86_64.StateCacheInit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCacheInit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

private def sampleArgs : Args := ⟨.minimal,.phase0,0x2000038,0x2100000,0,0x2010000,8⟩
private theorem sampleRead {q : Val} (hr : Readable sampleArgs q) :
    0x2000000 ≤ q.toNat ∧ q.toNat < 0x2100008 := by
  change ((0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) ∨
    (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 792)) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) at hr
  omega

private theorem sampleWrite {q : Val} (hw : Writable sampleArgs q) :
    0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008 := by
  change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hw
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
  { bytes := [(0x2100000,8),(0x2010000,24),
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

private def body := imageBytes (addr sampleArgs.table - (0x1000+20))

private def sampleMem : Mem :=
  { bytes := witness.bytes ++ ((mkCodeMem 0x1000 body).bytes ++ (mkCodeMem 0xed0 SrLayout.imageBytes).bytes) }

private theorem awayCode (b : Val) (bytes : ByteArray) (p : Val)
    (hb : b.toNat + bytes.size ≤ p.toNat) :
    (mkCodeMem b bytes).bytes.find? (fun x => x.1 == p) = none := by
  apply mkCodeMem_find?_none
  intro k eq
  have := k.isLt
  have := p.isLt
  have small : k.val < 2^64 := by omega
  have high : b.toNat + k.val < 2^64 := by omega
  have lt : (b + BitVec.ofNat 64 k.val).toNat < p.toNat := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt high];omega
  rw [eq] at lt
  omega

private theorem sampleAway (p : Val) (hp : 0x2000 ≤ p.toNat) :
    sampleMem.read p = witness.read p := by
  have a := awayCode 0x1000 body p (by change 4096+102 ≤ _;omega)
  have b := awayCode 0xed0 SrLayout.imageBytes p (by change 3792+261 ≤ _;omega)
  simp only [Mem.read,sampleMem,List.find?_append,a,b]
  simp

private theorem miss (p : Val) (hp : p.toNat < 0x2000000) :
    witness.bytes.find? (fun x => x.1 == p) = none := by
  rw [List.find?_eq_none]
  intro x hx
  have hw : ∀ y ∈ witness.bytes, 0x2000000 ≤ y.1.toNat := by decide
  intro h
  rw [← beq_iff_eq.mp h] at hp
  exact (Nat.not_lt_of_ge (hw x hx)) hp

private theorem validSample : StateCacheSize.Entry witness.read sampleArgs.seed := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | skip
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem sampleBody : bytesLoaded body 0x1000 sampleMem := by
    let base : Val := 0x1000
    let mem := sampleMem
    have h := mkCodeMem_bytesLoaded base body (by decide) (by decide)
    refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
    have small : k.val < 102 := k.isLt
    let p := (0x1000 : Val) + BitVec.ofNat 64 k.val
    have hp : 4096 ≤ p.toNat ∧ p.toNat < 4198 := by
      unfold p;rw [BitVec.toNat_add,BitVec.toNat_ofNat];change 4096 ≤ (4096 + k.val%2^64)%2^64 ∧ (4096 + k.val%2^64)%2^64 < 4198;omega
    have a := awayCode 0xed0 SrLayout.imageBytes p (by change 3792+261 ≤ _;omega)
    have hm := miss p (by omega)
    unfold p at hm a
    simp only [sampleMem,Mem.read,List.find?_append,hm,a,Option.none_or,Option.or_none]
    exact (h.2 k).2

private theorem sampleSub : bytesLoaded SrLayout.imageBytes 0xed0 sampleMem := by
    let mem := sampleMem
    have h := mkCodeMem_bytesLoaded 0xed0 SrLayout.imageBytes (by decide) (by decide)
    refine ⟨h.1,fun k => ⟨(h.2 k).1,?_⟩⟩
    have small : k.val < 261 := k.isLt
    let p := (0xed0 : Val) + BitVec.ofNat 64 k.val
    have hp : p.toNat < 4096 := by
      unfold p;rw [BitVec.toNat_add,BitVec.toNat_ofNat];change (3792 + k.val%2^64)%2^64 < _;omega
    have a := mkCodeMem_find?_none 0x1000 body p (by
      intro j eq
      have sm : j.val < 102 := j.isLt
      rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat] at hp
      change (4096+j.val%2^64)%2^64 < 4096 at hp;omega)
    have hm := miss p (by omega)
    unfold p at hm a
    simp only [sampleMem,Mem.read,List.find?_append,hm,a,Option.none_or]
    exact (h.2 k).2

private theorem linked (b : Env) (a : Args) :
    ({ b with fetch := linkedFetch b a } : Env).fetch =
    linkedFetch { b with fetch := linkedFetch b a } a := by
  funext s
  simp only [linkedFetch,target,displacement]
  rfl

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000
  let args := sampleArgs
  let mem := sampleMem
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.validators)).set .rsi (addr args.cache)).set .rsp 0x10008 }
  let b : Env := ⟨base, body.size, fetchAt body (instrAt 0) base, bytesLoaded body base,
    True, fun _ => "lantern_sr_layout", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 144, 0⟩
  let e := { b with fetch := linkedFetch b args }
  have ent : Entry mem.read args := by
    refine ⟨StateCacheSize.borrow validSample (fun q hq => sampleAway _ (by
      have := sampleRead (.inl hq);omega)),by decide,by unfold Fits;decide,⟨by decide,?_⟩,by unfold Apart;decide,by unfold Apart;decide⟩
    have copy : Lantern.Reference.SrLayout.Preserves witness.read mem.read 0x2100000 8 :=
      fun q h => sampleAway _ (by unfold Within at h;omega)
    exact (copy.word (by unfold Fits;decide)).trans (show u64At witness.read 0x2100000 = 8 by decide)
  have hload := sampleBody
  have sub : bytesLoaded SrLayout.imageBytes (target e) mem := by
    rw [show target e = 0xed0 by change (0x1000#64 - 304) = 0xed0;decide]
    exact sampleSub
  have hstack (q : Val) (h : stack e q) : 0xff80 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 144#64)).toNat < 144 at h
    rw [show (0x10008#64 + 8 - 144#64 : Val) = 0xff80#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,?_,rfl,by decide,by decide,by decide,sub,?_,
    fun _ _ => ⟨trivial,trivial⟩,rfl⟩, ?_⟩
  · exact linked b args
  · intro q h
    unfold innerCode at h
    rw [show target e = 0xed0 by change (0x1000#64 - 304) = 0xed0;decide,SrLayout.bodySize] at h
    constructor
    · intro hs;have := hstack q hs;bv_omega
    · intro hw;have := sampleWrite hw;bv_omega
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by change 0x1000#64 = 0x1000#64 + 0;decide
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
      · change ¬((p - 0x1000#64).toNat < body.size)
        change ¬((p - 0x1000#64).toNat < 102); bv_omega
      · intro hr;have := sampleRead hr;omega
      · intro hw;have := sampleWrite hw;omega
    · intro p hp
      have := sampleWrite hp
      change ¬((p - 0x1000#64).toNat < body.size)
      change ¬((p - 0x1000#64).toNat < 102); bv_omega

end Lantern.X86_64.StateCacheInit
