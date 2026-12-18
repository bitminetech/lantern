import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Flip

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




open EthLib.Consensus.Shuffle
open Lantern.Reference.ShuffledIndex (candidate candidateValue candidateBound position positionBound bitLocation indexValue)
variable {x j : Nat}

def shiftTest (b : UInt8) (k : Nat) : Bool :=
  let count := Flags.shiftCount .d ((Value.trunc .b (addr k)).setWidth 8)
  let z := (b.toBitVec.zeroExtend 64 &&& Size.d.mask &&& Size.d.mask) >>> count &&& Size.d.mask
  !(z &&& 1 == 0)

theorem matchBit (b : UInt8) (p : Nat) :
    shiftTest b (p%8) = ((b >>> (p%8).toUInt8 &&& 1) == 1) := by
  have test (b : UInt8) (k : Fin 8) :
      shiftTest b k.val = ((b >>> k.val.toUInt8 &&& 1) == 1) := by
    decide +revert
  exact test b ⟨p%8,by omega⟩


def byteLog (e : Env) := [entry e 337 i337,entry e 340 i340,entry e 343 i343,entry e 347 i347,entry e 350 i350,entry e 354 i354,entry e 359 i359,entry e 362 i362,entry e 364 i364,entry e 366 i366]
def byteAcc (a : Args) (p : Nat) := [rd (a.work+8+p/8) 1]

theorem lookupByte (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 337 n j)
    {y : Nat} (hx : x < n) (hy : y < n) (orig : s.regs.get .rsi = addr x) (alt : s.regs.get .rdi = addr y) :
    ∃ t, Round e m a t 370 n j ∧ Segment e s t (byteLog e) (byteAcc a (max x y)) ∧
      t.mem = s.mem ∧ t.regs.get .r8 = s.regs.get .r8 ∧ t.regs.get .r15 = s.regs.get .r15 ∧
      t.regs.get .rsi = addr (if shiftTest (byteAt s.mem.read (a.work+8+max x y/8)) (max x y%8) then y else x) := by
  let s337 := s
  have h337 : Ready e a s337 337 := h.toReady
  have bound := l.limit
  generalize st337 : X86.step i337 s337 = s340
  obtain ⟨pc337,l337,fp337,df337,m337,x337,r337⟩ := exec337 h337.live st337.symm
  have p337 := single ha h337 i337 rfl (by decide) (by decide) st337.symm (xs := []) (rfl)
  have h340 : Ready e a s340 340 := h337.move pc337 l337 fp337 df337 m337 .rax r337 ((r337 _ (by decide)).trans h337.slot)
  generalize st340 : X86.step i340 s340 = s343
  obtain ⟨pc340,l340,fp340,df340,m340,cf340,zf340,r340⟩ := exec340 h340.live st340.symm
  have p340 := single ha h340 i340 rfl (by decide) (by decide) st340.symm (xs := []) (rfl)
  have h343 : Ready e a s343 343 := h340.store pc340 l340 fp340 df340 r340 (by unfold Frame;rw [m340];exact h340.frame) rfl
  generalize st343 : X86.step i343 s343 = s347
  obtain ⟨pc343,l343,fp343,df343,m343,x343,r343⟩ := exec343 h343.live st343.symm
  have p343 := single ha h343 i343 rfl (by decide) (by decide) st343.symm (xs := []) (rfl)
  have h347 : Ready e a s347 347 := h343.move pc343 l343 fp343 df343 m343 .rax r343 ((r343 _ (by decide)).trans h343.slot)
  generalize st347 : X86.step i347 s347 = s350
  obtain ⟨pc347,l347,fp347,df347,m347,x347,r347⟩ := exec347 h347.live st347.symm
  have p347 := single ha h347 i347 rfl (by decide) (by decide) st347.symm (xs := []) (rfl)
  have h350 : Ready e a s350 350 := h347.move pc347 l347 fp347 df347 m347 .rcx r347 ((r347 _ (by decide)).trans h347.slot)
  generalize st350 : X86.step i350 s350 = s354
  obtain ⟨pc350,l350,fp350,df350,m350,x350,r350⟩ := exec350 h350.live st350.symm
  have p350 := single ha h350 i350 rfl (by decide) (by decide) st350.symm (xs := []) (rfl)
  have h354 : Ready e a s354 354 := h350.move pc350 l350 fp350 df350 m350 .rax r350 ((r350 _ (by decide)).trans h350.slot)

  have pos : s347.regs.get .rax = addr (max x y) := by
    rw [x343,r340,cf340,zf340,r337 _ (by decide),r337 _ (by decide),x337,orig,alt,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x < 2^64),
      Nat.mod_eq_of_lt (by omega : y < 2^64)]
    have eq : addr x - addr y = 0#64 ↔ x = y := by
      have ax : (addr x).toNat = x := Nat.mod_eq_of_lt (by omega)
      have ay : (addr y).toNat = y := Nat.mod_eq_of_lt (by omega)
      constructor
      · intro sub;have same : addr x = addr y := by bv_omega
        exact ax.symm.trans ((congrArg BitVec.toNat same).trans ay)
      · rintro rfl;bv_omega
    by_cases lt : x < y
    · simp [lt,Nat.max_eq_right (by omega : x ≤ y)]
    · by_cases same : x = y
      · subst y;simp
      · simp [lt,eq,same,Nat.max_eq_left (by omega : y ≤ x)]

  have ptr : s354.regs.get .r12 + s354.regs.get .rax = addr (a.work+8+max x y/8) := by
    rw [x350,r347 _ (by decide),pos,r350 _ (by decide),r347 _ (by decide),r343 _ (by decide),r340,r337 _ (by decide),h.data]
    have div : addr (max x y) >>> 3 = addr (max x y/8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow];omega
    rw [div,← BitVec.ofNat_add]
  generalize st354 : X86.step i354 s354 = s359
  obtain ⟨pc354,l354,fp354,df354,m354,x354,r354⟩ := exec354 h354.live st354.symm
  have p354 := single ha h354 i354 rfl (by decide) (by decide) st354.symm (xs := byteAcc a (max x y)) (by simp [byteAcc,accessOf,dataAccesses,operandAccess,i354,Ea.addr,Ea.offset,rd,Size.bytes,Scale.toVal];exact ptr)
  have h359 : Ready e a s359 359 := h354.move pc354 l354 fp354 df354 m354 .rax r354 ((r354 _ (by decide)).trans h354.slot)
  generalize st359 : X86.step i359 s359 = s362
  obtain ⟨pc359,l359,fp359,df359,m359,x359,r359⟩ := exec359 h359.live st359.symm
  have p359 := single ha h359 i359 rfl (by decide) (by decide) st359.symm (xs := []) (rfl)
  have h362 : Ready e a s362 362 := h359.move pc359 l359 fp359 df359 m359 .rcx r359 ((r359 _ (by decide)).trans h359.slot)
  generalize st362 : X86.step i362 s362 = s364
  obtain ⟨pc362,l362,fp362,df362,m362,x362,r362⟩ := exec362 h362.live st362.symm
  have p362 := single ha h362 i362 rfl (by decide) (by decide) st362.symm (xs := []) (rfl)
  have h364 : Ready e a s364 364 := h362.move pc362 l362 fp362 df362 m362 .rax r362 ((r362 _ (by decide)).trans h362.slot)
  generalize st364 : X86.step i364 s364 = s366
  obtain ⟨pc364,l364,fp364,df364,m364,zf364,r364⟩ := exec364 h364.live st364.symm
  have p364 := single ha h364 i364 rfl (by decide) (by decide) st364.symm (xs := []) (rfl)
  have h366 : Ready e a s366 366 := h364.store pc364 l364 fp364 df364 r364 (by unfold Frame;rw [m364];exact h364.frame) rfl
  generalize st366 : X86.step i366 s366 = s370
  obtain ⟨pc366,l366,fp366,df366,m366,x366,r366⟩ := exec366 h366.live st366.symm
  have p366 := single ha h366 i366 rfl (by decide) (by decide) st366.symm (xs := []) (rfl)
  have h370 : Ready e a s370 370 := h366.move pc366 l366 fp366 df366 m366 .rsi r366 ((r366 _ (by decide)).trans h366.slot)
  have mm : s370.mem = s.mem := by rw [m366,m364,m362,m359,m354,m350,m347,m343,m340,m337]
  have keep := h.carry h370 mm (by
    intro g hg;rcases hg with rfl|rfl|rfl|rfl <;> rw [r366 _ (by decide),r364,r362 _ (by decide),r359 _ (by decide),r354 _ (by decide),r350 _ (by decide),r347 _ (by decide),r343 _ (by decide),r340,r337 _ (by decide)])

  have bit : s362.regs.get .rcx = addr (max x y%8) := by
    rw [x359,r354 _ (by decide),r350 _ (by decide),x347,pos];exact bitLocation (i := max x y) (by omega)
  have flag : (!s366.flags.zf) = shiftTest (byteAt s.mem.read (a.work+8+max x y/8)) (max x y%8) := by
    rw [zf364,x362,r359 _ (by decide),x354,ptr,m350,m347,m343,m340,m337]
    have loc : s362.getReg .b .rcx = Value.trunc .b (addr (max x y%8)) := by
      change Value.trunc .b (s362.regs.get .rcx) = _
      rw [bit]
    rw [loc];rfl
  refine ⟨_,keep,(((((((((p337.join p340).join p343).join p347).join p350).join p354).join p359).join p362).join p364).join p366),mm,by rw [r366 _ (by decide),r364,r362 _ (by decide),r359 _ (by decide),r354 _ (by decide),r350 _ (by decide),r347 _ (by decide),r343 _ (by decide),r340,r337 _ (by decide)],by rw [r366 _ (by decide),r364,r362 _ (by decide),r359 _ (by decide),r354 _ (by decide),r350 _ (by decide),r347 _ (by decide),r343 _ (by decide),r340,r337 _ (by decide)],?_⟩
  rw [x366,flag,r364,r362 _ (by decide),r359 _ (by decide),r354 _ (by decide),r350 _ (by decide),r347 _ (by decide),r343 _ (by decide),r340,r337 _ (by decide),alt,r362 _ (by decide),r359 _ (by decide),r354 _ (by decide),r350 _ (by decide),r347 _ (by decide),r343 _ (by decide),r340,r337 _ (by decide),orig];split <;> rfl

end Lantern.X86_64.ShuffledPermutation
