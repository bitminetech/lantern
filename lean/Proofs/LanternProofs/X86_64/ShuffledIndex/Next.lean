import LanternProofs.X86_64.ShuffledIndex.Byte
import LanternProofs.X86_64.ShuffledIndex.Scalar9

namespace Lantern.X86_64.ShuffledIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open EthLib.Consensus.Shuffle
variable {x y j : Nat} {v : Seed}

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

def nextLog (e : Env) := [entry e 235 i235,entry e 237 i237,entry e 239 i239,entry e 243 i243,entry e 246 i246]
theorem update (ha : admitted e m a) (h : Round e m a s 235 x j)
    (val : s.regs.get .rax = (v[jbyte p]'(byteBound p)).toBitVec.zeroExtend 64)
    (bit : s.regs.get .rcx = addr (p%8)) (other : s.regs.get .r13 = addr y) :
    ∃ t, Round e m a t 84 (if bitAt v p then y else x) (j+1) ∧ Segment e s t (nextLog e) [] := by
  let s235 := s
  have h235 : Ready e a s235 235 := h.toReady
  generalize st235 : X86.step i235 s235 = s237
  obtain ⟨pc235,l235,fp235,df235,m235,x235,r235⟩ := exec235 h235.live st235.symm
  have p235 := single ha h235 i235 rfl (by decide) (by decide) st235.symm (xs := []) (rfl)
  have h237 : Ready e a s237 237 := h235.move pc235 l235 fp235 df235 m235 .rax r235 ((r235 _ (by decide)).trans h235.slot)
  generalize st237 : X86.step i237 s237 = s239
  obtain ⟨pc237,l237,fp237,df237,m237,zf237,r237⟩ := exec237 h237.live st237.symm
  have p237 := single ha h237 i237 rfl (by decide) (by decide) st237.symm (xs := []) (rfl)
  have h239 : Ready e a s239 239 := h237.store pc237 l237 fp237 df237 r237 (by unfold Frame;rw [m237];exact h237.frame) rfl
  generalize st239 : X86.step i239 s239 = s243
  obtain ⟨pc239,l239,fp239,df239,m239,x239,r239⟩ := exec239 h239.live st239.symm
  have p239 := single ha h239 i239 rfl (by decide) (by decide) st239.symm (xs := []) (rfl)
  have h243 : Ready e a s243 243 := h239.move pc239 l239 fp239 df239 m239 .rbx r239 ((r239 _ (by decide)).trans h239.slot)
  generalize st243 : X86.step i243 s243 = s246
  obtain ⟨pc243,l243,fp243,df243,m243,x243,r243⟩ := exec243 h243.live st243.symm
  have p243 := single ha h243 i243 rfl (by decide) (by decide) st243.symm (xs := []) (rfl)
  have h246 : Ready e a s246 246 := h243.move pc243 l243 fp243 df243 m243 .r12 r243 ((r243 _ (by decide)).trans h243.slot)
  have pc : s246.rip + addr 5 + (-167) = origin e + addr 84 := by
    rw [h246.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s246.rip + addr 5 + (-167)) = true := by
    rw [pc];exact bytesLoaded_canonical_at (initial ha).1 84 (by rw [bodySize];decide)
  let t := {s246 with rip := origin e + addr 84}
  have eq : t = step i246 s246 := by rw [i246,step_jmp_rel _ h246.live can,pc]
  have p246 := single ha h246 i246 rfl (by decide) (by decide) eq (xs := []) rfl
  have flag : (!s239.flags.zf) = bitAt v p := by
    rw [zf237,x235,val]
    have loc : s235.getReg .b .rcx = Value.trunc .b (addr (p%8)) := by
      change Value.trunc .b (s235.regs.get .rcx) = _
      rw [bit]
    rw [loc]
    exact matchBit (v[jbyte p]'(byteBound p)) p
  have mm : s246.mem = s.mem := by rw [m243,m239,m237,m235]
  have ht : Ready e a t 84 := ⟨rfl,h246.live,h246.slot,h246.fp,h246.df,h246.frame⟩
  refine ⟨t,⟨⟨ht,?_,?_,?_,?_,?_⟩,?_,?_⟩,((((p235.join p237).join p239).join p243).join p246)⟩
  · exact (show Saved e s246.mem.read from mm.symm ▸ h.saved)
  · exact (show Original e m s246.mem.read from mm.symm ▸ h.original)
  · change s246.regs.get .rbx = _
    rw [r243 _ (by decide),x239,flag,r237,r235 _ (by decide),r235 _ (by decide),other,h.idx]
    split <;> rfl
  · change s246.regs.get .rbp = _
    rw [r243 _ (by decide),r239 _ (by decide),r237,r235 _ (by decide),h.count]
  · change s246.regs.get .r14 = _
    rw [r243 _ (by decide),r239 _ (by decide),r237,r235 _ (by decide),h.out]
  · change s246.regs.get .r12 = _
    rw [x243,r239 _ (by decide),r237,r235 _ (by decide),h.number]
    exact (BitVec.ofNat_add j 1).symm
  · change seedAt s246.mem.read _ = _
    rw [mm];exact h.seed

end Lantern.X86_64.ShuffledIndex
