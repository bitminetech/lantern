import LanternProofs.X86_64.ShuffledIndex.Pivot
import LanternProofs.X86_64.ShuffledIndex.Scalar8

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


variable {x j : Nat} {v : Seed}

def jbyte (p : Nat) := p%256/8
theorem byteBound (p : Nat) : jbyte p < 32 := by unfold jbyte;omega
def byteLog (e : Env) := [entry e 214 i214,entry e 217 i217,entry e 221 i221,entry e 224 i224,entry e 229 i229,entry e 232 i232]
def byteAcc (e : Env) (p : Nat) := [rd (low e+80+jbyte p) 1]

theorem load (ha : admitted e m a) (h : Round e m a s 214 x j)
    (hp : p < 2^64) (pos : s.regs.get .r15 = addr p)
    (digest : seedAt s.mem.read (buf e+40) = v) :
    ∃ t, Round e m a t 235 x j ∧ Segment e s t (byteLog e) (byteAcc e p) ∧
      t.regs.get .rax = (v[jbyte p]'(byteBound p)).toBitVec.zeroExtend 64 ∧
      t.regs.get .rcx = addr (p%8) ∧ t.regs.get .r13 = s.regs.get .r13 := by
  let s214 := s
  have h214 : Ready e a s214 214 := h.toReady
  generalize st214 : X86.step i214 s214 = s217
  obtain ⟨pc214,l214,fp214,df214,m214,x214,r214⟩ := exec214 h214.live st214.symm
  have p214 := single ha h214 i214 rfl (by decide) (by decide) st214.symm (xs := []) (rfl)
  have h217 : Ready e a s217 217 := h214.move pc214 l214 fp214 df214 m214 .rax r214 ((r214 _ (by decide)).trans h214.slot)
  generalize st217 : X86.step i217 s217 = s221
  obtain ⟨pc217,l217,fp217,df217,m217,x217,r217⟩ := exec217 h217.live st217.symm
  have p217 := single ha h217 i217 rfl (by decide) (by decide) st217.symm (xs := []) (rfl)
  have h221 : Ready e a s221 221 := h217.move pc217 l217 fp217 df217 m217 .rax r217 ((r217 _ (by decide)).trans h217.slot)
  generalize st221 : X86.step i221 s221 = s224
  obtain ⟨pc221,l221,fp221,df221,m221,x221,r221⟩ := exec221 h221.live st221.symm
  have p221 := single ha h221 i221 rfl (by decide) (by decide) st221.symm (xs := []) (rfl)
  have h224 : Ready e a s224 224 := h221.move pc221 l221 fp221 df221 m221 .rax r221 ((r221 _ (by decide)).trans h221.slot)
  have loc : s224.regs.get .rsp + s224.regs.get .rax + 72 = addr (low e+80+jbyte p) := by
    have value : s224.regs.get .rax = addr (jbyte p) := by rw [x221,x217,x214,pos];exact byteLocation hp
    rw [value,h224.slot]
    change addr (low e+8) + addr (jbyte p) + 72 = _
    simp only [addr,BitVec.ofNat_add];bv_omega
  generalize st224 : X86.step i224 s224 = s229
  obtain ⟨pc224,l224,fp224,df224,m224,x224,r224⟩ := exec224 h224.live st224.symm
  have p224 := single ha h224 i224 rfl (by decide) (by decide) st224.symm (xs := [rd (low e+80+jbyte p) 1]) (by simp [accessOf,dataAccesses,operandAccess,i224,Ea.addr,Ea.offset,rd,Size.bytes,show Scale.s1.toVal = 1#64 from rfl];exact loc)
  have h229 : Ready e a s229 229 := h224.move pc224 l224 fp224 df224 m224 .rax r224 ((r224 _ (by decide)).trans h224.slot)
  generalize st229 : X86.step i229 s229 = s232
  obtain ⟨pc229,l229,fp229,df229,m229,x229,r229⟩ := exec229 h229.live st229.symm
  have p229 := single ha h229 i229 rfl (by decide) (by decide) st229.symm (xs := []) (rfl)
  have h232 : Ready e a s232 232 := h229.move pc229 l229 fp229 df229 m229 .rcx r229 ((r229 _ (by decide)).trans h229.slot)
  generalize st232 : X86.step i232 s232 = s235
  obtain ⟨pc232,l232,fp232,df232,m232,x232,r232⟩ := exec232 h232.live st232.symm
  have p232 := single ha h232 i232 rfl (by decide) (by decide) st232.symm (xs := []) (rfl)
  have h235 : Ready e a s235 235 := h232.move pc232 l232 fp232 df232 m232 .rcx r232 ((r232 _ (by decide)).trans h232.slot)
  have keep := h.carry h235 (by rw [m232,m229,m224,m221,m217,m214]) (by
    intro g hg;rcases hg with rfl|rfl|rfl|rfl <;> rw [r232 _ (by decide),r229 _ (by decide),r224 _ (by decide),r221 _ (by decide),r217 _ (by decide),r214 _ (by decide)])
  refine ⟨_,keep,(((((p214.join p217).join p221).join p224).join p229).join p232),?_,?_,?_⟩
  · have val : s214.mem.read (addr (low e+80+jbyte p)) = (v[jbyte p]'(byteBound p)).toBitVec :=
      congrArg UInt8.toBitVec (readByte digest (byteBound p))
    rw [r232 _ (by decide),r229 _ (by decide),x224,loc,m221,m217,m214,val]
  · rw [x232,x229,r224 _ (by decide),r221 _ (by decide),r217 _ (by decide),r214 _ (by decide),pos];exact bitLocation hp
  · rw [r232 _ (by decide),r229 _ (by decide),r224 _ (by decide),r221 _ (by decide),r217 _ (by decide),r214 _ (by decide)]

end Lantern.X86_64.ShuffledIndex
