import LanternProofs.X86_64.MerkleBranch.Stage

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

variable {x y : Nat} {z : Memory}

theorem stage0 (ha : admitted e m a) (h : Copying e a z s x y 65 0) (src : Source e a x) :
    ∃ t, Copying e a z t x y 73 1 ∧ Segment e s t [entry e 65 i65,entry e 68 i68]
      [rd (x+0) 8,wr (low e+64) 8] ∧ Keep s t := by
  let s65 := s
  have h65 := h.ready
  have ptr : s65.regs.get .rdi = addr (x+0) := by
    rw [h.first];rfl
  generalize st65 : step i65 s65 = s68
  obtain ⟨pc65,l65,fp65,df65,m65,x65,r65⟩ := exec65 h65.live st65.symm
  have p65 := single ha h65 i65 rfl (by decide) (by decide) st65.symm (xs := [rd (x+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i65,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h68 : Ready e a s68 68 := h65.move pc65 l65 fp65 df65 m65 .rax r65 ((r65 _ (by decide)).trans h65.slot)
  have val : s68.regs.get .rax = addr (u64At z (x+0)) := by
    rw [x65,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s68.regs.get .rsp + 56 = addr (low e+64) := by
    rw [h68.slot];exact (BitVec.ofNat_add (low e+8) 56).symm
  generalize st68 : step i68 s68 = s73
  obtain ⟨pc68,l68,fp68,df68,m68,r68⟩ := exec68 h68.live st68.symm
  have p68 := single ha h68 i68 rfl (by decide) (by decide) st68.symm (xs := [wr (low e+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i68,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m68
  obtain ⟨fr,w⟩ := stored (k := 64) ha h68.frame _ (by decide) m68
  rw [m65,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h68.store pc68 l68 fp68 df68 r68 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p65.join p68,?_⟩
  · rw [r68,r65 _ (by decide),h.first]
  · rw [r68,r65 _ (by decide),h.second]
  · intro g hg;rw [r68,r65 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

theorem stage1 (ha : admitted e m a) (h : Copying e a z s x y 73 1) (src : Source e a y) :
    ∃ t, Copying e a z t x y 81 2 ∧ Segment e s t [entry e 73 i73,entry e 76 i76]
      [rd (y+0) 8,wr (low e+96) 8] ∧ Keep s t := by
  let s73 := s
  have h73 := h.ready
  have ptr : s73.regs.get .rsi = addr (y+0) := by
    rw [h.second];rfl
  generalize st73 : step i73 s73 = s76
  obtain ⟨pc73,l73,fp73,df73,m73,x73,r73⟩ := exec73 h73.live st73.symm
  have p73 := single ha h73 i73 rfl (by decide) (by decide) st73.symm (xs := [rd (y+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h76 : Ready e a s76 76 := h73.move pc73 l73 fp73 df73 m73 .rax r73 ((r73 _ (by decide)).trans h73.slot)
  have val : s76.regs.get .rax = addr (u64At z (y+0)) := by
    rw [x73,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s76.regs.get .rsp + 88 = addr (low e+96) := by
    rw [h76.slot];exact (BitVec.ofNat_add (low e+8) 88).symm
  generalize st76 : step i76 s76 = s81
  obtain ⟨pc76,l76,fp76,df76,m76,r76⟩ := exec76 h76.live st76.symm
  have p76 := single ha h76 i76 rfl (by decide) (by decide) st76.symm (xs := [wr (low e+96) 8]) (by simp [accessOf,dataAccesses,operandAccess,i76,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m76
  obtain ⟨fr,w⟩ := stored (k := 96) ha h76.frame _ (by decide) m76
  rw [m73,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h76.store pc76 l76 fp76 df76 r76 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p73.join p76,?_⟩
  · rw [r76,r73 _ (by decide),h.first]
  · rw [r76,r73 _ (by decide),h.second]
  · intro g hg;rw [r76,r73 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

end Lantern.X86_64.MerkleBranch
