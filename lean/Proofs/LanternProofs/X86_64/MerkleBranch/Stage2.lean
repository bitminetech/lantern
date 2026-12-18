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

theorem stage4 (ha : admitted e m a) (h : Copying e a z s x y 99 4) (src : Source e a x) :
    ∃ t, Copying e a z t x y 108 5 ∧ Segment e s t [entry e 99 i99,entry e 103 i103]
      [rd (x+16) 8,wr (low e+80) 8] ∧ Keep s t := by
  let s99 := s
  have h99 := h.ready
  have ptr : s99.regs.get .rdi + 16 = addr (x+16) := by
    rw [h.first];exact (BitVec.ofNat_add x 16).symm
  generalize st99 : step i99 s99 = s103
  obtain ⟨pc99,l99,fp99,df99,m99,x99,r99⟩ := exec99 h99.live st99.symm
  have p99 := single ha h99 i99 rfl (by decide) (by decide) st99.symm (xs := [rd (x+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i99,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h103 : Ready e a s103 103 := h99.move pc99 l99 fp99 df99 m99 .rax r99 ((r99 _ (by decide)).trans h99.slot)
  have val : s103.regs.get .rax = addr (u64At z (x+16)) := by
    rw [x99,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s103.regs.get .rsp + 72 = addr (low e+80) := by
    rw [h103.slot];exact (BitVec.ofNat_add (low e+8) 72).symm
  generalize st103 : step i103 s103 = s108
  obtain ⟨pc103,l103,fp103,df103,m103,r103⟩ := exec103 h103.live st103.symm
  have p103 := single ha h103 i103 rfl (by decide) (by decide) st103.symm (xs := [wr (low e+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i103,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m103
  obtain ⟨fr,w⟩ := stored (k := 80) ha h103.frame _ (by decide) m103
  rw [m99,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h103.store pc103 l103 fp103 df103 r103 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p99.join p103,?_⟩
  · rw [r103,r99 _ (by decide),h.first]
  · rw [r103,r99 _ (by decide),h.second]
  · intro g hg;rw [r103,r99 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

theorem stage5 (ha : admitted e m a) (h : Copying e a z s x y 108 5) (src : Source e a y) :
    ∃ t, Copying e a z t x y 117 6 ∧ Segment e s t [entry e 108 i108,entry e 112 i112]
      [rd (y+16) 8,wr (low e+112) 8] ∧ Keep s t := by
  let s108 := s
  have h108 := h.ready
  have ptr : s108.regs.get .rsi + 16 = addr (y+16) := by
    rw [h.second];exact (BitVec.ofNat_add y 16).symm
  generalize st108 : step i108 s108 = s112
  obtain ⟨pc108,l108,fp108,df108,m108,x108,r108⟩ := exec108 h108.live st108.symm
  have p108 := single ha h108 i108 rfl (by decide) (by decide) st108.symm (xs := [rd (y+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i108,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h112 : Ready e a s112 112 := h108.move pc108 l108 fp108 df108 m108 .rax r108 ((r108 _ (by decide)).trans h108.slot)
  have val : s112.regs.get .rax = addr (u64At z (y+16)) := by
    rw [x108,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s112.regs.get .rsp + 104 = addr (low e+112) := by
    rw [h112.slot];exact (BitVec.ofNat_add (low e+8) 104).symm
  generalize st112 : step i112 s112 = s117
  obtain ⟨pc112,l112,fp112,df112,m112,r112⟩ := exec112 h112.live st112.symm
  have p112 := single ha h112 i112 rfl (by decide) (by decide) st112.symm (xs := [wr (low e+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i112,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m112
  obtain ⟨fr,w⟩ := stored (k := 112) ha h112.frame _ (by decide) m112
  rw [m108,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h112.store pc112 l112 fp112 df112 r112 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p108.join p112,?_⟩
  · rw [r112,r108 _ (by decide),h.first]
  · rw [r112,r108 _ (by decide),h.second]
  · intro g hg;rw [r112,r108 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

end Lantern.X86_64.MerkleBranch
