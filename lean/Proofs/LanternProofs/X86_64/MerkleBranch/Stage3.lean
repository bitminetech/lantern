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

theorem stage6 (ha : admitted e m a) (h : Copying e a z s x y 117 6) (src : Source e a x) :
    ∃ t, Copying e a z t x y 126 7 ∧ Segment e s t [entry e 117 i117,entry e 121 i121]
      [rd (x+24) 8,wr (low e+88) 8] ∧ Keep s t := by
  let s117 := s
  have h117 := h.ready
  have ptr : s117.regs.get .rdi + 24 = addr (x+24) := by
    rw [h.first];exact (BitVec.ofNat_add x 24).symm
  generalize st117 : step i117 s117 = s121
  obtain ⟨pc117,l117,fp117,df117,m117,x117,r117⟩ := exec117 h117.live st117.symm
  have p117 := single ha h117 i117 rfl (by decide) (by decide) st117.symm (xs := [rd (x+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i117,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h121 : Ready e a s121 121 := h117.move pc117 l117 fp117 df117 m117 .rax r117 ((r117 _ (by decide)).trans h117.slot)
  have val : s121.regs.get .rax = addr (u64At z (x+24)) := by
    rw [x117,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s121.regs.get .rsp + 80 = addr (low e+88) := by
    rw [h121.slot];exact (BitVec.ofNat_add (low e+8) 80).symm
  generalize st121 : step i121 s121 = s126
  obtain ⟨pc121,l121,fp121,df121,m121,r121⟩ := exec121 h121.live st121.symm
  have p121 := single ha h121 i121 rfl (by decide) (by decide) st121.symm (xs := [wr (low e+88) 8]) (by simp [accessOf,dataAccesses,operandAccess,i121,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m121
  obtain ⟨fr,w⟩ := stored (k := 88) ha h121.frame _ (by decide) m121
  rw [m117,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h121.store pc121 l121 fp121 df121 r121 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p117.join p121,?_⟩
  · rw [r121,r117 _ (by decide),h.first]
  · rw [r121,r117 _ (by decide),h.second]
  · intro g hg;rw [r121,r117 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

theorem stage7 (ha : admitted e m a) (h : Copying e a z s x y 126 7) (src : Source e a y) :
    ∃ t, Copying e a z t x y 135 8 ∧ Segment e s t [entry e 126 i126,entry e 130 i130]
      [rd (y+24) 8,wr (low e+120) 8] ∧ Keep s t := by
  let s126 := s
  have h126 := h.ready
  have ptr : s126.regs.get .rsi + 24 = addr (y+24) := by
    rw [h.second];exact (BitVec.ofNat_add y 24).symm
  generalize st126 : step i126 s126 = s130
  obtain ⟨pc126,l126,fp126,df126,m126,x126,r126⟩ := exec126 h126.live st126.symm
  have p126 := single ha h126 i126 rfl (by decide) (by decide) st126.symm (xs := [rd (y+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i126,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h130 : Ready e a s130 130 := h126.move pc126 l126 fp126 df126 m126 .rax r126 ((r126 _ (by decide)).trans h126.slot)
  have val : s130.regs.get .rax = addr (u64At z (y+24)) := by
    rw [x126,ptr]
    exact copied ha src h.partialPair (by decide)
  have loc : s130.regs.get .rsp + 112 = addr (low e+120) := by
    rw [h130.slot];exact (BitVec.ofNat_add (low e+8) 112).symm
  generalize st130 : step i130 s130 = s135
  obtain ⟨pc130,l130,fp130,df130,m130,r130⟩ := exec130 h130.live st130.symm
  have p130 := single ha h130 i130 rfl (by decide) (by decide) st130.symm (xs := [wr (low e+120) 8]) (by simp [accessOf,dataAccesses,operandAccess,i130,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc,val] at m130
  obtain ⟨fr,w⟩ := stored (k := 120) ha h130.frame _ (by decide) m130
  rw [m126,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)] at w
  refine ⟨_,⟨h130.store pc130 l130 fp130 df130 r130 fr rfl,?_,?_,
    h.partialPair.next (lowFit ha (i := 40) (by decide)) (by decide) w⟩,p126.join p130,?_⟩
  · rw [r130,r126 _ (by decide),h.first]
  · rw [r130,r126 _ (by decide),h.second]
  · intro g hg;rw [r130,r126 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]

end Lantern.X86_64.MerkleBranch
