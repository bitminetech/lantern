import LanternProofs.X86_64.MerkleRoot.Resume

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

private theorem bv_lsr1_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]


variable {idx cur : Nat} {v : Reference.MerkleRoot.Root}

def decision (e : Env) := [entry e 221 i221,entry e 229 i229,entry e 232 i232]
def advanceLog (e : Env) := decision e ++ [entry e 234 i234,entry e 238 i238,entry e 242 i242,entry e 245 i245,entry e 248 i248]

theorem decideNext (he : Entry m a) (ha : admitted e m a) (h : Resume e m a s p idx n v)
    (range : a.branch ≤ p ∧ p + 32*n = a.branch + 32*a.count) :
    ∃ t, Ready e a t (if n = 0 then 253 else 234) ∧ Segment e s t (decision e) [] ∧
      t.mem = s.mem ∧ t.regs.get .r15 = addr (low e+136) ∧
      ∀ g, g ≠ .r15 → t.regs.get g = s.regs.get g := by
  let s221 := s
  have h221 := h.ready
  generalize st221 : step i221 s221 = s229
  obtain ⟨pc221,l221,fp221,df221,m221,x221,r221⟩ := exec221 h221.live st221.symm
  have p221 := single ha h221 i221 rfl (by decide) (by decide) st221.symm (xs := []) (rfl)
  have h229 : Ready e a s229 229 := h221.move pc221 l221 fp221 df221 m221 .r15 r221 ((r221 _ (by decide)).trans h221.slot)
  obtain ⟨t,ht,w,mem,regs⟩ := branch229 ha h229 (n=0) (by
    rw [r221 _ (by decide),h.depth]
    have := he.levels
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)]
    rfl)
  refine ⟨_,ht,p221.join w,mem.trans m221,?_,?_⟩
  · rw [regs,x221,h221.slot];exact (BitVec.ofNat_add (low e+8) 128).symm
  · rw [regs];exact r221

theorem advance (he : Entry m a) (ha : admitted e m a) (h : Resume e m a s p idx (n+1) v)
    (hidx : idx < 2^64) (range : a.branch ≤ p ∧ p + 32*(n+1) = a.branch + 32*a.count) :
    ∃ t, Loop e m a t (p+32) (idx/2) n (low e+136) (join idx v (sibling m p (a.z p) idx)) ∧
      Segment e s t (advanceLog e) [] := by
  obtain ⟨s234,h234,path,mem,dst,regs⟩ := decideNext he ha h range
  change Ready e a s234 234 at h234
  generalize st234 : step i234 s234 = s238
  obtain ⟨pc234,l234,fp234,df234,m234,x234,r234⟩ := exec234 h234.live st234.symm
  have p234 := single ha h234 i234 rfl (by decide) (by decide) st234.symm (xs := []) (rfl)
  have h238 : Ready e a s238 238 := h234.move pc234 l234 fp234 df234 m234 .rbx r234 ((r234 _ (by decide)).trans h234.slot)
  generalize st238 : step i238 s238 = s242
  obtain ⟨pc238,l238,fp238,df238,m238,x238,r238⟩ := exec238 h238.live st238.symm
  have p238 := single ha h238 i238 rfl (by decide) (by decide) st238.symm (xs := []) (rfl)
  have h242 : Ready e a s242 242 := h238.move pc238 l238 fp238 df238 m238 .r13 r238 ((r238 _ (by decide)).trans h238.slot)
  generalize st242 : step i242 s242 = s245
  obtain ⟨pc242,l242,fp242,df242,m242,x242,r242⟩ := exec242 h242.live st242.symm
  have p242 := single ha h242 i242 rfl (by decide) (by decide) st242.symm (xs := []) (rfl)
  have h245 : Ready e a s245 245 := h242.move pc242 l242 fp242 df242 m242 .r12 r242 ((r242 _ (by decide)).trans h242.slot)
  generalize st245 : step i245 s245 = s248
  obtain ⟨pc245,l245,fp245,df245,m245,x245,r245⟩ := exec245 h245.live st245.symm
  have p245 := single ha h245 i245 rfl (by decide) (by decide) st245.symm (xs := []) (rfl)
  have h248 : Ready e a s248 248 := h245.move pc245 l245 fp245 df245 m245 .rbp r245 ((r245 _ (by decide)).trans h245.slot)
  have pc : s248.rip + addr 5 + (-173) = origin e + addr 80 := by
    rw [h248.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s248.rip + addr 5 + (-173)) = true := by
    rw [pc];exact bytesLoaded_canonical_at (initial ha).1 80 (by rw [bodySize];decide)
  let t := {s248 with rip := origin e + addr 80}
  have eq : t = step i248 s248 := by rw [i248,step_jmp_rel _ h248.live can,pc]
  have p248 := single ha h248 i248 rfl (by decide) (by decide) eq (xs := []) rfl
  have mm : s248.mem = s.mem := by rw [m245,m242,m238,m234,mem]
  refine ⟨t,⟨⟨rfl,h248.live,h248.slot,h248.fp,h248.df,h248.frame⟩,?_,?_,?_,?_,?_,?_,?_,?_,
    by omega,by omega,.inr rfl,?_,?_⟩,path.join ((((p234.join p238).join p242).join p245).join p248)⟩
  · exact (show Saved e s248.mem.read from mm.symm ▸ h.saved)
  · exact (show Original e m s248.mem.read from mm.symm ▸ h.original)
  · change s248.regs.get .rbx = _
    rw [r245 _ (by decide),r242 _ (by decide),r238 _ (by decide),x234,regs _ (by decide),h.branch]
    exact (BitVec.ofNat_add p 32).symm
  · change s248.regs.get .rbp = _
    rw [x245,r242 _ (by decide),r238 _ (by decide),r234 _ (by decide),regs _ (by decide),h.depth]
    rw [addr,BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _
  · change s248.regs.get .r12 = _
    rw [r245 _ (by decide),x242,r238 _ (by decide),r234 _ (by decide),regs _ (by decide),h.index]
    exact bv_lsr1_ofNat idx hidx
  · change s248.regs.get .r13 = _
    rw [r245 _ (by decide),r242 _ (by decide),x238,r234 _ (by decide),regs _ (by decide),h.root]
    rw [zNext range.1];exact (BitVec.ofNat_add (a.z p) 32).symm
  · change s248.regs.get .r14 = _
    rw [r245 _ (by decide),r242 _ (by decide),r238 _ (by decide),r234 _ (by decide),regs _ (by decide),h.out]
  · change s248.regs.get .r15 = _
    rw [r245 _ (by decide),r242 _ (by decide),r238 _ (by decide),r234 _ (by decide),dst]
  · change rootAt s248.mem.read _ = _
    rw [mm];exact h.length
  · change rootAt s248.mem.read _ = _
    rw [mm,h.digest,combineStep]

end Lantern.X86_64.MerkleRoot
