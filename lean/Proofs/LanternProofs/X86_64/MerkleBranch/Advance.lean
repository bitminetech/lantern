import LanternProofs.X86_64.MerkleBranch.Scalar3
import LanternProofs.X86_64.MerkleBranch.Resume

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

private theorem bv_lsr1_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]


variable {idx cur : Nat} {v : Reference.MerkleBranch.Root}

def advanceLog (e : Env) := [entry e 172 i172,entry e 180 i180,entry e 184 i184,entry e 187 i187,entry e 190 i190]

theorem advance (ha : admitted e m a) (h : Resume e m a s p idx (n+1) v)
    (hidx : idx < 2^64) (range : a.branch ≤ p ∧ p + 32*(n+1) = a.branch + 32*a.count) :
    ∃ t, Loop e m a t (p+32) (idx/2) n (low e+136) (join idx v (rootAt m p)) ∧
      Segment e s t (advanceLog e) [] := by
  let s172 := s
  have h172 := h.ready
  generalize st172 : step i172 s172 = s180
  obtain ⟨pc172,l172,fp172,df172,m172,x172,r172⟩ := exec172 h172.live st172.symm
  have p172 := single ha h172 i172 rfl (by decide) (by decide) st172.symm (xs := []) (rfl)
  have h180 : Ready e a s180 180 := h172.move pc172 l172 fp172 df172 m172 .r15 r172 ((r172 _ (by decide)).trans h172.slot)
  generalize st180 : step i180 s180 = s184
  obtain ⟨pc180,l180,fp180,df180,m180,x180,r180⟩ := exec180 h180.live st180.symm
  have p180 := single ha h180 i180 rfl (by decide) (by decide) st180.symm (xs := []) (rfl)
  have h184 : Ready e a s184 184 := h180.move pc180 l180 fp180 df180 m180 .rbx r180 ((r180 _ (by decide)).trans h180.slot)
  generalize st184 : step i184 s184 = s187
  obtain ⟨pc184,l184,fp184,df184,m184,x184,r184⟩ := exec184 h184.live st184.symm
  have p184 := single ha h184 i184 rfl (by decide) (by decide) st184.symm (xs := []) (rfl)
  have h187 : Ready e a s187 187 := h184.move pc184 l184 fp184 df184 m184 .r12 r184 ((r184 _ (by decide)).trans h184.slot)
  generalize st187 : step i187 s187 = s190
  obtain ⟨pc187,l187,fp187,df187,m187,x187,r187⟩ := exec187 h187.live st187.symm
  have p187 := single ha h187 i187 rfl (by decide) (by decide) st187.symm (xs := []) (rfl)
  have h190 : Ready e a s190 190 := h187.move pc187 l187 fp187 df187 m187 .rbp r187 ((r187 _ (by decide)).trans h187.slot)
  have pc : s190.rip + addr 5 + (-160) = origin e + addr 35 := by
    rw [h190.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s190.rip + addr 5 + (-160)) = true := by
    rw [pc];exact bytesLoaded_canonical_at (initial ha).1 35 (by rw [bodySize];decide)
  let t := {s190 with rip := origin e + addr 35}
  have eq : t = step i190 s190 := by rw [i190,step_jmp_rel _ h190.live can,pc]
  have p190 := single ha h190 i190 rfl (by decide) (by decide) eq (xs := []) rfl
  have mm : s190.mem = s.mem := m187.trans (m184.trans (m180.trans m172))
  refine ⟨t,⟨⟨rfl,h190.live,h190.slot,h190.fp,h190.df,h190.frame⟩,?_,?_,?_,?_,?_,?_,?_,?_,
    by omega,by omega,.inr rfl,?_⟩,(((p172.join p180).join p184).join p187).join p190⟩
  · exact (show Saved e s190.mem.read from mm.symm ▸ h.saved)
  · exact (show Original e m s190.mem.read from mm.symm ▸ h.original)
  · change s190.regs.get .rbx = _
    rw [r187 _ (by decide),r184 _ (by decide),x180,r172 _ (by decide),h.branch]
    exact (BitVec.ofNat_add p 32).symm
  · change s190.regs.get .rbp = _
    rw [x187,r184 _ (by decide),r180 _ (by decide),r172 _ (by decide),h.depth,addr,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · change s190.regs.get .r12 = _
    rw [r187 _ (by decide),x184,r180 _ (by decide),r172 _ (by decide),h.index]
    exact bv_lsr1_ofNat idx hidx
  · change s190.regs.get .r13 = _
    rw [r187 _ (by decide),r184 _ (by decide),r180 _ (by decide),r172 _ (by decide),h.root]
  · change s190.regs.get .r14 = _
    rw [r187 _ (by decide),r184 _ (by decide),r180 _ (by decide),r172 _ (by decide),h.out]
  · change s190.regs.get .r15 = _
    rw [r187 _ (by decide),r184 _ (by decide),r180 _ (by decide),x172,h172.slot]
    exact (BitVec.ofNat_add (low e+8) 128).symm
  · change rootAt s190.mem.read _ = _
    rw [mm];exact h.digest

end Lantern.X86_64.MerkleBranch
