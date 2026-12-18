import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Test

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




variable {j : Nat}
def loadLog (e : Env) := [entry e 181 i181,entry e 186 i186]
def loadAcc (e : Env) (a : Args) (x : Nat) := [rd (buf e+16) 8,rd (source a x) 8]

theorem loadMember (l : Layout m a) (hi : j < width m a) (ha : admitted e m a) (h : Loop e m a s 181 j)
    (ix : u64At s.mem.read (buf e+16) = selected m a j) :
    ∃ t, Loop e m a t 191 j ∧ t.regs.get .rax = addr (memberAt m a j) ∧
      Segment e s t (loadLog e) (loadAcc e a (selected m a j)) := by
  have lt := selectedLt l.valid hi
  have same (q) (r : Source a q) : s.mem.read q = m q :=
    (h.frame q (r.sep l.entry) (fun st => (ha.2.1.stackApart q (inStack ha st)).2.1 r.read)).trans (ha.2.1.memory q)
  have val := sourceValue l hi same

  let s181 := s
  have h181 : Ready e a s181 181 := h.toReady
  have loc181 : s181.regs.get .rsp + 48 = addr (buf e+16) := by
    rw [h181.slot];exact (BitVec.ofNat_add (low e+8) 48).symm
  generalize st181 : X86.step i181 s181 = s186
  obtain ⟨pc181,l181,fp181,df181,m181,x181,r181⟩ := exec181 h181.live st181.symm
  have p181 := single ha h181 i181 rfl (by decide) (by decide) st181.symm (xs := [rd (buf e+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i181,Ea.addr,Ea.offset,rd,Size.bytes];exact loc181)
  have h186 : Ready e a s186 186 := h181.move pc181 l181 fp181 df181 m181 .rax r181 ((r181 _ (by decide)).trans h181.slot)

  have value181 : s186.regs.get .rax = addr (selected m a j) := by
    rw [x181,loc181]
    apply BitVec.eq_of_toNat_eq
    rw [readSize_q_u64At s181.mem _ _ (fun _ => rfl) (show Fits (buf e+16) 8 from lowFit ha (i := 56) (by decide)),
      ← ix,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  have loc186 : s186.regs.get .rbx + s186.regs.get .rax * 8 + 24 = addr (source a (selected m a j)) := by
    rw [value181,r181 _ (by decide),show s181.regs.get .rbx = _ from h.input,source,Nat.mul_comm 8]
    simp only [addr,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
    congr 1
    exact BitVec.add_comm _ _
  generalize st186 : X86.step i186 s186 = s191
  obtain ⟨pc186,l186,fp186,df186,m186,x186,r186⟩ := exec186 h186.live st186.symm
  have p186 := single ha h186 i186 rfl (by decide) (by decide) st186.symm (xs := [rd (source a (selected m a j)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i186,Ea.addr,Ea.offset,rd,Size.bytes];exact loc186)
  have h191 : Ready e a s191 191 := h186.move pc186 l186 fp186 df186 m186 .rax r186 ((r186 _ (by decide)).trans h186.slot)

  have value : s191.regs.get .rax = addr (memberAt m a j) := by
    rw [x186,loc186,m181]
    apply BitVec.eq_of_toNat_eq
    rw [readSize_q_u64At s181.mem _ _ (fun _ => rfl) (l.entry.sourceFit lt),
      ← val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  refine ⟨_,⟨h191,by rw [m186,m181];exact h.savedData,
    by rw [m186,m181];exact h.count,by rw [m186,m181];exact h.list,?_,?_,?_,?_,?_,?_⟩,value,p181.join p186⟩
  · rw [r186 _ (by decide),r181 _ (by decide)];exact h.input
  · rw [r186 _ (by decide),r181 _ (by decide)];exact h.seed
  · rw [r186 _ (by decide),r181 _ (by decide)];exact h.work
  · rw [r186 _ (by decide),r181 _ (by decide)];exact h.cursor
  · rw [r186 _ (by decide),r181 _ (by decide)];exact h.last
  · rw [r186 _ (by decide),r181 _ (by decide)];exact h.dest

end Lantern.X86_64.ComputeCommittee
