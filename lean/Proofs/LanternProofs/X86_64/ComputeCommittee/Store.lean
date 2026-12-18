import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Jump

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
def writeLog (e : Env) := [entry e 191 i191,entry e 194 i194,entry e 198 i198,entry e 201 i201]
def writeAcc (a : Args) (j : Nat) := [wr (slot a j) 8]
theorem publishMember (l : Layout m a) (hi : j < width m a) (ha : admitted e m a) (h : Loop e m a s 191 j)
    (val : s.regs.get .rax = addr (memberAt m a j)) :
    ∃ t, Loop e m a t 140 (j+1) ∧ Segment e s t (writeLog e) (writeAcc a j) := by
  let s191 := s
  have h191 : Ready e a s191 191 := h.toReady
  have dest : s191.regs.get .r15 = addr (slot a j) := h.dest
  generalize st191 : X86.step i191 s191 = s194
  obtain ⟨pc191,l191,fp191,df191,m191,r191⟩ := exec191 h191.live st191.symm
  have p191 := single ha h191 i191 rfl (by decide) (by decide) st191.symm (xs := [wr (slot a j) 8]) (by simp [accessOf,dataAccesses,operandAccess,i191,Ea.addr,Ea.offset,wr,Size.bytes];exact dest)

  rw [dest] at m191
  obtain ⟨fr,sv,wr⟩ := outputStore ha h191 h.savedData (l.slotFit hi) (fun _ => l.slotRange hi)
    m191 (x := memberAt m a j) (by rw [show s191.regs.get .rax = _ from val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show memberAt m a j < 2^64 from GetRandaoMix.u64At_lt _ _)])
  have h194 : Ready e a s194 194 := h191.store pc191 l191 fp191 df191 r191 fr rfl
  generalize st194 : X86.step i194 s194 = s198
  obtain ⟨pc194,l194,fp194,df194,m194,x194,r194⟩ := exec194 h194.live st194.symm
  have p194 := single ha h194 i194 rfl (by decide) (by decide) st194.symm (xs := []) (rfl)
  have h198 : Ready e a s198 198 := h194.move pc194 l194 fp194 df194 m194 .r15 r194 ((r194 _ (by decide)).trans h194.slot)
  generalize st198 : X86.step i198 s198 = s201
  obtain ⟨pc198,l198,fp198,df198,m198,x198,r198⟩ := exec198 h198.live st198.symm
  have p198 := single ha h198 i198 rfl (by decide) (by decide) st198.symm (xs := []) (rfl)
  have h201 : Ready e a s201 201 := h198.move pc198 l198 fp198 df198 m198 .r12 r198 ((r198 _ (by decide)).trans h198.slot)

  obtain ⟨t,ht,p201,m201,r201⟩ := goto201 ha h201
  have mm : t.mem = s194.mem := by rw [m201,m198,m194]
  have cnt : u64At s194.mem.read (buf e) = len m a := by
    refine (wordEq (lowFit ha (i := 40) (n := 8) (by decide)) ?_).trans h.count
    exact fun q hq => wr.frame q (fun z =>
      (ha.2.1.stackApart q (inStack ha (inBuffer ha (by unfold Within buf at *;omega)))).2.2 (l.slotRange hi z))
  refine ⟨_,⟨ht,by rw [mm];exact sv,by rw [mm];exact cnt,
    by rw [mm];exact h.list.step l hi wr,?_,?_,?_,?_,?_,?_⟩,((p191.join p194).join p198).join p201⟩
  · rw [r201,r198 _ (by decide),r194 _ (by decide),r191];exact h.input
  · rw [r201,r198 _ (by decide),r194 _ (by decide),r191];exact h.seed
  · rw [r201,r198 _ (by decide),r194 _ (by decide),r191];exact h.work
  · rw [r201,x198,r194 _ (by decide),r191,show s191.regs.get .r12 = _ from h.cursor,← Nat.add_assoc]
    exact (BitVec.ofNat_add _ 1).symm
  · rw [r201,r198 _ (by decide),r194 _ (by decide),r191];exact h.last
  · rw [r201,r198 _ (by decide),x194,r191,dest,show slot a (j+1) = slot a j+8 by unfold slot;omega]
    exact (BitVec.ofNat_add _ 8).symm

end Lantern.X86_64.ComputeCommittee
