import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Stage
import LanternProofs.X86_64.ComputeCommittee.Scalar6
import LanternProofs.X86_64.ComputeCommittee.Scalar7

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
theorem Loop.carry (h : Loop e m a s i j) (ht : Ready e a t k) (mem : t.mem = s.mem)
    (reg : t.regs = s.regs) : Loop e m a t k j := by
  refine ⟨ht,by rw [mem];exact h.savedData,by rw [mem];exact h.count,by rw [mem];exact h.list,
    ?_,?_,?_,?_,?_,?_⟩ <;> rw [reg]
  exact h.input
  exact h.seed
  exact h.work
  exact h.cursor
  exact h.last
  exact h.dest

def testLog (e : Env) := [entry e 140 i140,entry e 143 i143]
def checkedLog (e : Env) := [entry e 176 i176,entry e 179 i179]

theorem checkLoop (l : Layout m a) (ha : admitted e m a) (hi : j ≤ width m a) (h : Loop e m a s 140 j) :
    ∃ t, Loop e m a t (if j ≠ width m a then 145 else 203) j ∧ Segment e s t (testLog e) [] := by
  have g : Good m a := ⟨l.valid.1,l.valid.2.1⟩
  let s140 := s
  have h140 : Ready e a s140 140 := h.toReady
  generalize st140 : X86.step i140 s140 = s143
  obtain ⟨pc140,l140,fp140,df140,m140,cf140,r140⟩ := exec140 h140.live st140.symm
  have p140 := single ha h140 i140 rfl (by decide) (by decide) st140.symm (xs := []) (rfl)
  have h143 : Ready e a s143 143 := h140.store pc140 l140 fp140 df140 r140 (by unfold Frame;rw [m140];exact h140.frame) rfl

  obtain ⟨t,ht,w,mm,r⟩ := branch143 ha h143 (j ≠ width m a) (by
    change (!s143.flags.cf) = true ↔ _
    rw [cf140,show s140.regs.get .r12 = _ from h.cursor,show s140.regs.get .r13 = _ from h.last,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound g).2,Nat.mod_eq_of_lt (curLt g hi)]
    simp [Nat.not_lt,curDone hi])
  exact ⟨_,h.carry ht (mm.trans m140) (r.trans r140),p140.join w⟩

theorem checked (ha : admitted e m a) (h : Loop e m a s 176 j) (ok : s.regs.get .rax = 0#64)
    (value : u64At s.mem.read (buf e+16) = selected m a j) :
    ∃ t, Loop e m a t 181 j ∧ u64At t.mem.read (buf e+16) = selected m a j ∧ Segment e s t (checkedLog e) [] := by
  let s176 := s
  have h176 : Ready e a s176 176 := h.toReady
  generalize st176 : X86.step i176 s176 = s179
  obtain ⟨pc176,l176,fp176,df176,m176,zf176,r176⟩ := exec176 h176.live st176.symm
  have p176 := single ha h176 i176 rfl (by decide) (by decide) st176.symm (xs := []) (rfl)
  have h179 : Ready e a s179 179 := h176.store pc176 l176 fp176 df176 r176 (by unfold Frame;rw [m176];exact h176.frame) rfl

  obtain ⟨t,ht,w,mm,r⟩ := branch179 ha h179 True (by
    change (!s179.flags.zf) = true ↔ _
    rw [zf176,show s176.regs.get .rax = _ from ok]
    decide)
  exact ⟨_,h.carry ht (mm.trans m176) (r.trans r176),by rw [mm,m176];exact value,p176.join w⟩

end Lantern.X86_64.ComputeCommittee
