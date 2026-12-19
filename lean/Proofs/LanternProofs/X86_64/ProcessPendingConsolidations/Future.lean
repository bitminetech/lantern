import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}
def futureLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 67 i67,
    entry e 71 i71,
    entry e 74 i74]

def futureData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a (src a idx)+120) 8]


theorem runFuture (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs)
    (hi : idx < a.count)
    (h : Ready e a s 67)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a))
    (gr11 : s.regs.get .r11 = addr (src a idx))
    (grax : s.regs.get .rax = addr (record a (src a idx))) :
    ∃ t, Ready e a t (if following a < withdraw a idx then 154 else 76) ∧
      Segment e s t (futureLog e a idx) (futureData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) ∧
      t.regs.get .r11 = addr (src a idx) ∧
      t.regs.get .rax = addr (record a (src a idx)) := by
  let s67 := s
  have h67 : Ready e a s67 67 := h
  have b67 : s67.mem.read = s.mem.read := rfl
  generalize st67 : step i67 s67 = s71
  obtain ⟨pc67,l67,df67,m67,d67,r67⟩ := exec67 h67.live st67.symm
  have loc67 : s67.regs.get .rax + 120 = addr (record a (src a idx)+120) := by rw [grax];exact (BitVec.ofNat_add (record a (src a idx)) 120).symm
  erw [loc67] at d67
  have p67 := single ha h67 i67 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st67.symm
    (xs:=[rd (record a (src a idx)+120) 8]) (by simp [accessOf,dataAccesses,operandAccess,i67,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc67)
  have h71 : Ready e a s71 71 := h67.move pc67 l67 df67 m67 .r10 (by simp [sysvCalleeSaved])
    r67 (by rw [r67 _ (by decide)];exact h67.slot)
  have x67 : s71.regs.get .r10 = addr (withdraw a idx) := by exact d67.trans (readWord (s:=s67) (itemAligned he hi (off:=120) (by decide) (by decide)).fit (show u64At s67.mem.read (record a (src a idx)+120) = withdraw a idx from by rw [b67];exact (read.read (itemAligned he hi (off:=120) (by decide) (by decide)).toInput).trans (rows he hi).2.1))
  have b71 : s71.mem.read = s.mem.read := by rw [m67]
  generalize st71 : step i71 s71 = s74
  obtain ⟨pc71,l71,df71,m71,cf71,zf71,r71⟩ := exec71 h71.live st71.symm
  have p71 := single ha h71 i71 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st71.symm (xs:=[]) rfl
  have h74 : Ready e a s74 74 := h71.store pc71 l71 df71 r71 (by unfold Frame;rw [m71];exact h71.frame) rfl
  have b74 : s74.mem.read = s.mem.read := by rw [m71];exact b71
  obtain ⟨s76,h76,p74,m74,r74⟩ := branch74 ha h74 (following a < withdraw a idx) (by
      simp only [Cc.eval,cf71,decide_eq_true_eq];erw [r67 .r8 (by decide),gr8,x67,addrVal (followingLt a),addrVal (withdrawLt ..)])
  have b76 : s76.mem.read = s.mem.read := by rw [m74];exact b74
  exact ⟨_,
    h76,
    ((p67.join p71).join p74),
    b76,
    (by rw [r74, r71, r67 .rdi (by decide), grdi]),
    (by rw [r74, r71, r67 .rsi (by decide), grsi]),
    (by rw [r74, r71, r67 .rdx (by decide), grdx]),
    (by rw [r74, r71, r67 .rcx (by decide), grcx]),
    (by rw [r74, r71, r67 .r8 (by decide), gr8]),
    (by rw [r74, r71, r67 .r11 (by decide), gr11]),
    (by rw [r74, r71, r67 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
