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
def aliasLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 76 i76,
    entry e 80 i80,
    entry e 83 i83]

def aliasData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (ticket a idx+8) 8]


theorem runAlias (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs)
    (hi : idx < a.count)
    (h : Ready e a s 76)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a))
    (gr11 : s.regs.get .r11 = addr (src a idx))
    (grax : s.regs.get .rax = addr (record a (src a idx))) :
    ∃ t, Ready e a t (if src a idx = dst a idx then 144 else 85) ∧
      Segment e s t (aliasLog e a idx) (aliasData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) ∧
      t.regs.get .r11 = addr (src a idx) ∧
      t.regs.get .rax = addr (record a (src a idx)) ∧
      t.regs.get .r9 = addr (dst a idx) := by
  let s76 := s
  have h76 : Ready e a s76 76 := h
  have b76 : s76.mem.read = s.mem.read := rfl
  generalize st76 : step i76 s76 = s80
  obtain ⟨pc76,l76,df76,m76,d76,r76⟩ := exec76 h76.live st76.symm
  have loc76 : s76.regs.get .rsi + 8 = addr (ticket a idx+8) := by rw [grsi];exact (BitVec.ofNat_add (ticket a idx) 8).symm
  erw [loc76] at d76
  have p76 := single ha h76 i76 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st76.symm
    (xs:=[rd (ticket a idx+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i76,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc76)
  have h80 : Ready e a s80 80 := h76.move pc76 l76 df76 m76 .r9 (by simp [sysvCalleeSaved])
    r76 (by rw [r76 _ (by decide)];exact h76.slot)
  have x76 : s80.regs.get .r9 = addr (dst a idx) := by exact d76.trans (readWord (s:=s76) (ticketSpan he hi (off:=8) (by decide)).fit (show u64At s76.mem.read (ticket a idx+8) = dst a idx from by rw [b76];exact (read.read (ticketSpan he hi (off:=8) (by decide)).toInput).trans (he.queue idx hi).2))
  have b80 : s80.mem.read = s.mem.read := by rw [m76]
  generalize st80 : step i80 s80 = s83
  obtain ⟨pc80,l80,df80,m80,cf80,zf80,r80⟩ := exec80 h80.live st80.symm
  have p80 := single ha h80 i80 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st80.symm (xs:=[]) rfl
  have h83 : Ready e a s83 83 := h80.store pc80 l80 df80 r80 (by unfold Frame;rw [m80];exact h80.frame) rfl
  have b83 : s83.mem.read = s.mem.read := by rw [m80];exact b80
  obtain ⟨s85,h85,p83,m83,r83⟩ := branch83 ha h83 (src a idx = dst a idx) (by
      simp only [Cc.eval,zf80];rw [r76 .r11 (by decide),gr11,x76];exact wordEq (srcLt ..) (dstLt ..))
  have b85 : s85.mem.read = s.mem.read := by rw [m83];exact b83
  exact ⟨_,
    h85,
    ((p76.join p80).join p83),
    b85,
    (by rw [r83, r80, r76 .rdi (by decide), grdi]),
    (by rw [r83, r80, r76 .rsi (by decide), grsi]),
    (by rw [r83, r80, r76 .rdx (by decide), grdx]),
    (by rw [r83, r80, r76 .rcx (by decide), grcx]),
    (by rw [r83, r80, r76 .r8 (by decide), gr8]),
    (by rw [r83, r80, r76 .r11 (by decide), gr11]),
    (by rw [r83, r80, r76 .rax (by decide), grax]),
    (by rw [r83, r80, x76])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
