import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def balanceLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 36 i36,
    entry e 41 i41]

def balanceData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (pos a idx+72) 8]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e a s 36) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (pos a idx))
    (gr11 : s.regs.get .r11 = addr (now m a))
    (gr10 : s.regs.get .r10 = addr (n)) :
    ∃ t, Ready e a t (if funds m a idx = 0 then 94 else 43) ∧
      Segment e s t (balanceLog e a idx) (balanceData e a idx) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.version) ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (pos a idx) ∧
      t.regs.get .r11 = addr (now m a) ∧
      t.regs.get .r10 = addr (n) := by
  let s36 := s
  have h36 : Ready e a s36 36 := h
  have b36 : s36.mem.read = m := orig
  generalize st36 : step i36 s36 = s41
  obtain ⟨pc36,l36,df36,m36,zf36,r36⟩ := exec36 h36.live st36.symm
  have loc36 : s36.regs.get .rax + 72 = addr (pos a idx+72) := by rw [grax];exact (BitVec.ofNat_add _ _).symm

  have p36 := single ha h36 i36 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st36.symm
    (xs:=[rd (pos a idx+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i36,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc36)
  have h41 : Ready e a s41 41 := h36.store pc36 l36 df36 r36 (by unfold Frame;rw [m36];exact h36.frame) rfl
  have field36 := readWord (s:=s36) (itemSpan he hi (off:=72) (.inl rfl)).fit (show u64At s36.mem.read (pos a idx+72) = funds m a idx from by rw [b36];rfl)
  rw [loc36,field36] at zf36
  have b41 : s41.mem.read = m := by rw [m36];exact b36
  obtain ⟨s43,h43,p41,m41,r41⟩ := branch41 ha h41 (funds m a idx = 0) (by
      simp only [Cc.eval,zf36,beq_iff_eq];exact addrZero (show funds m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _))
  have b43 : s43.mem.read = m := by rw [m41];exact b41
  exact ⟨_,
    h43,
    (p36.join p41),
    b43,
    (by rw [r41, r36, grdi]),
    (by rw [r41, r36, grsi]),
    (by rw [r41, r36, grdx]),
    (by rw [r41, r36, grcx]),
    (by rw [r41, r36, gr8]),
    (by rw [r41, r36, gr9]),
    (by rw [r41, r36, grax]),
    (by rw [r41, r36, gr11]),
    (by rw [r41, r36, gr10])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
