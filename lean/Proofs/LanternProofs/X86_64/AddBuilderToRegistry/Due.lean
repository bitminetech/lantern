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

def dueLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 30 i30,
    entry e 34 i34]

def dueData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (pos a idx+88) 8]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e a s 30) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (pos a idx))
    (gr11 : s.regs.get .r11 = addr (now m a))
    (gr10 : s.regs.get .r10 = addr (n)) :
    ∃ t, Ready e a t (if now m a < due m a idx then 43 else 36) ∧
      Segment e s t (dueLog e a idx) (dueData e a idx) ∧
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
  let s30 := s
  have h30 : Ready e a s30 30 := h
  have b30 : s30.mem.read = m := orig
  generalize st30 : step i30 s30 = s34
  obtain ⟨pc30,l30,df30,m30,cf30,zf30,r30⟩ := exec30 h30.live st30.symm
  have loc30 : s30.regs.get .rax + 88 = addr (pos a idx+88) := by rw [grax];exact (BitVec.ofNat_add _ _).symm

  have p30 := single ha h30 i30 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st30.symm
    (xs:=[rd (pos a idx+88) 8]) (by simp [accessOf,dataAccesses,operandAccess,i30,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc30)
  have h34 : Ready e a s34 34 := h30.store pc30 l30 df30 r30 (by unfold Frame;rw [m30];exact h30.frame) rfl
  have field30 := readWord (s:=s30) (itemSpan he hi (off:=88) (.inr rfl)).fit (show u64At s30.mem.read (pos a idx+88) = due m a idx from by rw [b30];rfl)
  rw [loc30,field30] at cf30 zf30
  have b34 : s34.mem.read = m := by rw [m30];exact b30
  obtain ⟨s36,h36,p34,m34,r34⟩ := branch34 ha h34 (now m a < due m a idx) (by
      simp only [Cc.eval,cf30,zf30,s30,gr11,Bool.and_eq_true,Bool.not_eq_true',
        decide_eq_false_iff_not,beq_eq_false_iff_ne,neDiff,
        addrVal (nowLt _ _),addrVal (show due m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)]
      omega)
  have b36 : s36.mem.read = m := by rw [m34];exact b34
  exact ⟨_,
    h36,
    (p30.join p34),
    b36,
    (by rw [r34, r30, grdi]),
    (by rw [r34, r30, grsi]),
    (by rw [r34, r30, grdx]),
    (by rw [r34, r30, grcx]),
    (by rw [r34, r30, gr8]),
    (by rw [r34, r30, gr9]),
    (by rw [r34, r30, grax]),
    (by rw [r34, r30, gr11]),
    (by rw [r34, r30, gr10])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
