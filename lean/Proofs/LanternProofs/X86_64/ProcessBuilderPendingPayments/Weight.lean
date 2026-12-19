import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def weightLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 218 i218,
    entry e 221 i221,
    entry e 224 i224]

def weightData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (pay a (7 * idx)) 8]


theorem runWeight (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (pay a (7 * idx)) = weight a idx)
    (_hi : idx < slots a)
    (ok : total a < 2^64)
    (h : Ready e a s 218)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k)) :
    ∃ t, Ready e a t (if weight a idx < quorum a then 273 else 226) ∧
      Segment e s t (weightLog e a idx) (weightData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) := by
  let s218 := s
  have h218 : Ready e a s218 218 := h
  have b218 : s218.mem.read = s.mem.read := rfl
  generalize st218 : step i218 s218 = s221
  obtain ⟨pc218,l218,df218,m218,d218,r218⟩ := exec218 h218.live st218.symm
  have loc218 : s218.regs.get .rsi = addr (pay a (7 * idx)) := by rw [grsi]
  erw [loc218] at d218
  have p218 := single ha h218 i218 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st218.symm
    (xs:=[rd (pay a (7 * idx)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i218,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc218)
  have h221 : Ready e a s221 221 := h218.move pc218 l218 df218 m218 .rax (by simp [sysvCalleeSaved])
    r218 (by rw [r218 _ (by decide)];exact h218.slot)
  have x218 : s221.regs.get .rax = addr (weight a idx) := by exact d218.trans (readWord (s:=s218) (paySpan he (i:=7 * idx) (by omega)).fit (show u64At s218.mem.read (pay a (7 * idx)) = weight a idx from by rw [b218];exact load))
  have b221 : s221.mem.read = s.mem.read := by rw [m218]
  generalize st221 : step i221 s221 = s224
  obtain ⟨pc221,l221,df221,m221,cf221,zf221,r221⟩ := exec221 h221.live st221.symm
  have p221 := single ha h221 i221 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st221.symm (xs:=[]) rfl
  have h224 : Ready e a s224 224 := h221.store pc221 l221 df221 r221 (by unfold Frame;rw [m221];exact h221.frame) rfl
  have b224 : s224.mem.read = s.mem.read := by rw [m221];exact b221
  obtain ⟨s226,h226,p224,m224,r224⟩ := branch224 ha h224 (weight a idx < quorum a) (by
      simp only [Cc.eval,cf221,decide_eq_true_eq];erw [x218,r218 .r8 (by decide),gr8,addrVal (show weight a idx < 2^64 from (a.words _).toNat_lt),addrVal (quorumLt a ok)])
  have b226 : s226.mem.read = s.mem.read := by rw [m224];exact b224
  exact ⟨_,
    h226,
    ((p218.join p221).join p224),
    b226,
    (by rw [r224, r221, r218 .rdi (by decide), grdi]),
    (by rw [r224, r221, r218 .rsi (by decide), grsi]),
    (by rw [r224, r221, r218 .rdx (by decide), grdx]),
    (by rw [r224, r221, r218 .rcx (by decide), grcx]),
    (by rw [r224, r221, r218 .r8 (by decide), gr8]),
    (by rw [r224, r221, r218 .r9 (by decide), gr9]),
    (by rw [r224, r221, r218 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
