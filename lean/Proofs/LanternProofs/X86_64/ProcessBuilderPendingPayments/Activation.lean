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
def activationLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 117 i117,
    entry e 121 i121,
    entry e 124 i124]

def activationData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a idx+104) 8]


theorem runActivation (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (hi : idx < a.validators)
    (h : Ready e a s 117)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if current a < (a.activation idx).toNat then 148 else 126) ∧
      Segment e s t (activationLog e a idx) (activationData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (entryAt a a.count) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (acc) := by
  let s117 := s
  have h117 : Ready e a s117 117 := h
  have b117 : s117.mem.read = s.mem.read := rfl
  generalize st117 : step i117 s117 = s121
  obtain ⟨pc117,l117,df117,m117,d117,r117⟩ := exec117 h117.live st117.symm
  have loc117 : s117.regs.get .rsi + 104 = addr (record a idx+104) := by rw [grsi];apply plusAddr (y:=104);omega
  erw [loc117] at d117
  have p117 := single ha h117 i117 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st117.symm
    (xs:=[rd (record a idx+104) 8]) (by simp [accessOf,dataAccesses,operandAccess,i117,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc117)
  have h121 : Ready e a s121 121 := h117.move pc117 l117 df117 m117 .rax (by simp [sysvCalleeSaved])
    r117 (by rw [r117 _ (by decide)];exact h117.slot)
  have x117 : s121.regs.get .rax = addr ((a.activation idx).toNat) := by exact d117.trans (readWord (s:=s117) (itemSpan he hi (off:=104) (by decide) (by decide)).fit (show u64At s117.mem.read (record a idx+104) = (a.activation idx).toNat from by rw [b117,orig];exact he.activation idx hi))
  have b121 : s121.mem.read = s.mem.read := by rw [m117]
  generalize st121 : step i121 s121 = s124
  obtain ⟨pc121,l121,df121,m121,cf121,zf121,r121⟩ := exec121 h121.live st121.symm
  have p121 := single ha h121 i121 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st121.symm (xs:=[]) rfl
  have h124 : Ready e a s124 124 := h121.store pc121 l121 df121 r121 (by unfold Frame;rw [m121];exact h121.frame) rfl
  have b124 : s124.mem.read = s.mem.read := by rw [m121];exact b121
  obtain ⟨s126,h126,p124,m124,r124⟩ := branch124 ha h124 (current a < (a.activation idx).toNat) (by
      simp only [Cc.eval,cf121,decide_eq_true_eq];erw [r117 .rdx (by decide),grdx,x117,addrVal (currentLt a),addrVal (a.activation idx).toNat_lt])
  have b126 : s126.mem.read = s.mem.read := by rw [m124];exact b124
  exact ⟨_,
    h126,
    ((p117.join p121).join p124),
    b126,
    (by rw [r124, r121, r117 .rdi (by decide), grdi]),
    (by rw [r124, r121, r117 .rcx (by decide), grcx]),
    (by rw [r124, r121, r117 .r9 (by decide), gr9]),
    (by rw [r124, r121, r117 .r10 (by decide), gr10]),
    (by rw [r124, r121, r117 .r8 (by decide), gr8]),
    (by rw [r124, r121, r117 .rsi (by decide), grsi]),
    (by rw [r124, r121, r117 .rdx (by decide), grdx]),
    (by rw [r124, r121, r117 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
