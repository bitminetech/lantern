import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def queueLog (e : Env) (a : Args) : Log := [
    entry e 20 i20,
    entry e 23 (i23 a.preset),
    entry e 30 i30,
    entry e 33 i33]

def queueData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a+8) 8]


theorem runQueue (ha : admitted e m a) (he : Entry m a)
    (valid : ¬limit a < a.used)
    (h : Ready e a s 20) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.number))
    (grdx : s.regs.get .rdx = addr (limit a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (a.used)) :
    ∃ t, Ready e a t (if space a < a.queued then 38 else 35) ∧
      Segment e s t (queueLog e a) (queueData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.number) ∧
      t.regs.get .rdx = addr (space a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (a.queued) := by
  let s20 := s
  have h20 : Ready e a s20 20 := h
  have b20 : s20.mem.read = m := orig
  generalize st20 : step i20 s20 = s23
  obtain ⟨pc20,l20,df20,m20,d20,r20⟩ := exec20 h20.live st20.symm
  have p20 := single ha h20 i20 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st20.symm (xs:=[]) rfl
  have h23 : Ready e a s23 23 := h20.move pc20 l20 df20 m20 .rdx (by simp [sysvCalleeSaved])
    r20 (by rw [r20 _ (by decide)];exact h20.slot)
  have x20 : s23.regs.get .rdx = addr (space a) := by rw [d20,grdx,gr8,spaceEq valid]
  have b23 : s23.mem.read = m := by rw [m20];exact b20
  generalize st23 : step (i23 a.preset) s23 = s30
  obtain ⟨pc23,l23,df23,m23,d23,r23⟩ := exec23 a.preset h23.live st23.symm
  have loc23 : s23.regs.get .rdi + addr (AddBuilderToRegistry.lastField a.preset + 8) = addr (field a+8) := by rw [r20 .rdi (by decide),grdi];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  rw [loc23] at d23
  have p23 := single ha h23 (i23 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st23.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.preset = pr at loc23 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i23,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc23 ⊢ <;> exact loc23)
  have h30 : Ready e a s30 30 := h23.move pc23 l23 df23 m23 .r8 (by simp [sysvCalleeSaved])
    r23 (by rw [r23 _ (by decide)];exact h23.slot)
  have x23 : s30.regs.get .r8 = addr (a.queued) := by exact d23.trans (readWord (s:=s23) (fieldSpan he 8 (.inr rfl)).fit (show u64At s23.mem.read (field a+8) = a.queued from by rw [b23];exact he.length))
  have b30 : s30.mem.read = m := by rw [m23];exact b23
  generalize st30 : step i30 s30 = s33
  obtain ⟨pc30,l30,df30,m30,zf30,r30⟩ := exec30 h30.live st30.symm
  have p30 := single ha h30 i30 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st30.symm (xs:=[]) rfl
  have h33 : Ready e a s33 33 := h30.store pc30 l30 df30 r30 (by unfold Frame;rw [m30];exact h30.frame) rfl
  have b33 : s33.mem.read = m := by rw [m30];exact b30
  obtain ⟨s35,h35,p33,m33,r33⟩ := branch33 ha h33 (space a < a.queued) (by
      simp only [Cc.eval,zf30,decide_eq_true_eq];rw [r23 .rdx (by decide),x20,x23,AddBuilderToRegistry.addrVal (spaceLt a),AddBuilderToRegistry.addrVal (he.queuedLt)])
  have b35 : s35.mem.read = m := by rw [m33];exact b33
  exact ⟨_,
    h35,
    (((p20.join p23).join p30).join p33),
    b35,
    (by rw [r33, r30, r23 .rdi (by decide), r20 .rdi (by decide), grdi]),
    (by rw [r33, r30, r23 .rsi (by decide), r20 .rsi (by decide), grsi]),
    (by rw [r33, r30, r23 .rdx (by decide), x20]),
    (by rw [r33, r30, r23 .rcx (by decide), r20 .rcx (by decide), grcx]),
    (by rw [r33, r30, x23])⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals
