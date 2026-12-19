import LanternProofs.JustificationSpans
import LanternProofs.X86_64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def twicetotalLog (e : Env) (_a : Args) : Log := [
    entry e 24 i24,
    entry e 27 i27,
    entry e 30 i30]

def twicetotalData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.totalPtr) 8]


theorem runTwiceTotal (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 24)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.totalPtr))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (grax : s.regs.get .rax = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ t, Ready e a t (if 2^64 ≤ (a.total.toNat+a.total.toNat) then 558 else 36) ∧
      Segment e s t (twicetotalLog e a) (twicetotalData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)) ∧
      t.regs.get .rcx = addr (a.currPtr) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .rax = addr ((a.left.toNat+a.left.toNat)+a.left.toNat) := by
  let s24 := s
  have h24 : Ready e a s24 24 := h
  have b24 : s24.mem.read = s.mem.read := rfl
  generalize st24 : step i24 s24 = s27
  obtain ⟨pc24,l24,df24,m24,d24,r24⟩ := exec24 h24.live st24.symm
  have loc24 : s24.regs.get .rsi = addr (a.totalPtr) := by rw [grsi]
  erw [loc24] at d24
  have p24 := single ha h24 i24 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st24.symm
    (xs:=[rd (a.totalPtr) 8]) (by simp [accessOf,dataAccesses,operandAccess,i24,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc24)
  have h27 : Ready e a s27 27 := h24.move pc24 l24 df24 m24 .rsi (by simp [sysvCalleeSaved])
    r24 (by rw [r24 _ (by decide)];exact h24.slot)
  have x24 : s27.regs.get .rsi = addr (a.total.toNat) := by exact d24.trans (readWord (s:=s24) (totalSpan he).fit (show u64At s24.mem.read (a.totalPtr) = a.total.toNat from by rw [b24,orig];exact he.total))
  have b27 : s27.mem.read = s.mem.read := by rw [m24]
  generalize st27 : step i27 s27 = s30
  obtain ⟨pc27,l27,df27,m27,cf27,d27,r27⟩ := exec27 h27.live st27.symm
  have p27 := single ha h27 i27 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st27.symm (xs:=[]) rfl
  have h30 : Ready e a s30 30 := h27.move pc27 l27 df27 m27 .rsi (by simp [sysvCalleeSaved])
    r27 (by rw [r27 _ (by decide)];exact h27.slot)
  have x27 : s30.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)) := by rw [d27,x24];exact plusAddr (a.total.toNat) (a.total.toNat) ((a.total.toNat+a.total.toNat)) (by rfl)
  have b30 : s30.mem.read = s.mem.read := by rw [m27];exact b27
  obtain ⟨s36,h36,p30,m30,r30⟩ := branch30 ha h30 (2^64 ≤ (a.total.toNat+a.total.toNat)) (by
      simp only [Cc.eval,cf27,decide_eq_true_eq];erw [x24,addrVal a.total.toNat_lt])
  have b36 : s36.mem.read = s.mem.read := by rw [m30];exact b30
  exact ⟨_,
    h36,
    ((p24.join p27).join p30),
    b36,
    (by rw [r30, r27 .rdi (by decide), r24 .rdi (by decide), grdi]),
    (by rw [r30, x27]),
    (by rw [r30, r27 .rcx (by decide), r24 .rcx (by decide), grcx]),
    (by rw [r30, r27 .r8 (by decide), r24 .r8 (by decide), gr8]),
    (by rw [r30, r27 .rax (by decide), r24 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
