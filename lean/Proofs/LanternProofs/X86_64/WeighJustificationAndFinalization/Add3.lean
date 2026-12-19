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

def add3Log (e : Env) (_a : Args) : Log := [
    entry e 332 i332,
    entry e 336 i336,
    entry e 340 i340]

def add3Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a 6) 8]


theorem runAdd3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 332)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if 2^64 ≤ (a.words 6).toNat+1 then 558 else 346) ∧
      Segment e s t (add3Log e a) (add3Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .rcx = addr ((a.words 6).toNat+1) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s332 := s
  have h332 : Ready e a s332 332 := h
  have b332 : s332.mem.read = s.mem.read := rfl
  generalize st332 : step i332 s332 = s336
  obtain ⟨pc332,l332,df332,m332,d332,r332⟩ := exec332 h332.live st332.symm
  have loc332 : s332.regs.get .r11 + 48 = addr (cell a 6) := by rw [gr11];apply plusAddr (y:=48);unfold cell;omega
  erw [loc332] at d332
  have p332 := single ha h332 i332 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st332.symm
    (xs:=[rd (cell a 6) 8]) (by simp [accessOf,dataAccesses,operandAccess,i332,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc332)
  have h336 : Ready e a s336 336 := h332.move pc332 l332 df332 m332 .rcx (by simp [sysvCalleeSaved])
    r332 (by rw [r332 _ (by decide)];exact h332.slot)
  have x332 : s336.regs.get .rcx = addr ((a.words 6).toNat) := by exact d332.trans (readWord (s:=s332) (cellSpan he 6 (by decide)).fit (show u64At s332.mem.read (cell a 6) = (a.words 6).toNat from by rw [b332,orig];exact he.words 6 (by decide)))
  have b336 : s336.mem.read = s.mem.read := by rw [m332]
  generalize st336 : step i336 s336 = s340
  obtain ⟨pc336,l336,df336,m336,cf336,d336,r336⟩ := exec336 h336.live st336.symm
  have p336 := single ha h336 i336 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st336.symm (xs:=[]) rfl
  have h340 : Ready e a s340 340 := h336.move pc336 l336 df336 m336 .rcx (by simp [sysvCalleeSaved])
    r336 (by rw [r336 _ (by decide)];exact h336.slot)
  have x336 : s340.regs.get .rcx = addr ((a.words 6).toNat+1) := by rw [d336,x332];exact plusAddr ((a.words 6).toNat) (1) ((a.words 6).toNat+1) (by rfl)
  have b340 : s340.mem.read = s.mem.read := by rw [m336];exact b336
  obtain ⟨s346,h346,p340,m340,r340⟩ := branch340 ha h340 (2^64 ≤ (a.words 6).toNat+1) (by
      simp only [Cc.eval,cf336,decide_eq_true_eq];erw [x332,addrVal (a.words 6).toNat_lt,show (1:Val).toNat = 1 from rfl])
  have b346 : s346.mem.read = s.mem.read := by rw [m340];exact b340
  exact ⟨_,
    h346,
    ((p332.join p336).join p340),
    b346,
    (by rw [r340, r336 .rdi (by decide), r332 .rdi (by decide), grdi]),
    (by rw [r340, r336 .rsi (by decide), r332 .rsi (by decide), grsi]),
    (by rw [r340, r336 .rdx (by decide), r332 .rdx (by decide), grdx]),
    (by rw [r340, x336]),
    (by rw [r340, r336 .r8 (by decide), r332 .r8 (by decide), gr8]),
    (by rw [r340, r336 .r9 (by decide), r332 .r9 (by decide), gr9]),
    (by rw [r340, r336 .r10 (by decide), r332 .r10 (by decide), gr10]),
    (by rw [r340, r336 .r11 (by decide), r332 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
