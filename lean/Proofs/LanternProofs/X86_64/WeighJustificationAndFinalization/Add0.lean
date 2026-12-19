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

def add0Log (e : Env) (_a : Args) : Log := [
    entry e 215 i215,
    entry e 219 i219,
    entry e 223 i223]

def add0Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a 1) 8]


theorem runAdd0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 215)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if 2^64 ≤ (a.words 1).toNat+3 then 558 else 229) ∧
      Segment e s t (add0Log e a) (add0Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .rcx = addr ((a.words 1).toNat+3) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s215 := s
  have h215 : Ready e a s215 215 := h
  have b215 : s215.mem.read = s.mem.read := rfl
  generalize st215 : step i215 s215 = s219
  obtain ⟨pc215,l215,df215,m215,d215,r215⟩ := exec215 h215.live st215.symm
  have loc215 : s215.regs.get .r11 + 8 = addr (cell a 1) := by rw [gr11];apply plusAddr (y:=8);unfold cell;omega
  erw [loc215] at d215
  have p215 := single ha h215 i215 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st215.symm
    (xs:=[rd (cell a 1) 8]) (by simp [accessOf,dataAccesses,operandAccess,i215,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc215)
  have h219 : Ready e a s219 219 := h215.move pc215 l215 df215 m215 .rcx (by simp [sysvCalleeSaved])
    r215 (by rw [r215 _ (by decide)];exact h215.slot)
  have x215 : s219.regs.get .rcx = addr ((a.words 1).toNat) := by exact d215.trans (readWord (s:=s215) (cellSpan he 1 (by decide)).fit (show u64At s215.mem.read (cell a 1) = (a.words 1).toNat from by rw [b215,orig];exact he.words 1 (by decide)))
  have b219 : s219.mem.read = s.mem.read := by rw [m215]
  generalize st219 : step i219 s219 = s223
  obtain ⟨pc219,l219,df219,m219,cf219,d219,r219⟩ := exec219 h219.live st219.symm
  have p219 := single ha h219 i219 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st219.symm (xs:=[]) rfl
  have h223 : Ready e a s223 223 := h219.move pc219 l219 df219 m219 .rcx (by simp [sysvCalleeSaved])
    r219 (by rw [r219 _ (by decide)];exact h219.slot)
  have x219 : s223.regs.get .rcx = addr ((a.words 1).toNat+3) := by rw [d219,x215];exact plusAddr ((a.words 1).toNat) (3) ((a.words 1).toNat+3) (by rfl)
  have b223 : s223.mem.read = s.mem.read := by rw [m219];exact b219
  obtain ⟨s229,h229,p223,m223,r223⟩ := branch223 ha h223 (2^64 ≤ (a.words 1).toNat+3) (by
      simp only [Cc.eval,cf219,decide_eq_true_eq];erw [x215,addrVal (a.words 1).toNat_lt,show (3:Val).toNat = 3 from rfl])
  have b229 : s229.mem.read = s.mem.read := by rw [m223];exact b223
  exact ⟨_,
    h229,
    ((p215.join p219).join p223),
    b229,
    (by rw [r223, r219 .rdi (by decide), r215 .rdi (by decide), grdi]),
    (by rw [r223, r219 .rsi (by decide), r215 .rsi (by decide), grsi]),
    (by rw [r223, r219 .rdx (by decide), r215 .rdx (by decide), grdx]),
    (by rw [r223, x219]),
    (by rw [r223, r219 .r8 (by decide), r215 .r8 (by decide), gr8]),
    (by rw [r223, r219 .r9 (by decide), r215 .r9 (by decide), gr9]),
    (by rw [r223, r219 .r10 (by decide), r215 .r10 (by decide), gr10]),
    (by rw [r223, r219 .r11 (by decide), r215 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
