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

def add2Log (e : Env) (_a : Args) : Log := [
    entry e 293 i293,
    entry e 297 i297,
    entry e 301 i301]

def add2Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a 6) 8]


theorem runAdd2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 293)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if 2^64 ≤ (a.words 6).toNat+2 then 558 else 307) ∧
      Segment e s t (add2Log e a) (add2Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .rcx = addr ((a.words 6).toNat+2) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s293 := s
  have h293 : Ready e a s293 293 := h
  have b293 : s293.mem.read = s.mem.read := rfl
  generalize st293 : step i293 s293 = s297
  obtain ⟨pc293,l293,df293,m293,d293,r293⟩ := exec293 h293.live st293.symm
  have loc293 : s293.regs.get .r11 + 48 = addr (cell a 6) := by rw [gr11];apply plusAddr (y:=48);unfold cell;omega
  erw [loc293] at d293
  have p293 := single ha h293 i293 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st293.symm
    (xs:=[rd (cell a 6) 8]) (by simp [accessOf,dataAccesses,operandAccess,i293,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc293)
  have h297 : Ready e a s297 297 := h293.move pc293 l293 df293 m293 .rcx (by simp [sysvCalleeSaved])
    r293 (by rw [r293 _ (by decide)];exact h293.slot)
  have x293 : s297.regs.get .rcx = addr ((a.words 6).toNat) := by exact d293.trans (readWord (s:=s293) (cellSpan he 6 (by decide)).fit (show u64At s293.mem.read (cell a 6) = (a.words 6).toNat from by rw [b293,orig];exact he.words 6 (by decide)))
  have b297 : s297.mem.read = s.mem.read := by rw [m293]
  generalize st297 : step i297 s297 = s301
  obtain ⟨pc297,l297,df297,m297,cf297,d297,r297⟩ := exec297 h297.live st297.symm
  have p297 := single ha h297 i297 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st297.symm (xs:=[]) rfl
  have h301 : Ready e a s301 301 := h297.move pc297 l297 df297 m297 .rcx (by simp [sysvCalleeSaved])
    r297 (by rw [r297 _ (by decide)];exact h297.slot)
  have x297 : s301.regs.get .rcx = addr ((a.words 6).toNat+2) := by rw [d297,x293];exact plusAddr ((a.words 6).toNat) (2) ((a.words 6).toNat+2) (by rfl)
  have b301 : s301.mem.read = s.mem.read := by rw [m297];exact b297
  obtain ⟨s307,h307,p301,m301,r301⟩ := branch301 ha h301 (2^64 ≤ (a.words 6).toNat+2) (by
      simp only [Cc.eval,cf297,decide_eq_true_eq];erw [x293,addrVal (a.words 6).toNat_lt,show (2:Val).toNat = 2 from rfl])
  have b307 : s307.mem.read = s.mem.read := by rw [m301];exact b301
  exact ⟨_,
    h307,
    ((p293.join p297).join p301),
    b307,
    (by rw [r301, r297 .rdi (by decide), r293 .rdi (by decide), grdi]),
    (by rw [r301, r297 .rsi (by decide), r293 .rsi (by decide), grsi]),
    (by rw [r301, r297 .rdx (by decide), r293 .rdx (by decide), grdx]),
    (by rw [r301, x297]),
    (by rw [r301, r297 .r8 (by decide), r293 .r8 (by decide), gr8]),
    (by rw [r301, r297 .r9 (by decide), r293 .r9 (by decide), gr9]),
    (by rw [r301, r297 .r10 (by decide), r293 .r10 (by decide), gr10]),
    (by rw [r301, r297 .r11 (by decide), r293 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
