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

def add1Log (e : Env) (_a : Args) : Log := [
    entry e 254 i254,
    entry e 258 i258,
    entry e 262 i262]

def add1Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a 1) 8]


theorem runAdd1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 254)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (src))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if 2^64 ≤ (a.words 1).toNat+2 then 558 else 268) ∧
      Segment e s t (add1Log e a) (add1Data e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (src) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .rcx = addr ((a.words 1).toNat+2) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s254 := s
  have h254 : Ready e a s254 254 := h
  have b254 : s254.mem.read = s.mem.read := rfl
  generalize st254 : step i254 s254 = s258
  obtain ⟨pc254,l254,df254,m254,d254,r254⟩ := exec254 h254.live st254.symm
  have loc254 : s254.regs.get .r11 + 8 = addr (cell a 1) := by rw [gr11];apply plusAddr (y:=8);unfold cell;omega
  erw [loc254] at d254
  have p254 := single ha h254 i254 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st254.symm
    (xs:=[rd (cell a 1) 8]) (by simp [accessOf,dataAccesses,operandAccess,i254,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc254)
  have h258 : Ready e a s258 258 := h254.move pc254 l254 df254 m254 .rcx (by simp [sysvCalleeSaved])
    r254 (by rw [r254 _ (by decide)];exact h254.slot)
  have x254 : s258.regs.get .rcx = addr ((a.words 1).toNat) := by exact d254.trans (readWord (s:=s254) (cellSpan he 1 (by decide)).fit (show u64At s254.mem.read (cell a 1) = (a.words 1).toNat from by rw [b254,orig];exact he.words 1 (by decide)))
  have b258 : s258.mem.read = s.mem.read := by rw [m254]
  generalize st258 : step i258 s258 = s262
  obtain ⟨pc258,l258,df258,m258,cf258,d258,r258⟩ := exec258 h258.live st258.symm
  have p258 := single ha h258 i258 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st258.symm (xs:=[]) rfl
  have h262 : Ready e a s262 262 := h258.move pc258 l258 df258 m258 .rcx (by simp [sysvCalleeSaved])
    r258 (by rw [r258 _ (by decide)];exact h258.slot)
  have x258 : s262.regs.get .rcx = addr ((a.words 1).toNat+2) := by rw [d258,x254];exact plusAddr ((a.words 1).toNat) (2) ((a.words 1).toNat+2) (by rfl)
  have b262 : s262.mem.read = s.mem.read := by rw [m258];exact b258
  obtain ⟨s268,h268,p262,m262,r262⟩ := branch262 ha h262 (2^64 ≤ (a.words 1).toNat+2) (by
      simp only [Cc.eval,cf258,decide_eq_true_eq];erw [x254,addrVal (a.words 1).toNat_lt,show (2:Val).toNat = 2 from rfl])
  have b268 : s268.mem.read = s.mem.read := by rw [m262];exact b262
  exact ⟨_,
    h268,
    ((p254.join p258).join p262),
    b268,
    (by rw [r262, r258 .rdi (by decide), r254 .rdi (by decide), grdi]),
    (by rw [r262, r258 .rsi (by decide), r254 .rsi (by decide), grsi]),
    (by rw [r262, r258 .rdx (by decide), r254 .rdx (by decide), grdx]),
    (by rw [r262, x258]),
    (by rw [r262, r258 .r8 (by decide), r254 .r8 (by decide), gr8]),
    (by rw [r262, r258 .r9 (by decide), r254 .r9 (by decide), gr9]),
    (by rw [r262, r258 .r10 (by decide), r254 .r10 (by decide), gr10]),
    (by rw [r262, r258 .r11 (by decide), r254 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
