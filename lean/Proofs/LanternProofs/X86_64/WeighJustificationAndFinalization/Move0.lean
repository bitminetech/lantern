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

def move0Log (e : Env) (_a : Args) : Log := [
    entry e 406 i406,
    entry e 410 i410]

def move0Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a 6) 8,
    wr (cell a 1) 8]


theorem runMove0 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (cell a 6) = (a.words 6).toNat)
    (h : Ready e a s 406)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 414 ∧
      Segment e s t (move0Log e a) (move0Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 1) 8 ((a.words 6).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s406 := s
  have h406 : Ready e a s406 406 := h
  have b406 : s406.mem.read = s.mem.read := rfl
  generalize st406 : step i406 s406 = s410
  obtain ⟨pc406,l406,df406,m406,d406,r406⟩ := exec406 h406.live st406.symm
  have loc406 : s406.regs.get .r11 + 48 = addr (cell a 6) := by rw [gr11];apply plusAddr (y:=48);unfold cell;omega
  erw [loc406] at d406
  have p406 := single ha h406 i406 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st406.symm
    (xs:=[rd (cell a 6) 8]) (by simp [accessOf,dataAccesses,operandAccess,i406,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc406)
  have h410 : Ready e a s410 410 := h406.move pc406 l406 df406 m406 .rax (by simp [sysvCalleeSaved])
    r406 (by rw [r406 _ (by decide)];exact h406.slot)
  have x406 : s410.regs.get .rax = addr ((a.words 6).toNat) := by exact d406.trans (readWord (s:=s406) (cellSpan he 6 (by decide)).fit (show u64At s406.mem.read (cell a 6) = (a.words 6).toNat from by rw [b406];exact load))
  have b410 : s410.mem.read = s.mem.read := by rw [m406]
  generalize st410 : step i410 s410 = s414
  obtain ⟨pc410,l410,df410,m410,r410⟩ := exec410 h410.live st410.symm
  have loc410 : s410.regs.get .r11 + 8 = addr (cell a 1) := by rw [r406 .r11 (by decide),gr11];apply plusAddr (y:=8);unfold cell;omega
  erw [loc410] at m410
  have p410 := single ha h410 i410 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st410.symm
    (xs:=[wr (cell a 1) 8]) (by simp [accessOf,dataAccesses,operandAccess,i410,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc410)
  obtain ⟨fr410,data410,same410⟩ := publish (t:=s414) h410.frame (cellSpan he 1 (by decide)).fit
    (cellSpan he 1 (by decide)).wr (n:=(a.words 6).toNat) (a.words 6).toNat_lt (by rw [m410,x406])
  have wr410 : Wrote s410.mem.read s414.mem.read (cell a 1) 8 ((a.words 6).toNat) := ⟨data410.2,same410⟩
  have h414 : Ready e a s414 414 := h410.store pc410 l410 df410 r410 fr410 rfl
  rw [b410] at wr410
  have b414 := wr410
  exact ⟨_,
    h414,
    (p406.join p410),
    b414,
    (by rw [r410, r406 .rdi (by decide), grdi]),
    (by rw [r410, r406 .rdx (by decide), grdx]),
    (by rw [r410, r406 .r8 (by decide), gr8]),
    (by rw [r410, r406 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
