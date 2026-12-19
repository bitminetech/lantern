import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.X86_64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def setupLog (e : Env) (a : Args) : Log := [
    entry e 113 (i113 a.mode),
    entry e 118 i118,
    entry e 121 (i121 a.mode),
    entry e 127 i127]

def setupData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runSetup (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 113)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a)) :
    ∃ t, Ready e a t 129 ∧
      Segment e s t (setupLog e a) (setupData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (stake a) ∧
      t.regs.get .r8 = addr (window a.preset-0) ∧
      t.regs.get .rsi = addr (slash a 0) ∧
      t.regs.get .rax = addr (0) := by
  let s113 := s
  have h113 : Ready e a s113 113 := h
  have b113 : s113.mem.read = s.mem.read := rfl
  generalize st113 : step (i113 a.mode) s113 = s118
  obtain ⟨pc113,l113,df113,m113,d113,r113⟩ := exec113 a.mode h113.live st113.symm
  have p113 := single ha h113 (i113 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st113.symm (xs:=[]) rfl
  have h118 : Ready e a s118 118 := h113.move pc113 l113 df113 m113 .rsi (by simp [sysvCalleeSaved])
    r113 (by rw [r113 _ (by decide)];exact h113.slot)
  have x113 : s118.regs.get .rsi = addr (slashOffset a.preset) := by rw [d113];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  have b118 : s118.mem.read = s.mem.read := by rw [m113]
  generalize st118 : step i118 s118 = s121
  obtain ⟨pc118,l118,df118,m118,cf118,d118,r118⟩ := exec118 h118.live st118.symm
  have p118 := single ha h118 i118 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st118.symm (xs:=[]) rfl
  have h121 : Ready e a s121 121 := h118.move pc118 l118 df118 m118 .rsi (by simp [sysvCalleeSaved])
    r118 (by rw [r118 _ (by decide)];exact h118.slot)
  have x118 : s121.regs.get .rsi = addr (slash a 0) := by rw [d118,x113,r113 .rdi (by decide),grdi];exact plusAddr (slashOffset a.preset) (a.state) (slash a 0) (by unfold slash;omega)
  have b121 : s121.mem.read = s.mem.read := by rw [m118];exact b118
  generalize st121 : step (i121 a.mode) s121 = s127
  obtain ⟨pc121,l121,df121,m121,d121,r121⟩ := exec121 a.mode h121.live st121.symm
  have p121 := single ha h121 (i121 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st121.symm (xs:=[]) rfl
  have h127 : Ready e a s127 127 := h121.move pc121 l121 df121 m121 .r8 (by simp [sysvCalleeSaved])
    r121 (by rw [r121 _ (by decide)];exact h121.slot)
  have x121 : s127.regs.get .r8 = addr (window a.preset) := by rw [d121];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  have b127 : s127.mem.read = s.mem.read := by rw [m121];exact b121
  generalize st127 : step i127 s127 = s129
  obtain ⟨pc127,l127,df127,m127,d127,r127⟩ := exec127 h127.live st127.symm
  have p127 := single ha h127 i127 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st127.symm (xs:=[]) rfl
  have h129 : Ready e a s129 129 := h127.move pc127 l127 df127 m127 .rax (by simp [sysvCalleeSaved])
    r127 (by rw [r127 _ (by decide)];exact h127.slot)
  have x127 : s129.regs.get .rax = addr (0) := by exact d127
  have b129 : s129.mem.read = s.mem.read := by rw [m127];exact b127
  exact ⟨_,
    h129,
    (((p113.join p118).join p121).join p127),
    b129,
    (by rw [r127 .rdi (by decide), r121 .rdi (by decide), r118 .rdi (by decide), r113 .rdi (by decide), grdi]),
    (by rw [r127 .rcx (by decide), r121 .rcx (by decide), r118 .rcx (by decide), r113 .rcx (by decide), grcx]),
    (by rw [r127 .r11 (by decide), r121 .r11 (by decide), r118 .r11 (by decide), r113 .r11 (by decide), gr11]),
    (by rw [r127 .r8 (by decide),x121] <;> rfl),
    (by rw [r127 .rsi (by decide), r121 .rsi (by decide), x118]),
    x127⟩

end Lantern.Proofs.X86_64.ProcessSlashings
