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
def recent3Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 167 i167,
    entry e 171 i171,
    entry e 174 i174]

def recent3Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (slash a (idx+3)) 8]


theorem runRecent3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (_hi : idx+4 ≤ window a.preset)
    (small : acc < 2^64)
    (h : Ready e a s 167)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (gr8 : s.regs.get .r8 = addr (window a.preset - idx))
    (grsi : s.regs.get .rsi = addr (slash a idx))
    (grax : s.regs.get .rax = addr (acc)) :
    ∃ t, Ready e a t (if 2^64 ≤ acc+(a.slashes (idx+3)).toNat then 432 else 180) ∧
      Segment e s t (recent3Log e a idx) (recent3Data e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (stake a) ∧
      t.regs.get .r8 = addr (window a.preset - idx) ∧
      t.regs.get .rsi = addr (slash a idx) ∧
      t.regs.get .rax = addr (acc+(a.slashes (idx+3)).toNat) := by
  let s167 := s
  have h167 : Ready e a s167 167 := h
  have b167 : s167.mem.read = s.mem.read := rfl
  generalize st167 : step i167 s167 = s171
  obtain ⟨pc167,l167,df167,m167,d167,r167⟩ := exec167 h167.live st167.symm
  have loc167 : s167.regs.get .rsi + 24 = addr (slash a (idx+3)) := by rw [grsi];apply plusAddr (y:=24);unfold slash;omega
  erw [loc167] at d167
  have p167 := single ha h167 i167 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st167.symm
    (xs:=[rd (slash a (idx+3)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i167,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc167)
  have h171 : Ready e a s171 171 := h167.move pc167 l167 df167 m167 .r9 (by simp [sysvCalleeSaved])
    r167 (by rw [r167 _ (by decide)];exact h167.slot)
  have x167 : s171.regs.get .r9 = addr ((a.slashes (idx+3)).toNat) := by exact d167.trans (readWord (s:=s167) (slashSpan he (i:=(idx+3)) (by omega)).fit (show u64At s167.mem.read (slash a (idx+3)) = (a.slashes (idx+3)).toNat from by rw [b167,orig];exact he.slashes (idx+3) (by omega)))
  have b171 : s171.mem.read = s.mem.read := by rw [m167]
  generalize st171 : step i171 s171 = s174
  obtain ⟨pc171,l171,df171,m171,cf171,d171,r171⟩ := exec171 h171.live st171.symm
  have p171 := single ha h171 i171 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st171.symm (xs:=[]) rfl
  have h174 : Ready e a s174 174 := h171.move pc171 l171 df171 m171 .rax (by simp [sysvCalleeSaved])
    r171 (by rw [r171 _ (by decide)];exact h171.slot)
  have x171 : s174.regs.get .rax = addr (acc+(a.slashes (idx+3)).toNat) := by rw [d171,r167 .rax (by decide),grax,x167];exact plusAddr (acc) ((a.slashes (idx+3)).toNat) (acc+(a.slashes (idx+3)).toNat) (by omega)
  have b174 : s174.mem.read = s.mem.read := by rw [m171];exact b171
  obtain ⟨s180,h180,p174,m174,r174⟩ := branch174 ha h174 (2^64 ≤ acc+(a.slashes (idx+3)).toNat) (by
      simp only [Cc.eval,cf171,decide_eq_true_eq];erw [r167 .rax (by decide),grax,x167,addrVal small,addrVal (a.slashes _).toNat_lt])
  have b180 : s180.mem.read = s.mem.read := by rw [m174];exact b174
  exact ⟨_,
    h180,
    ((p167.join p171).join p174),
    b180,
    (by rw [r174, r171 .rdi (by decide), r167 .rdi (by decide), grdi]),
    (by rw [r174, r171 .rcx (by decide), r167 .rcx (by decide), grcx]),
    (by rw [r174, r171 .r11 (by decide), r167 .r11 (by decide), gr11]),
    (by rw [r174, r171 .r8 (by decide), r167 .r8 (by decide), gr8]),
    (by rw [r174, r171 .rsi (by decide), r167 .rsi (by decide), grsi]),
    (by rw [r174, x171])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
