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
def recent2Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 154 i154,
    entry e 158 i158,
    entry e 161 i161]

def recent2Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (slash a (idx+2)) 8]


theorem runRecent2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (_hi : idx+4 ≤ window a.preset)
    (small : acc < 2^64)
    (h : Ready e a s 154)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (gr8 : s.regs.get .r8 = addr (window a.preset - idx))
    (grsi : s.regs.get .rsi = addr (slash a idx))
    (grax : s.regs.get .rax = addr (acc)) :
    ∃ t, Ready e a t (if 2^64 ≤ acc+(a.slashes (idx+2)).toNat then 432 else 167) ∧
      Segment e s t (recent2Log e a idx) (recent2Data e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (stake a) ∧
      t.regs.get .r8 = addr (window a.preset - idx) ∧
      t.regs.get .rsi = addr (slash a idx) ∧
      t.regs.get .rax = addr (acc+(a.slashes (idx+2)).toNat) := by
  let s154 := s
  have h154 : Ready e a s154 154 := h
  have b154 : s154.mem.read = s.mem.read := rfl
  generalize st154 : step i154 s154 = s158
  obtain ⟨pc154,l154,df154,m154,d154,r154⟩ := exec154 h154.live st154.symm
  have loc154 : s154.regs.get .rsi + 16 = addr (slash a (idx+2)) := by rw [grsi];apply plusAddr (y:=16);unfold slash;omega
  erw [loc154] at d154
  have p154 := single ha h154 i154 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st154.symm
    (xs:=[rd (slash a (idx+2)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i154,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc154)
  have h158 : Ready e a s158 158 := h154.move pc154 l154 df154 m154 .r9 (by simp [sysvCalleeSaved])
    r154 (by rw [r154 _ (by decide)];exact h154.slot)
  have x154 : s158.regs.get .r9 = addr ((a.slashes (idx+2)).toNat) := by exact d154.trans (readWord (s:=s154) (slashSpan he (i:=(idx+2)) (by omega)).fit (show u64At s154.mem.read (slash a (idx+2)) = (a.slashes (idx+2)).toNat from by rw [b154,orig];exact he.slashes (idx+2) (by omega)))
  have b158 : s158.mem.read = s.mem.read := by rw [m154]
  generalize st158 : step i158 s158 = s161
  obtain ⟨pc158,l158,df158,m158,cf158,d158,r158⟩ := exec158 h158.live st158.symm
  have p158 := single ha h158 i158 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st158.symm (xs:=[]) rfl
  have h161 : Ready e a s161 161 := h158.move pc158 l158 df158 m158 .rax (by simp [sysvCalleeSaved])
    r158 (by rw [r158 _ (by decide)];exact h158.slot)
  have x158 : s161.regs.get .rax = addr (acc+(a.slashes (idx+2)).toNat) := by rw [d158,r154 .rax (by decide),grax,x154];exact plusAddr (acc) ((a.slashes (idx+2)).toNat) (acc+(a.slashes (idx+2)).toNat) (by omega)
  have b161 : s161.mem.read = s.mem.read := by rw [m158];exact b158
  obtain ⟨s167,h167,p161,m161,r161⟩ := branch161 ha h161 (2^64 ≤ acc+(a.slashes (idx+2)).toNat) (by
      simp only [Cc.eval,cf158,decide_eq_true_eq];erw [r154 .rax (by decide),grax,x154,addrVal small,addrVal (a.slashes _).toNat_lt])
  have b167 : s167.mem.read = s.mem.read := by rw [m161];exact b161
  exact ⟨_,
    h167,
    ((p154.join p158).join p161),
    b167,
    (by rw [r161, r158 .rdi (by decide), r154 .rdi (by decide), grdi]),
    (by rw [r161, r158 .rcx (by decide), r154 .rcx (by decide), grcx]),
    (by rw [r161, r158 .r11 (by decide), r154 .r11 (by decide), gr11]),
    (by rw [r161, r158 .r8 (by decide), r154 .r8 (by decide), gr8]),
    (by rw [r161, r158 .rsi (by decide), r154 .rsi (by decide), grsi]),
    (by rw [r161, x158])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
