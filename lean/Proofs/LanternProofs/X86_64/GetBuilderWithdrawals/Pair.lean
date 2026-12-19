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

def pairLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 118 i118,
    entry e 122 i122,
    entry e 126 i126,
    entry e 129 i129]

def pairData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (dest a idx+40) 8,
    rd (source a idx+32) 8,
    wr (dest a idx+48) 8]


theorem runPair (ha : admitted e m a) (he : Entry m a)
    (hi : idx < count a)
    (h : Ready e a s 118) (orig : Bank m a (5 + idx*6) s.mem.read)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (a.first + idx))
    (grdx : s.regs.get .rdx = addr (n))
    (grcx : s.regs.get .rcx = addr (dest a idx))
    (gr9 : s.regs.get .r9 = addr (2^40)) :
    ∃ t, Ready e a t 133 ∧
      Segment e s t (pairLog e a idx) (pairData e a idx) ∧
      Bank m a (5 + idx*6+2) t.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (a.first + idx) ∧
      t.regs.get .rdx = addr (n) ∧
      t.regs.get .rcx = addr (dest a idx) ∧
      t.regs.get .r9 = addr (2^40) := by
  let s118 := s
  have h118 : Ready e a s118 118 := h
  have b118 : Bank m a (5 + idx*6) s118.mem.read := orig
  generalize st118 : step i118 s118 = s122
  obtain ⟨pc118,l118,df118,m118,r118⟩ := exec118 h118.live st118.symm
  have loc118 : s118.regs.get .rcx + 40 = addr (dest a idx+40) := by rw [grcx];exact (BitVec.ofNat_add (dest a idx) 40).symm
  rw [loc118] at m118
  have p118 := single ha h118 i118 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st118.symm
    (xs:=[wr (dest a idx+40) 8]) (by simp [accessOf,dataAccesses,operandAccess,i118,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc118)
  obtain ⟨fr118,data118,same118⟩ := publish (t:=s122) h118.frame (destSpan he hi (off:=40) (by decide) (by decide)).fit
    (destSpan he hi (off:=40) (by decide) (by decide)).wr (n:=a.first + idx) (valueLt b118.ok hi m 0) (by rw [m118,grsi])
  have wr118 : Wrote s118.mem.read s122.mem.read (dest a idx+40) 8 (a.first + idx) := ⟨data118.2,same118⟩
  have h122 : Ready e a s122 122 := h118.store pc118 l118 df118 r118 fr118 rfl
  have b122 := Bank.item (j:=0) b118 he hi (by decide) wr118
  generalize st122 : step i122 s122 = s126
  obtain ⟨pc122,l122,df122,m122,d122,r122⟩ := exec122 h122.live st122.symm
  have loc122 : s122.regs.get .rdi + 32 = addr (source a idx+32) := by rw [r118,grdi];exact (BitVec.ofNat_add (source a idx) 32).symm
  rw [loc122] at d122
  have p122 := single ha h122 i122 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st122.symm
    (xs:=[rd (source a idx+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i122,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc122)
  have h126 : Ready e a s126 126 := h122.move pc122 l122 df122 m122 .r8 (by simp [sysvCalleeSaved])
    r122 (by rw [r122 _ (by decide)];exact h122.slot)
  have x122 : s126.regs.get .r8 = addr (u64At m (source a idx+32)) := by exact d122.trans (readWord (s:=s122) (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide)).fit (show u64At s122.mem.read (source a idx+32) = u64At m (source a idx+32) from b122.read he (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide))))
  have b126 : Bank m a (5 + idx*6+1) s126.mem.read := by rw [m122];exact b122
  generalize st126 : step i126 s126 = s129
  obtain ⟨pc126,l126,df126,m126,d126,r126⟩ := exec126 h126.live st126.symm
  have p126 := single ha h126 i126 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st126.symm (xs:=[]) rfl
  have h129 : Ready e a s129 129 := h126.move pc126 l126 df126 m126 .r8 (by simp [sysvCalleeSaved])
    r126 (by rw [r126 _ (by decide)];exact h126.slot)
  have x126 : s129.regs.get .r8 = addr (flagged m (source a idx+32)) := by rw [d126,x122,r122 .r9 (by decide),r118,gr9,flag]
  have b129 : Bank m a (5 + idx*6+1) s129.mem.read := by rw [m126];exact b126
  generalize st129 : step i129 s129 = s133
  obtain ⟨pc129,l129,df129,m129,r129⟩ := exec129 h129.live st129.symm
  have loc129 : s129.regs.get .rcx + 48 = addr (dest a idx+48) := by rw [r126 .rcx (by decide),r122 .rcx (by decide),r118,grcx];exact (BitVec.ofNat_add (dest a idx) 48).symm
  rw [loc129] at m129
  have p129 := single ha h129 i129 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st129.symm
    (xs:=[wr (dest a idx+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i129,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc129)
  obtain ⟨fr129,data129,same129⟩ := publish (t:=s133) h129.frame (destSpan he hi (off:=48) (by decide) (by decide)).fit
    (destSpan he hi (off:=48) (by decide) (by decide)).wr (n:=flagged m (source a idx+32)) (valueLt b129.ok hi m 1) (by rw [m129,x126])
  have wr129 : Wrote s129.mem.read s133.mem.read (dest a idx+48) 8 (flagged m (source a idx+32)) := ⟨data129.2,same129⟩
  have h133 : Ready e a s133 133 := h129.store pc129 l129 df129 r129 fr129 rfl
  have b133 := Bank.item (j:=1) b129 he hi (by decide) wr129
  exact ⟨_,
    h133,
    (((p118.join p122).join p126).join p129),
    b133,
    (by rw [r129, r126 .rdi (by decide), r122 .rdi (by decide), r118, grdi]),
    (by rw [r129, r126 .rsi (by decide), r122 .rsi (by decide), r118, grsi]),
    (by rw [r129, r126 .rdx (by decide), r122 .rdx (by decide), r118, grdx]),
    (by rw [r129, r126 .rcx (by decide), r122 .rcx (by decide), r118, grcx]),
    (by rw [r129, r126 .r9 (by decide), r122 .r9 (by decide), r118, gr9])⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals
