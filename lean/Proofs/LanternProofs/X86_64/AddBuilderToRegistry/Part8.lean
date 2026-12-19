import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Basic

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
def log8 (e : Env) (_a : Args) := [
    entry e 335 i335,
    entry e 338 i338]
def data8 (_e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess := [
    rd (a.amount+0) 8,
    wr (target m a+72) 8]

theorem run8 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 335) (bank : Bank m a 28 s.mem.read)
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 342 ∧
      Segment e s t (log8 e a) (data8 e m a) ∧
      Bank m a 29 t.mem.read ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (target m a) := by
  let s335 := s
  have h335 : Ready e a s335 335 := h
  have b335 : Bank m a 28 s335.mem.read := bank
  have fit335 : Fits (a.amount+0) 8 := by
    have := he.amountFit
    unfold Fits at *
    omega
  have span335 (q : Reference.Address) (hq : Within (a.amount+0) 8 q) : Input a q := by
    right; right; right; left; unfold Within at *;omega
  generalize st335 : step i335 s335 = s338
  obtain ⟨pc335,l335,df335,m335,d335,r335⟩ := exec335 h335.live st335.symm
  have loc335 : s335.regs.get .r8 = addr (a.amount+0) := by rw [gr8];rfl
  rw [loc335] at d335
  have p335 := single ha h335 i335 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st335.symm
    (xs:=[rd (a.amount+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i335,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc335)
  have h338 : Ready e a s338 338 := h335.move pc335 l335 df335 m335 .r10 (by simp [sysvCalleeSaved])
    r335 (by rw [r335 _ (by decide)];exact h335.slot)
  have x335 : s338.regs.get .r10 = addr (u64At m (a.amount+0)) := by exact d335.trans (readWord (s:=s335) fit335 (show u64At s335.mem.read (a.amount+0) = u64At m (a.amount+0) from (b335.input he fit335 span335)))
  have b338 : Bank m a 28 s338.mem.read := by rw [m335]; exact b335
  generalize st338 : step i338 s338 = s342
  obtain ⟨pc338,l338,df338,m338,r338⟩ := exec338 h338.live st338.symm
  have loc338 : s338.regs.get .rax + 72 = addr (target m a+72) := by rw [r335 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 72).symm
  rw [loc338] at m338
  have p338 := single ha h338 i338 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st338.symm
    (xs:=[wr (target m a+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i338,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc338)
  obtain ⟨fr338,data338,same338⟩ := publish (t:=s342) h338.frame (fit he b338.ready (off:=72) (n:=8) (by decide))
    (output he b338.ready (by decide)) (n:=u64At m (a.amount+0)) (ComputeForkVersion.u64At_lt _ _) (by rw [m338,x335])
  have wr338 : Wrote s338.mem.read s342.mem.read (target m a+72) 8 (u64At m (a.amount+0)) := ⟨data338.2,same338⟩
  have h342 : Ready e a s342 342 := h338.store pc338 l338 df338 r338 fr338 rfl
  have b342 := record b338 he (by decide) wr338
  exact ⟨_,
    h342,
    (p335.join p338),
    b342,
    (by rw [r338, r335 .r9 (by decide), gr9]),
    (by rw [r338, r335 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
