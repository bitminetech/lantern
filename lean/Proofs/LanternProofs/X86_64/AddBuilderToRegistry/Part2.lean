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
def log2 (e : Env) (_a : Args) := [
    entry e 140 i140,
    entry e 144 i144,
    entry e 148 i148]
def data2 (_e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess := [
    rd (a.version+0) 1,
    wr (target m a+48) 8,
    wr (target m a+64) 8]

theorem run2 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 140) (bank : Bank m a 6 s.mem.read)
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 156 ∧
      Segment e s t (log2 e a) (data2 e m a) ∧
      Bank m a 8 t.mem.read ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (target m a) := by
  let s140 := s
  have h140 : Ready e a s140 140 := h
  have b140 : Bank m a 6 s140.mem.read := bank
  have fit140 : Fits (a.version+0) 1 := by
    have := he.versionFit
    unfold Fits at *
    omega
  have span140 (q : Reference.Address) (hq : Within (a.version+0) 1 q) : Input a q := by
    right; left; unfold Within at *;omega
  generalize st140 : step i140 s140 = s144
  obtain ⟨pc140,l140,df140,m140,d140,r140⟩ := exec140 h140.live st140.symm
  have loc140 : s140.regs.get .rdx = addr (a.version+0) := by rw [grdx];rfl
  rw [loc140] at d140
  have p140 := single ha h140 i140 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st140.symm
    (xs:=[rd (a.version+0) 1]) (by simp [accessOf,dataAccesses,operandAccess,i140,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc140)
  have h144 : Ready e a s144 144 := h140.move pc140 l140 df140 m140 .r10 (by simp [sysvCalleeSaved])
    r140 (by rw [r140 _ (by decide)];exact h140.slot)
  have x140 : s144.regs.get .r10 = addr (u8At m (a.version+0)) := by exact d140.trans ((byte64 _ _).trans (congrArg addr (b140.input he fit140 span140)))
  have b144 : Bank m a 6 s144.mem.read := by rw [m140]; exact b140
  generalize st144 : step i144 s144 = s148
  obtain ⟨pc144,l144,df144,m144,r144⟩ := exec144 h144.live st144.symm
  have loc144 : s144.regs.get .rax + 48 = addr (target m a+48) := by rw [r140 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 48).symm
  rw [loc144] at m144
  have p144 := single ha h144 i144 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st144.symm
    (xs:=[wr (target m a+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i144,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc144)
  obtain ⟨fr144,data144,same144⟩ := publish (t:=s148) h144.frame (fit he b144.ready (off:=48) (n:=8) (by decide))
    (output he b144.ready (by decide)) (n:=u8At m (a.version+0)) (Nat.lt_trans (byteBound _ _) (by decide)) (by rw [m144,x140])
  have wr144 : Wrote s144.mem.read s148.mem.read (target m a+48) 8 (u8At m (a.version+0)) := ⟨data144.2,same144⟩
  have h148 : Ready e a s148 148 := h144.store pc144 l144 df144 r144 fr144 rfl
  have b148 := record b144 he (by decide) wr144
  generalize st148 : step i148 s148 = s156
  obtain ⟨pc148,l148,df148,m148,r148⟩ := exec148 h148.live st148.symm
  have loc148 : s148.regs.get .rax + 64 = addr (target m a+64) := by rw [r144,r140 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 64).symm
  rw [loc148] at m148
  have p148 := single ha h148 i148 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st148.symm
    (xs:=[wr (target m a+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i148,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc148)
  obtain ⟨fr148,data148,same148⟩ := publish (t:=s156) h148.frame (fit he b148.ready (off:=64) (n:=8) (by decide))
    (output he b148.ready (by decide)) (n:=0) (by decide) m148
  have wr148 : Wrote s148.mem.read s156.mem.read (target m a+64) 8 (0) := ⟨data148.2,same148⟩
  have h156 : Ready e a s156 156 := h148.store pc148 l148 df148 r148 fr148 rfl
  have b156 := record b148 he (by decide) wr148
  exact ⟨_,
    h156,
    ((p140.join p144).join p148),
    b156,
    (by rw [r148, r144, r140 .rcx (by decide), grcx]),
    (by rw [r148, r144, r140 .r8 (by decide), gr8]),
    (by rw [r148, r144, r140 .r9 (by decide), gr9]),
    (by rw [r148, r144, r140 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
