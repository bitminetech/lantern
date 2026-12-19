import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Branches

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

variable {idx : Nat}

def roomLog (e : Env) (a : Args) : Log := [
    entry e 53 (i53 a.preset),
    entry e 60 i60,
    entry e 63 i63,
    entry e 66 i66,
    entry e 70 i70]

def roomData (_e : Env) (a : Args) : List DataAccess := [
    rd (stop a) 8]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 53) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (pos a a.count)) :
    ∃ t, Ready e a t (if gap a < 96 then 364 else 76) ∧
      Segment e s t (roomLog e a) (roomData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.version) ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (pos a a.count) := by
  let s53 := s
  have h53 : Ready e a s53 53 := h
  have b53 : s53.mem.read = m := orig
  generalize st53 : step (i53 a.preset) s53 = s60
  obtain ⟨pc53,l53,df53,m53,d53,r53⟩ := exec53 a.preset h53.live st53.symm
  have loc53 : s53.regs.get .rdi + addr (lastField a.preset) = addr (stop a) := by rw [grdi];exact (BitVec.ofNat_add _ _).symm
  rw [loc53] at d53
  have p53 := single ha h53 (i53 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st53.symm
    (xs:=[rd (stop a) 8]) (by generalize a.preset = pr at loc53 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i53,Ea.addr,Ea.offset,rd,wr,Size.bytes,lastField,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc53 ⊢ <;> exact loc53)
  have h60 : Ready e a s60 60 := h53.move pc53 l53 df53 m53 .r11 (by simp [sysvCalleeSaved])
    r53 (by rw [r53 _ (by decide)];exact h53.slot)
  have x53 : s60.regs.get .r11 = addr (a.endOffset) := by exact d53.trans (readWord (s:=s53) (endSpan he).fit (show u64At s53.mem.read (stop a) = a.endOffset from by rw [b53];exact he.stop))
  have b60 : s60.mem.read = m := by rw [m53];exact b53
  generalize st60 : step i60 s60 = s63
  obtain ⟨pc60,l60,df60,m60,d60,r60⟩ := exec60 h60.live st60.symm
  have p60 := single ha h60 i60 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st60.symm (xs:=[]) rfl
  have h63 : Ready e a s63 63 := h60.move pc60 l60 df60 m60 .r11 (by simp [sysvCalleeSaved])
    r60 (by rw [r60 _ (by decide)];exact h60.slot)
  have x60 : s63.regs.get .r11 = addr (a.state+a.endOffset) := by rw [d60,x53,r53 .rdi (by decide),grdi,BitVec.add_comm];exact (BitVec.ofNat_add a.state (a.endOffset)).symm
  have b63 : s63.mem.read = m := by rw [m60];exact b60
  generalize st63 : step i63 s63 = s66
  obtain ⟨pc63,l63,df63,m63,d63,r63⟩ := exec63 h63.live st63.symm
  have p63 := single ha h63 i63 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st63.symm (xs:=[]) rfl
  have h66 : Ready e a s66 66 := h63.move pc63 l63 df63 m63 .r11 (by simp [sysvCalleeSaved])
    r63 (by rw [r63 _ (by decide)];exact h63.slot)
  have x63 : s66.regs.get .r11 = addr (gap a) := by rw [d63,x60,r60 .rax (by decide),r53 .rax (by decide),grax,gapSub he]
  have b66 : s66.mem.read = m := by rw [m63];exact b63
  generalize st66 : step i66 s66 = s70
  obtain ⟨pc66,l66,df66,m66,zf66,r66⟩ := exec66 h66.live st66.symm
  have p66 := single ha h66 i66 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st66.symm (xs:=[]) rfl
  have h70 : Ready e a s70 70 := h66.store pc66 l66 df66 r66 (by unfold Frame;rw [m66];exact h66.frame) rfl
  have b70 : s70.mem.read = m := by rw [m66];exact b66
  obtain ⟨s76,h76,p70,m70,r70⟩ := branch70 ha h70 (gap a < 96) (by
      simp only [Cc.eval,zf66,x63,addrVal (gapLt he),decide_eq_true_eq])
  have b76 : s76.mem.read = m := by rw [m70];exact b70
  exact ⟨_,
    h76,
    ((((p53.join p60).join p63).join p66).join p70),
    b76,
    (by rw [r70, r66, r63 .rdi (by decide), r60 .rdi (by decide), r53 .rdi (by decide), grdi]),
    (by rw [r70, r66, r63 .rsi (by decide), r60 .rsi (by decide), r53 .rsi (by decide), grsi]),
    (by rw [r70, r66, r63 .rdx (by decide), r60 .rdx (by decide), r53 .rdx (by decide), grdx]),
    (by rw [r70, r66, r63 .rcx (by decide), r60 .rcx (by decide), r53 .rcx (by decide), grcx]),
    (by rw [r70, r66, r63 .r8 (by decide), r60 .r8 (by decide), r53 .r8 (by decide), gr8]),
    (by rw [r70, r66, r63 .r9 (by decide), r60 .r9 (by decide), r53 .r9 (by decide), gr9]),
    (by rw [r70, r66, r63 .rax (by decide), r60 .rax (by decide), r53 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
