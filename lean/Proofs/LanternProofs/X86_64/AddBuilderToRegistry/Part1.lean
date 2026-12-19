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
def log1 (e : Env) (_a : Args) := [
    entry e 116 i116,
    entry e 120 i120,
    entry e 124 i124,
    entry e 128 i128,
    entry e 132 i132,
    entry e 136 i136]
def data1 (_e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess := [
    rd (a.key+24) 8,
    wr (target m a+24) 8,
    rd (a.key+32) 8,
    wr (target m a+32) 8,
    rd (a.key+40) 8,
    wr (target m a+40) 8]

theorem run1 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 116) (bank : Bank m a 3 s.mem.read)
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 140 ∧
      Segment e s t (log1 e a) (data1 e m a) ∧
      Bank m a 6 t.mem.read ∧
      t.regs.get .rdx = addr (a.version) ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (target m a) := by
  let s116 := s
  have h116 : Ready e a s116 116 := h
  have b116 : Bank m a 3 s116.mem.read := bank
  have fit116 : Fits (a.key+24) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span116 (q : Reference.Address) (hq : Within (a.key+24) 8 q) : Input a q := by
    left; unfold Within at *;omega
  generalize st116 : step i116 s116 = s120
  obtain ⟨pc116,l116,df116,m116,d116,r116⟩ := exec116 h116.live st116.symm
  have loc116 : s116.regs.get .rsi + 24 = addr (a.key+24) := by rw [grsi];exact (BitVec.ofNat_add (a.key) 24).symm
  rw [loc116] at d116
  have p116 := single ha h116 i116 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st116.symm
    (xs:=[rd (a.key+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i116,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc116)
  have h120 : Ready e a s120 120 := h116.move pc116 l116 df116 m116 .r10 (by simp [sysvCalleeSaved])
    r116 (by rw [r116 _ (by decide)];exact h116.slot)
  have x116 : s120.regs.get .r10 = addr (u64At m (a.key+24)) := by exact d116.trans (readWord (s:=s116) fit116 (show u64At s116.mem.read (a.key+24) = u64At m (a.key+24) from (b116.input he fit116 span116)))
  have b120 : Bank m a 3 s120.mem.read := by rw [m116]; exact b116
  generalize st120 : step i120 s120 = s124
  obtain ⟨pc120,l120,df120,m120,r120⟩ := exec120 h120.live st120.symm
  have loc120 : s120.regs.get .rax + 24 = addr (target m a+24) := by rw [r116 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 24).symm
  rw [loc120] at m120
  have p120 := single ha h120 i120 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st120.symm
    (xs:=[wr (target m a+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i120,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc120)
  obtain ⟨fr120,data120,same120⟩ := publish (t:=s124) h120.frame (fit he b120.ready (off:=24) (n:=8) (by decide))
    (output he b120.ready (by decide)) (n:=u64At m (a.key+24)) (ComputeForkVersion.u64At_lt _ _) (by rw [m120,x116])
  have wr120 : Wrote s120.mem.read s124.mem.read (target m a+24) 8 (u64At m (a.key+24)) := ⟨data120.2,same120⟩
  have h124 : Ready e a s124 124 := h120.store pc120 l120 df120 r120 fr120 rfl
  have b124 := record b120 he (by decide) wr120
  have fit124 : Fits (a.key+32) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span124 (q : Reference.Address) (hq : Within (a.key+32) 8 q) : Input a q := by
    left; unfold Within at *;omega
  generalize st124 : step i124 s124 = s128
  obtain ⟨pc124,l124,df124,m124,d124,r124⟩ := exec124 h124.live st124.symm
  have loc124 : s124.regs.get .rsi + 32 = addr (a.key+32) := by rw [r120,r116 .rsi (by decide),grsi];exact (BitVec.ofNat_add (a.key) 32).symm
  rw [loc124] at d124
  have p124 := single ha h124 i124 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st124.symm
    (xs:=[rd (a.key+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i124,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc124)
  have h128 : Ready e a s128 128 := h124.move pc124 l124 df124 m124 .r10 (by simp [sysvCalleeSaved])
    r124 (by rw [r124 _ (by decide)];exact h124.slot)
  have x124 : s128.regs.get .r10 = addr (u64At m (a.key+32)) := by exact d124.trans (readWord (s:=s124) fit124 (show u64At s124.mem.read (a.key+32) = u64At m (a.key+32) from (b124.input he fit124 span124)))
  have b128 : Bank m a 4 s128.mem.read := by rw [m124]; exact b124
  generalize st128 : step i128 s128 = s132
  obtain ⟨pc128,l128,df128,m128,r128⟩ := exec128 h128.live st128.symm
  have loc128 : s128.regs.get .rax + 32 = addr (target m a+32) := by rw [r124 .rax (by decide),r120,r116 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 32).symm
  rw [loc128] at m128
  have p128 := single ha h128 i128 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st128.symm
    (xs:=[wr (target m a+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i128,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc128)
  obtain ⟨fr128,data128,same128⟩ := publish (t:=s132) h128.frame (fit he b128.ready (off:=32) (n:=8) (by decide))
    (output he b128.ready (by decide)) (n:=u64At m (a.key+32)) (ComputeForkVersion.u64At_lt _ _) (by rw [m128,x124])
  have wr128 : Wrote s128.mem.read s132.mem.read (target m a+32) 8 (u64At m (a.key+32)) := ⟨data128.2,same128⟩
  have h132 : Ready e a s132 132 := h128.store pc128 l128 df128 r128 fr128 rfl
  have b132 := record b128 he (by decide) wr128
  have fit132 : Fits (a.key+40) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span132 (q : Reference.Address) (hq : Within (a.key+40) 8 q) : Input a q := by
    left; unfold Within at *;omega
  generalize st132 : step i132 s132 = s136
  obtain ⟨pc132,l132,df132,m132,d132,r132⟩ := exec132 h132.live st132.symm
  have loc132 : s132.regs.get .rsi + 40 = addr (a.key+40) := by rw [r128,r124 .rsi (by decide),r120,r116 .rsi (by decide),grsi];exact (BitVec.ofNat_add (a.key) 40).symm
  rw [loc132] at d132
  have p132 := single ha h132 i132 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st132.symm
    (xs:=[rd (a.key+40) 8]) (by simp [accessOf,dataAccesses,operandAccess,i132,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc132)
  have h136 : Ready e a s136 136 := h132.move pc132 l132 df132 m132 .r10 (by simp [sysvCalleeSaved])
    r132 (by rw [r132 _ (by decide)];exact h132.slot)
  have x132 : s136.regs.get .r10 = addr (u64At m (a.key+40)) := by exact d132.trans (readWord (s:=s132) fit132 (show u64At s132.mem.read (a.key+40) = u64At m (a.key+40) from (b132.input he fit132 span132)))
  have b136 : Bank m a 5 s136.mem.read := by rw [m132]; exact b132
  generalize st136 : step i136 s136 = s140
  obtain ⟨pc136,l136,df136,m136,r136⟩ := exec136 h136.live st136.symm
  have loc136 : s136.regs.get .rax + 40 = addr (target m a+40) := by rw [r132 .rax (by decide),r128,r124 .rax (by decide),r120,r116 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 40).symm
  rw [loc136] at m136
  have p136 := single ha h136 i136 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st136.symm
    (xs:=[wr (target m a+40) 8]) (by simp [accessOf,dataAccesses,operandAccess,i136,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc136)
  obtain ⟨fr136,data136,same136⟩ := publish (t:=s140) h136.frame (fit he b136.ready (off:=40) (n:=8) (by decide))
    (output he b136.ready (by decide)) (n:=u64At m (a.key+40)) (ComputeForkVersion.u64At_lt _ _) (by rw [m136,x132])
  have wr136 : Wrote s136.mem.read s140.mem.read (target m a+40) 8 (u64At m (a.key+40)) := ⟨data136.2,same136⟩
  have h140 : Ready e a s140 140 := h136.store pc136 l136 df136 r136 fr136 rfl
  have b140 := record b136 he (by decide) wr136
  exact ⟨_,
    h140,
    (((((p116.join p120).join p124).join p128).join p132).join p136),
    b140,
    (by rw [r136, r132 .rdx (by decide), r128, r124 .rdx (by decide), r120, r116 .rdx (by decide), grdx]),
    (by rw [r136, r132 .rcx (by decide), r128, r124 .rcx (by decide), r120, r116 .rcx (by decide), grcx]),
    (by rw [r136, r132 .r8 (by decide), r128, r124 .r8 (by decide), r120, r116 .r8 (by decide), gr8]),
    (by rw [r136, r132 .r9 (by decide), r128, r124 .r9 (by decide), r120, r116 .r9 (by decide), gr9]),
    (by rw [r136, r132 .rax (by decide), r128, r124 .rax (by decide), r120, r116 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
