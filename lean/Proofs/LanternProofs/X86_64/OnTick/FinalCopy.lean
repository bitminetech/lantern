import LanternProofs.OnTickCalc
import LanternProofs.X86_64.OnTick.Basic

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.OnTick
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def finalcopyLog (e : Env) (_a : Args) := [entry e 206 i206, entry e 210 i210, entry e 217 i217, entry e 221 i221, entry e 228 i228, entry e 232 i232, entry e 239 i239, entry e 243 i243, entry e 250 i250]
def finalcopyData (_e : Env) (a : Args) : List DataAccess := [wr (loc a 8) 8, rd (loc a 19) 8, wr (loc a 9) 8, rd (loc a 20) 8, wr (loc a 10) 8, rd (loc a 21) 8, wr (loc a 11) 8, rd (loc a 22) 8, wr (loc a 12) 8]

theorem runFinalCopy (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a s 206) (bank : Bank m a s.mem.read (w))
    (grdi : s.regs.get .rdi = addr a.store)
    (grax : s.regs.get .rax = addr (w 18)) :
    ∃ t, Ready e a t 254 ∧
      Segment e s t (finalcopyLog e a) (finalcopyData e a) ∧
      Bank m a t.mem.read (copy w 8) ∧
      t.regs.get .rdi = addr a.store := by
  let s206 := s
  have h206 : Ready e a s206 206 := h
  have b206 : Bank m a s206.mem.read (w) := bank
  generalize st206 : step i206 s206 = s210
  obtain ⟨pc206,l206,df206,m206,r206⟩ := exec206 h206.live st206.symm
  have loc206 : s206.regs.get .rdi + 64 = addr (loc a 8) := by rw [grdi];exact (BitVec.ofNat_add _ 64).symm
  rw [loc206] at m206
  have p206 := single ha h206 i206 rfl (by decide) (by decide) st206.symm
    (xs:=[wr (loc a 8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i206,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc206)
  obtain ⟨fr206,data206,same206⟩ := publish (t:=s210) h206.frame (fit he (i:=8) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=w 18) (bound (i:=18) bank (by decide)) (by rw [m206,grax])
  have wr206 : Wrote s206.mem.read s210.mem.read (loc a 8) 8 (w 18) := ⟨data206.2,same206⟩
  have h210 : Ready e a s210 210 := h206.store pc206 l206 df206 r206 fr206 rfl
  have b210 := b206.put he (i:=8) (by decide) wr206
  generalize st210 : step i210 s210 = s217
  obtain ⟨pc210,l210,df210,m210,d210,r210⟩ := exec210 h210.live st210.symm
  have loc210 : s210.regs.get .rdi + 152 = addr (loc a 19) := by rw [r206,grdi];exact (BitVec.ofNat_add _ 152).symm
  rw [loc210] at d210
  have p210 := single ha h210 i210 rfl (by decide) (by decide) st210.symm
    (xs:=[rd (loc a 19) 8]) (by simp [accessOf,dataAccesses,operandAccess,i210,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc210)
  have h217 : Ready e a s217 217 := h210.move pc210 l210 df210 m210 .rax (by simp [sysvCalleeSaved])
    r210 (by rw [r210 _ (by decide)];exact h210.slot)
  have x210 : s217.regs.get .rax = addr (w 19) := by exact d210.trans (readWord (s:=s210) (fit he (i:=19) (by decide)) (show u64At s210.mem.read (loc a 19) = w 19 from b210.value _ (by decide)))
  have b217 : Bank m a s217.mem.read (set (w) 8 (w 18)) := by rw [m210]; exact b210
  generalize st217 : step i217 s217 = s221
  obtain ⟨pc217,l217,df217,m217,r217⟩ := exec217 h217.live st217.symm
  have loc217 : s217.regs.get .rdi + 72 = addr (loc a 9) := by rw [r210 .rdi (by decide),r206,grdi];exact (BitVec.ofNat_add _ 72).symm
  rw [loc217] at m217
  have p217 := single ha h217 i217 rfl (by decide) (by decide) st217.symm
    (xs:=[wr (loc a 9) 8]) (by simp [accessOf,dataAccesses,operandAccess,i217,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc217)
  obtain ⟨fr217,data217,same217⟩ := publish (t:=s221) h217.frame (fit he (i:=9) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=w 19) (bound (i:=19) bank (by decide)) (by rw [m217,x210])
  have wr217 : Wrote s217.mem.read s221.mem.read (loc a 9) 8 (w 19) := ⟨data217.2,same217⟩
  have h221 : Ready e a s221 221 := h217.store pc217 l217 df217 r217 fr217 rfl
  have b221 := b217.put he (i:=9) (by decide) wr217
  generalize st221 : step i221 s221 = s228
  obtain ⟨pc221,l221,df221,m221,d221,r221⟩ := exec221 h221.live st221.symm
  have loc221 : s221.regs.get .rdi + 160 = addr (loc a 20) := by rw [r217,r210 .rdi (by decide),r206,grdi];exact (BitVec.ofNat_add _ 160).symm
  rw [loc221] at d221
  have p221 := single ha h221 i221 rfl (by decide) (by decide) st221.symm
    (xs:=[rd (loc a 20) 8]) (by simp [accessOf,dataAccesses,operandAccess,i221,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc221)
  have h228 : Ready e a s228 228 := h221.move pc221 l221 df221 m221 .rax (by simp [sysvCalleeSaved])
    r221 (by rw [r221 _ (by decide)];exact h221.slot)
  have x221 : s228.regs.get .rax = addr (w 20) := by exact d221.trans (readWord (s:=s221) (fit he (i:=20) (by decide)) (show u64At s221.mem.read (loc a 20) = w 20 from b221.value _ (by decide)))
  have b228 : Bank m a s228.mem.read (set (set (w) 8 (w 18)) 9 (w 19)) := by rw [m221]; exact b221
  generalize st228 : step i228 s228 = s232
  obtain ⟨pc228,l228,df228,m228,r228⟩ := exec228 h228.live st228.symm
  have loc228 : s228.regs.get .rdi + 80 = addr (loc a 10) := by rw [r221 .rdi (by decide),r217,r210 .rdi (by decide),r206,grdi];exact (BitVec.ofNat_add _ 80).symm
  rw [loc228] at m228
  have p228 := single ha h228 i228 rfl (by decide) (by decide) st228.symm
    (xs:=[wr (loc a 10) 8]) (by simp [accessOf,dataAccesses,operandAccess,i228,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc228)
  obtain ⟨fr228,data228,same228⟩ := publish (t:=s232) h228.frame (fit he (i:=10) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=w 20) (bound (i:=20) bank (by decide)) (by rw [m228,x221])
  have wr228 : Wrote s228.mem.read s232.mem.read (loc a 10) 8 (w 20) := ⟨data228.2,same228⟩
  have h232 : Ready e a s232 232 := h228.store pc228 l228 df228 r228 fr228 rfl
  have b232 := b228.put he (i:=10) (by decide) wr228
  generalize st232 : step i232 s232 = s239
  obtain ⟨pc232,l232,df232,m232,d232,r232⟩ := exec232 h232.live st232.symm
  have loc232 : s232.regs.get .rdi + 168 = addr (loc a 21) := by rw [r228,r221 .rdi (by decide),r217,r210 .rdi (by decide),r206,grdi];exact (BitVec.ofNat_add _ 168).symm
  rw [loc232] at d232
  have p232 := single ha h232 i232 rfl (by decide) (by decide) st232.symm
    (xs:=[rd (loc a 21) 8]) (by simp [accessOf,dataAccesses,operandAccess,i232,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc232)
  have h239 : Ready e a s239 239 := h232.move pc232 l232 df232 m232 .rax (by simp [sysvCalleeSaved])
    r232 (by rw [r232 _ (by decide)];exact h232.slot)
  have x232 : s239.regs.get .rax = addr (w 21) := by exact d232.trans (readWord (s:=s232) (fit he (i:=21) (by decide)) (show u64At s232.mem.read (loc a 21) = w 21 from b232.value _ (by decide)))
  have b239 : Bank m a s239.mem.read (set (set (set (w) 8 (w 18)) 9 (w 19)) 10 (w 20)) := by rw [m232]; exact b232
  generalize st239 : step i239 s239 = s243
  obtain ⟨pc239,l239,df239,m239,r239⟩ := exec239 h239.live st239.symm
  have loc239 : s239.regs.get .rdi + 88 = addr (loc a 11) := by rw [r232 .rdi (by decide),r228,r221 .rdi (by decide),r217,r210 .rdi (by decide),r206,grdi];exact (BitVec.ofNat_add _ 88).symm
  rw [loc239] at m239
  have p239 := single ha h239 i239 rfl (by decide) (by decide) st239.symm
    (xs:=[wr (loc a 11) 8]) (by simp [accessOf,dataAccesses,operandAccess,i239,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc239)
  obtain ⟨fr239,data239,same239⟩ := publish (t:=s243) h239.frame (fit he (i:=11) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=w 21) (bound (i:=21) bank (by decide)) (by rw [m239,x232])
  have wr239 : Wrote s239.mem.read s243.mem.read (loc a 11) 8 (w 21) := ⟨data239.2,same239⟩
  have h243 : Ready e a s243 243 := h239.store pc239 l239 df239 r239 fr239 rfl
  have b243 := b239.put he (i:=11) (by decide) wr239
  generalize st243 : step i243 s243 = s250
  obtain ⟨pc243,l243,df243,m243,d243,r243⟩ := exec243 h243.live st243.symm
  have loc243 : s243.regs.get .rdi + 176 = addr (loc a 22) := by rw [r239,r232 .rdi (by decide),r228,r221 .rdi (by decide),r217,r210 .rdi (by decide),r206,grdi];exact (BitVec.ofNat_add _ 176).symm
  rw [loc243] at d243
  have p243 := single ha h243 i243 rfl (by decide) (by decide) st243.symm
    (xs:=[rd (loc a 22) 8]) (by simp [accessOf,dataAccesses,operandAccess,i243,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc243)
  have h250 : Ready e a s250 250 := h243.move pc243 l243 df243 m243 .rax (by simp [sysvCalleeSaved])
    r243 (by rw [r243 _ (by decide)];exact h243.slot)
  have x243 : s250.regs.get .rax = addr (w 22) := by exact d243.trans (readWord (s:=s243) (fit he (i:=22) (by decide)) (show u64At s243.mem.read (loc a 22) = w 22 from b243.value _ (by decide)))
  have b250 : Bank m a s250.mem.read (set (set (set (set (w) 8 (w 18)) 9 (w 19)) 10 (w 20)) 11 (w 21)) := by rw [m243]; exact b243
  generalize st250 : step i250 s250 = s254
  obtain ⟨pc250,l250,df250,m250,r250⟩ := exec250 h250.live st250.symm
  have loc250 : s250.regs.get .rdi + 96 = addr (loc a 12) := by rw [r243 .rdi (by decide),r239,r232 .rdi (by decide),r228,r221 .rdi (by decide),r217,r210 .rdi (by decide),r206,grdi];exact (BitVec.ofNat_add _ 96).symm
  rw [loc250] at m250
  have p250 := single ha h250 i250 rfl (by decide) (by decide) st250.symm
    (xs:=[wr (loc a 12) 8]) (by simp [accessOf,dataAccesses,operandAccess,i250,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc250)
  obtain ⟨fr250,data250,same250⟩ := publish (t:=s254) h250.frame (fit he (i:=12) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=w 22) (bound (i:=22) bank (by decide)) (by rw [m250,x243])
  have wr250 : Wrote s250.mem.read s254.mem.read (loc a 12) 8 (w 22) := ⟨data250.2,same250⟩
  have h254 : Ready e a s254 254 := h250.store pc250 l250 df250 r250 fr250 rfl
  have b254 := b250.put he (i:=12) (by decide) wr250
  exact ⟨_,
    h254,
    ((((((((p206.join p210).join p217).join p221).join p228).join p232).join p239).join p243).join p250),
    b254,
    (by rw [r250, r243 .rdi (by decide), r239, r232 .rdi (by decide), r228, r221 .rdi (by decide), r217, r210 .rdi (by decide), r206, grdi])⟩

end Lantern.Proofs.X86_64.OnTick
