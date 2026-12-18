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
def justcopyLog (e : Env) (_a : Args) := [entry e 148 i148, entry e 152 i152, entry e 156 i156, entry e 160 i160, entry e 164 i164, entry e 168 i168, entry e 175 i175, entry e 179 i179, entry e 186 i186]
def justcopyData (_e : Env) (a : Args) : List DataAccess := [wr (loc a 3) 8, rd (loc a 14) 8, wr (loc a 4) 8, rd (loc a 15) 8, wr (loc a 5) 8, rd (loc a 16) 8, wr (loc a 6) 8, rd (loc a 17) 8, wr (loc a 7) 8]

theorem runJustCopy (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a s 148) (bank : Bank m a s.mem.read (w))
    (grdi : s.regs.get .rdi = addr a.store)
    (grax : s.regs.get .rax = addr (w 13)) :
    ∃ t, Ready e a t 190 ∧
      Segment e s t (justcopyLog e a) (justcopyData e a) ∧
      Bank m a t.mem.read (copy w 3) ∧
      t.regs.get .rdi = addr a.store := by
  let s148 := s
  have h148 : Ready e a s148 148 := h
  have b148 : Bank m a s148.mem.read (w) := bank
  generalize st148 : step i148 s148 = s152
  obtain ⟨pc148,l148,df148,m148,r148⟩ := exec148 h148.live st148.symm
  have loc148 : s148.regs.get .rdi + 24 = addr (loc a 3) := by rw [grdi];exact (BitVec.ofNat_add _ 24).symm
  rw [loc148] at m148
  have p148 := single ha h148 i148 rfl (by decide) (by decide) st148.symm
    (xs:=[wr (loc a 3) 8]) (by simp [accessOf,dataAccesses,operandAccess,i148,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc148)
  obtain ⟨fr148,data148,same148⟩ := publish (t:=s152) h148.frame (fit he (i:=3) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=w 13) (bound (i:=13) bank (by decide)) (by rw [m148,grax])
  have wr148 : Wrote s148.mem.read s152.mem.read (loc a 3) 8 (w 13) := ⟨data148.2,same148⟩
  have h152 : Ready e a s152 152 := h148.store pc148 l148 df148 r148 fr148 rfl
  have b152 := b148.put he (i:=3) (by decide) wr148
  generalize st152 : step i152 s152 = s156
  obtain ⟨pc152,l152,df152,m152,d152,r152⟩ := exec152 h152.live st152.symm
  have loc152 : s152.regs.get .rdi + 112 = addr (loc a 14) := by rw [r148,grdi];exact (BitVec.ofNat_add _ 112).symm
  rw [loc152] at d152
  have p152 := single ha h152 i152 rfl (by decide) (by decide) st152.symm
    (xs:=[rd (loc a 14) 8]) (by simp [accessOf,dataAccesses,operandAccess,i152,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc152)
  have h156 : Ready e a s156 156 := h152.move pc152 l152 df152 m152 .rax (by simp [sysvCalleeSaved])
    r152 (by rw [r152 _ (by decide)];exact h152.slot)
  have x152 : s156.regs.get .rax = addr (w 14) := by exact d152.trans (readWord (s:=s152) (fit he (i:=14) (by decide)) (show u64At s152.mem.read (loc a 14) = w 14 from b152.value _ (by decide)))
  have b156 : Bank m a s156.mem.read (set (w) 3 (w 13)) := by rw [m152]; exact b152
  generalize st156 : step i156 s156 = s160
  obtain ⟨pc156,l156,df156,m156,r156⟩ := exec156 h156.live st156.symm
  have loc156 : s156.regs.get .rdi + 32 = addr (loc a 4) := by rw [r152 .rdi (by decide),r148,grdi];exact (BitVec.ofNat_add _ 32).symm
  rw [loc156] at m156
  have p156 := single ha h156 i156 rfl (by decide) (by decide) st156.symm
    (xs:=[wr (loc a 4) 8]) (by simp [accessOf,dataAccesses,operandAccess,i156,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc156)
  obtain ⟨fr156,data156,same156⟩ := publish (t:=s160) h156.frame (fit he (i:=4) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=w 14) (bound (i:=14) bank (by decide)) (by rw [m156,x152])
  have wr156 : Wrote s156.mem.read s160.mem.read (loc a 4) 8 (w 14) := ⟨data156.2,same156⟩
  have h160 : Ready e a s160 160 := h156.store pc156 l156 df156 r156 fr156 rfl
  have b160 := b156.put he (i:=4) (by decide) wr156
  generalize st160 : step i160 s160 = s164
  obtain ⟨pc160,l160,df160,m160,d160,r160⟩ := exec160 h160.live st160.symm
  have loc160 : s160.regs.get .rdi + 120 = addr (loc a 15) := by rw [r156,r152 .rdi (by decide),r148,grdi];exact (BitVec.ofNat_add _ 120).symm
  rw [loc160] at d160
  have p160 := single ha h160 i160 rfl (by decide) (by decide) st160.symm
    (xs:=[rd (loc a 15) 8]) (by simp [accessOf,dataAccesses,operandAccess,i160,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc160)
  have h164 : Ready e a s164 164 := h160.move pc160 l160 df160 m160 .rax (by simp [sysvCalleeSaved])
    r160 (by rw [r160 _ (by decide)];exact h160.slot)
  have x160 : s164.regs.get .rax = addr (w 15) := by exact d160.trans (readWord (s:=s160) (fit he (i:=15) (by decide)) (show u64At s160.mem.read (loc a 15) = w 15 from b160.value _ (by decide)))
  have b164 : Bank m a s164.mem.read (set (set (w) 3 (w 13)) 4 (w 14)) := by rw [m160]; exact b160
  generalize st164 : step i164 s164 = s168
  obtain ⟨pc164,l164,df164,m164,r164⟩ := exec164 h164.live st164.symm
  have loc164 : s164.regs.get .rdi + 40 = addr (loc a 5) := by rw [r160 .rdi (by decide),r156,r152 .rdi (by decide),r148,grdi];exact (BitVec.ofNat_add _ 40).symm
  rw [loc164] at m164
  have p164 := single ha h164 i164 rfl (by decide) (by decide) st164.symm
    (xs:=[wr (loc a 5) 8]) (by simp [accessOf,dataAccesses,operandAccess,i164,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc164)
  obtain ⟨fr164,data164,same164⟩ := publish (t:=s168) h164.frame (fit he (i:=5) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=w 15) (bound (i:=15) bank (by decide)) (by rw [m164,x160])
  have wr164 : Wrote s164.mem.read s168.mem.read (loc a 5) 8 (w 15) := ⟨data164.2,same164⟩
  have h168 : Ready e a s168 168 := h164.store pc164 l164 df164 r164 fr164 rfl
  have b168 := b164.put he (i:=5) (by decide) wr164
  generalize st168 : step i168 s168 = s175
  obtain ⟨pc168,l168,df168,m168,d168,r168⟩ := exec168 h168.live st168.symm
  have loc168 : s168.regs.get .rdi + 128 = addr (loc a 16) := by rw [r164,r160 .rdi (by decide),r156,r152 .rdi (by decide),r148,grdi];exact (BitVec.ofNat_add _ 128).symm
  rw [loc168] at d168
  have p168 := single ha h168 i168 rfl (by decide) (by decide) st168.symm
    (xs:=[rd (loc a 16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i168,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc168)
  have h175 : Ready e a s175 175 := h168.move pc168 l168 df168 m168 .rax (by simp [sysvCalleeSaved])
    r168 (by rw [r168 _ (by decide)];exact h168.slot)
  have x168 : s175.regs.get .rax = addr (w 16) := by exact d168.trans (readWord (s:=s168) (fit he (i:=16) (by decide)) (show u64At s168.mem.read (loc a 16) = w 16 from b168.value _ (by decide)))
  have b175 : Bank m a s175.mem.read (set (set (set (w) 3 (w 13)) 4 (w 14)) 5 (w 15)) := by rw [m168]; exact b168
  generalize st175 : step i175 s175 = s179
  obtain ⟨pc175,l175,df175,m175,r175⟩ := exec175 h175.live st175.symm
  have loc175 : s175.regs.get .rdi + 48 = addr (loc a 6) := by rw [r168 .rdi (by decide),r164,r160 .rdi (by decide),r156,r152 .rdi (by decide),r148,grdi];exact (BitVec.ofNat_add _ 48).symm
  rw [loc175] at m175
  have p175 := single ha h175 i175 rfl (by decide) (by decide) st175.symm
    (xs:=[wr (loc a 6) 8]) (by simp [accessOf,dataAccesses,operandAccess,i175,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc175)
  obtain ⟨fr175,data175,same175⟩ := publish (t:=s179) h175.frame (fit he (i:=6) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=w 16) (bound (i:=16) bank (by decide)) (by rw [m175,x168])
  have wr175 : Wrote s175.mem.read s179.mem.read (loc a 6) 8 (w 16) := ⟨data175.2,same175⟩
  have h179 : Ready e a s179 179 := h175.store pc175 l175 df175 r175 fr175 rfl
  have b179 := b175.put he (i:=6) (by decide) wr175
  generalize st179 : step i179 s179 = s186
  obtain ⟨pc179,l179,df179,m179,d179,r179⟩ := exec179 h179.live st179.symm
  have loc179 : s179.regs.get .rdi + 136 = addr (loc a 17) := by rw [r175,r168 .rdi (by decide),r164,r160 .rdi (by decide),r156,r152 .rdi (by decide),r148,grdi];exact (BitVec.ofNat_add _ 136).symm
  rw [loc179] at d179
  have p179 := single ha h179 i179 rfl (by decide) (by decide) st179.symm
    (xs:=[rd (loc a 17) 8]) (by simp [accessOf,dataAccesses,operandAccess,i179,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc179)
  have h186 : Ready e a s186 186 := h179.move pc179 l179 df179 m179 .rax (by simp [sysvCalleeSaved])
    r179 (by rw [r179 _ (by decide)];exact h179.slot)
  have x179 : s186.regs.get .rax = addr (w 17) := by exact d179.trans (readWord (s:=s179) (fit he (i:=17) (by decide)) (show u64At s179.mem.read (loc a 17) = w 17 from b179.value _ (by decide)))
  have b186 : Bank m a s186.mem.read (set (set (set (set (w) 3 (w 13)) 4 (w 14)) 5 (w 15)) 6 (w 16)) := by rw [m179]; exact b179
  generalize st186 : step i186 s186 = s190
  obtain ⟨pc186,l186,df186,m186,r186⟩ := exec186 h186.live st186.symm
  have loc186 : s186.regs.get .rdi + 56 = addr (loc a 7) := by rw [r179 .rdi (by decide),r175,r168 .rdi (by decide),r164,r160 .rdi (by decide),r156,r152 .rdi (by decide),r148,grdi];exact (BitVec.ofNat_add _ 56).symm
  rw [loc186] at m186
  have p186 := single ha h186 i186 rfl (by decide) (by decide) st186.symm
    (xs:=[wr (loc a 7) 8]) (by simp [accessOf,dataAccesses,operandAccess,i186,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc186)
  obtain ⟨fr186,data186,same186⟩ := publish (t:=s190) h186.frame (fit he (i:=7) (by decide))
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (n:=w 17) (bound (i:=17) bank (by decide)) (by rw [m186,x179])
  have wr186 : Wrote s186.mem.read s190.mem.read (loc a 7) 8 (w 17) := ⟨data186.2,same186⟩
  have h190 : Ready e a s190 190 := h186.store pc186 l186 df186 r186 fr186 rfl
  have b190 := b186.put he (i:=7) (by decide) wr186
  exact ⟨_,
    h190,
    ((((((((p148.join p152).join p156).join p160).join p164).join p168).join p175).join p179).join p186),
    b190,
    (by rw [r186, r179 .rdi (by decide), r175, r168 .rdi (by decide), r164, r160 .rdi (by decide), r156, r152 .rdi (by decide), r148, grdi])⟩

end Lantern.Proofs.X86_64.OnTick
