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

def bytesLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 133 i133,
    entry e 136 i136,
    entry e 140 i140,
    entry e 144 i144,
    entry e 148 i148,
    entry e 152 i152,
    entry e 156 i156,
    entry e 160 i160]

def bytesData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+0) 8,
    wr (dest a idx+56) 8,
    rd (source a idx+8) 8,
    wr (dest a idx+64) 8,
    rd (source a idx+16) 4,
    wr (dest a idx+72) 8,
    rd (source a idx+24) 8,
    wr (dest a idx+80) 8]


theorem runBytes (ha : admitted e m a) (he : Entry m a)
    (hi : idx < count a)
    (h : Ready e a s 133) (orig : Bank m a (5 + idx*6+2) s.mem.read)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (a.first + idx))
    (grdx : s.regs.get .rdx = addr (n))
    (grcx : s.regs.get .rcx = addr (dest a idx))
    (gr9 : s.regs.get .r9 = addr (2^40)) :
    ∃ t, Ready e a t 164 ∧
      Segment e s t (bytesLog e a idx) (bytesData e a idx) ∧
      Bank m a (5 + idx*6+6) t.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (a.first + idx) ∧
      t.regs.get .rdx = addr (n) ∧
      t.regs.get .rcx = addr (dest a idx) ∧
      t.regs.get .r9 = addr (2^40) := by
  let s133 := s
  have h133 : Ready e a s133 133 := h
  have b133 : Bank m a (5 + idx*6+2) s133.mem.read := orig
  generalize st133 : step i133 s133 = s136
  obtain ⟨pc133,l133,df133,m133,d133,r133⟩ := exec133 h133.live st133.symm
  have loc133 : s133.regs.get .rdi = addr (source a idx+0) := by rw [grdi];rfl
  rw [loc133] at d133
  have p133 := single ha h133 i133 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st133.symm
    (xs:=[rd (source a idx+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i133,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc133)
  have h136 : Ready e a s136 136 := h133.move pc133 l133 df133 m133 .r8 (by simp [sysvCalleeSaved])
    r133 (by rw [r133 _ (by decide)];exact h133.slot)
  have x133 : s136.regs.get .r8 = addr (u64At m (source a idx+0)) := by exact d133.trans (readWord (s:=s133) (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide)).fit (show u64At s133.mem.read (source a idx+0) = u64At m (source a idx+0) from b133.read he (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide))))
  have b136 : Bank m a (5 + idx*6+2) s136.mem.read := by rw [m133];exact b133
  generalize st136 : step i136 s136 = s140
  obtain ⟨pc136,l136,df136,m136,r136⟩ := exec136 h136.live st136.symm
  have loc136 : s136.regs.get .rcx + 56 = addr (dest a idx+56) := by rw [r133 .rcx (by decide),grcx];exact (BitVec.ofNat_add (dest a idx) 56).symm
  rw [loc136] at m136
  have p136 := single ha h136 i136 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st136.symm
    (xs:=[wr (dest a idx+56) 8]) (by simp [accessOf,dataAccesses,operandAccess,i136,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc136)
  obtain ⟨fr136,data136,same136⟩ := publish (t:=s140) h136.frame (destSpan he hi (off:=56) (by decide) (by decide)).fit
    (destSpan he hi (off:=56) (by decide) (by decide)).wr (n:=u64At m (source a idx+0)) (valueLt b136.ok hi m 2) (by rw [m136,x133])
  have wr136 : Wrote s136.mem.read s140.mem.read (dest a idx+56) 8 (u64At m (source a idx+0)) := ⟨data136.2,same136⟩
  have h140 : Ready e a s140 140 := h136.store pc136 l136 df136 r136 fr136 rfl
  have b140 := Bank.item (j:=2) b136 he hi (by decide) wr136
  generalize st140 : step i140 s140 = s144
  obtain ⟨pc140,l140,df140,m140,d140,r140⟩ := exec140 h140.live st140.symm
  have loc140 : s140.regs.get .rdi + 8 = addr (source a idx+8) := by rw [r136,r133 .rdi (by decide),grdi];exact (BitVec.ofNat_add (source a idx) 8).symm
  rw [loc140] at d140
  have p140 := single ha h140 i140 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st140.symm
    (xs:=[rd (source a idx+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i140,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc140)
  have h144 : Ready e a s144 144 := h140.move pc140 l140 df140 m140 .r8 (by simp [sysvCalleeSaved])
    r140 (by rw [r140 _ (by decide)];exact h140.slot)
  have x140 : s144.regs.get .r8 = addr (u64At m (source a idx+8)) := by exact d140.trans (readWord (s:=s140) (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide)).fit (show u64At s140.mem.read (source a idx+8) = u64At m (source a idx+8) from b140.read he (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide))))
  have b144 : Bank m a (5 + idx*6+3) s144.mem.read := by rw [m140];exact b140
  generalize st144 : step i144 s144 = s148
  obtain ⟨pc144,l144,df144,m144,r144⟩ := exec144 h144.live st144.symm
  have loc144 : s144.regs.get .rcx + 64 = addr (dest a idx+64) := by rw [r140 .rcx (by decide),r136,r133 .rcx (by decide),grcx];exact (BitVec.ofNat_add (dest a idx) 64).symm
  rw [loc144] at m144
  have p144 := single ha h144 i144 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st144.symm
    (xs:=[wr (dest a idx+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i144,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc144)
  obtain ⟨fr144,data144,same144⟩ := publish (t:=s148) h144.frame (destSpan he hi (off:=64) (by decide) (by decide)).fit
    (destSpan he hi (off:=64) (by decide) (by decide)).wr (n:=u64At m (source a idx+8)) (valueLt b144.ok hi m 3) (by rw [m144,x140])
  have wr144 : Wrote s144.mem.read s148.mem.read (dest a idx+64) 8 (u64At m (source a idx+8)) := ⟨data144.2,same144⟩
  have h148 : Ready e a s148 148 := h144.store pc144 l144 df144 r144 fr144 rfl
  have b148 := Bank.item (j:=3) b144 he hi (by decide) wr144
  generalize st148 : step i148 s148 = s152
  obtain ⟨pc148,l148,df148,m148,d148,r148⟩ := exec148 h148.live st148.symm
  have loc148 : s148.regs.get .rdi + 16 = addr (source a idx+16) := by rw [r144,r140 .rdi (by decide),r136,r133 .rdi (by decide),grdi];exact (BitVec.ofNat_add (source a idx) 16).symm
  rw [loc148] at d148
  have p148 := single ha h148 i148 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st148.symm
    (xs:=[rd (source a idx+16) 4]) (by simp [accessOf,dataAccesses,operandAccess,i148,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc148)
  have h152 : Ready e a s152 152 := h148.move pc148 l148 df148 m148 .r8 (by simp [sysvCalleeSaved])
    r148 (by rw [r148 _ (by decide)];exact h148.slot)
  have x148 : s152.regs.get .r8 = addr (u32At m (source a idx+16)) := by exact d148.trans (readPart (s:=s148) (itemSpan he hi (n:=4) (off:=16) (by decide) (by decide)).fit (show readLE s148.mem.read (source a idx+16) 4 = u32At m (source a idx+16) from b148.read he (itemSpan he hi (n:=4) (off:=16) (by decide) (by decide))))
  have b152 : Bank m a (5 + idx*6+4) s152.mem.read := by rw [m148];exact b148
  generalize st152 : step i152 s152 = s156
  obtain ⟨pc152,l152,df152,m152,r152⟩ := exec152 h152.live st152.symm
  have loc152 : s152.regs.get .rcx + 72 = addr (dest a idx+72) := by rw [r148 .rcx (by decide),r144,r140 .rcx (by decide),r136,r133 .rcx (by decide),grcx];exact (BitVec.ofNat_add (dest a idx) 72).symm
  rw [loc152] at m152
  have p152 := single ha h152 i152 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st152.symm
    (xs:=[wr (dest a idx+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i152,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc152)
  obtain ⟨fr152,data152,same152⟩ := publish (t:=s156) h152.frame (destSpan he hi (off:=72) (by decide) (by decide)).fit
    (destSpan he hi (off:=72) (by decide) (by decide)).wr (n:=u32At m (source a idx+16)) (valueLt b152.ok hi m 4) (by rw [m152,x148])
  have wr152 : Wrote s152.mem.read s156.mem.read (dest a idx+72) 8 (u32At m (source a idx+16)) := ⟨data152.2,same152⟩
  have h156 : Ready e a s156 156 := h152.store pc152 l152 df152 r152 fr152 rfl
  have b156 := Bank.item (j:=4) b152 he hi (by decide) wr152
  generalize st156 : step i156 s156 = s160
  obtain ⟨pc156,l156,df156,m156,d156,r156⟩ := exec156 h156.live st156.symm
  have loc156 : s156.regs.get .rdi + 24 = addr (source a idx+24) := by rw [r152,r148 .rdi (by decide),r144,r140 .rdi (by decide),r136,r133 .rdi (by decide),grdi];exact (BitVec.ofNat_add (source a idx) 24).symm
  rw [loc156] at d156
  have p156 := single ha h156 i156 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st156.symm
    (xs:=[rd (source a idx+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i156,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc156)
  have h160 : Ready e a s160 160 := h156.move pc156 l156 df156 m156 .r8 (by simp [sysvCalleeSaved])
    r156 (by rw [r156 _ (by decide)];exact h156.slot)
  have x156 : s160.regs.get .r8 = addr (u64At m (source a idx+24)) := by exact d156.trans (readWord (s:=s156) (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide)).fit (show u64At s156.mem.read (source a idx+24) = u64At m (source a idx+24) from b156.read he (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide))))
  have b160 : Bank m a (5 + idx*6+5) s160.mem.read := by rw [m156];exact b156
  generalize st160 : step i160 s160 = s164
  obtain ⟨pc160,l160,df160,m160,r160⟩ := exec160 h160.live st160.symm
  have loc160 : s160.regs.get .rcx + 80 = addr (dest a idx+80) := by rw [r156 .rcx (by decide),r152,r148 .rcx (by decide),r144,r140 .rcx (by decide),r136,r133 .rcx (by decide),grcx];exact (BitVec.ofNat_add (dest a idx) 80).symm
  rw [loc160] at m160
  have p160 := single ha h160 i160 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st160.symm
    (xs:=[wr (dest a idx+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i160,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc160)
  obtain ⟨fr160,data160,same160⟩ := publish (t:=s164) h160.frame (destSpan he hi (off:=80) (by decide) (by decide)).fit
    (destSpan he hi (off:=80) (by decide) (by decide)).wr (n:=u64At m (source a idx+24)) (valueLt b160.ok hi m 5) (by rw [m160,x156])
  have wr160 : Wrote s160.mem.read s164.mem.read (dest a idx+80) 8 (u64At m (source a idx+24)) := ⟨data160.2,same160⟩
  have h164 : Ready e a s164 164 := h160.store pc160 l160 df160 r160 fr160 rfl
  have b164 := Bank.item (j:=5) b160 he hi (by decide) wr160
  exact ⟨_,
    h164,
    (((((((p133.join p136).join p140).join p144).join p148).join p152).join p156).join p160),
    b164,
    (by rw [r160, r156 .rdi (by decide), r152, r148 .rdi (by decide), r144, r140 .rdi (by decide), r136, r133 .rdi (by decide), grdi]),
    (by rw [r160, r156 .rsi (by decide), r152, r148 .rsi (by decide), r144, r140 .rsi (by decide), r136, r133 .rsi (by decide), grsi]),
    (by rw [r160, r156 .rdx (by decide), r152, r148 .rdx (by decide), r144, r140 .rdx (by decide), r136, r133 .rdx (by decide), grdx]),
    (by rw [r160, r156 .rcx (by decide), r152, r148 .rcx (by decide), r144, r140 .rcx (by decide), r136, r133 .rcx (by decide), grcx]),
    (by rw [r160, r156 .r9 (by decide), r152, r148 .r9 (by decide), r144, r140 .r9 (by decide), r136, r133 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals
