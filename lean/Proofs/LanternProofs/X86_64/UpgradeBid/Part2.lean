import LanternProofs.UpgradeBid
import LanternProofs.X86_64.UpgradeBid.Basic

namespace Lantern.Proofs.X86_64.UpgradeBid

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.UpgradeBid
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.UpgradeBid
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
def log2 (e : Env) (_a : Args) := [
    entry e 49 i49,
    entry e 53 i53,
    entry e 57 i57,
    entry e 61 i61,
    entry e 65 i65,
    entry e 69 i69,
    entry e 73 i73,
    entry e 77 i77]
def data2 (_e : Env) (a : Args) : List DataAccess := [
    rd (a.pre + 88) 8,
    wr (a.bid+5*8) 8,
    rd (a.pre + 96) 8,
    wr (a.bid+6*8) 8,
    rd (a.pre + 104) 8,
    wr (a.bid+7*8) 8,
    rd (a.pre + 112) 8,
    wr (a.bid+8*8) 8]

theorem run2 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 49) (bank : Copied m a 5 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.pre))
    (grdx : s.regs.get .rdx = addr (a.bid))
    (grsi : s.regs.get .rsi = addr (header a)) :
    ∃ t, Ready e a t 81 ∧
      Segment e s t (log2 e a) (data2 e a) ∧
      Copied m a 9 t.mem.read ∧
      t.regs.get .rdi = addr (a.pre) ∧
      t.regs.get .rdx = addr (a.bid) ∧
      t.regs.get .rsi = addr (header a) := by
  let s49 := s
  have h49 : Ready e a s49 49 := h
  have b49 : Copied m a 5 s49.mem.read := bank
  have span49 : Input a (a.pre + 88) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  generalize st49 : step i49 s49 = s53
  obtain ⟨pc49,l49,df49,m49,d49,r49⟩ := exec49 h49.live st49.symm
  have loc49 : s49.regs.get .rdi + 88 = addr (a.pre + 88) := by rw [grdi];exact (BitVec.ofNat_add _ (88)).symm
  rw [loc49] at d49
  have p49 := single ha h49 i49 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st49.symm
    (xs:=[rd (a.pre + 88) 8]) (by simp [accessOf,dataAccesses,operandAccess,i49,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc49)
  have h53 : Ready e a s53 53 := h49.move pc49 l49 df49 m49 .rax (by simp [sysvCalleeSaved])
    r49 (by rw [r49 _ (by decide)];exact h49.slot)
  have x49 : s53.regs.get .rax = addr (u64At m (a.pre + 88)) := by exact d49.trans (readWord (s:=s49) (span49.fit he) (show u64At s49.mem.read (a.pre + 88) = u64At m (a.pre + 88) from (fromPre he span49 b49)))
  have b53 : Copied m a 5 s53.mem.read := by rw [m49]; exact b49
  generalize st53 : step i53 s53 = s57
  obtain ⟨pc53,l53,df53,m53,r53⟩ := exec53 h53.live st53.symm
  have loc53 : s53.regs.get .rdx + 40 = addr (a.bid+5*8) := by rw [r49 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (40)).symm
  rw [loc53] at m53
  have p53 := single ha h53 i53 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st53.symm
    (xs:=[wr (a.bid+5*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i53,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc53)
  obtain ⟨fr53,data53,same53⟩ := publish (t:=s57) h53.frame (he.wordFits (d:=5*8) (by decide))
    (output (a:=a) (j:=5) (by decide)) (n:=u64At m (a.pre + 88)) (ComputeForkVersion.u64At_lt _ _) (by rw [m53,x49])
  have wr53 : Wrote s53.mem.read s57.mem.read (a.bid+5*8) 8 (u64At m (a.pre + 88)) := ⟨data53.2,same53⟩
  have h57 : Ready e a s57 57 := h53.store pc53 l53 df53 r53 fr53 rfl
  have b57 := record b53 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr53 (by rfl)
  have span57 : Input a (a.pre + 96) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  generalize st57 : step i57 s57 = s61
  obtain ⟨pc57,l57,df57,m57,d57,r57⟩ := exec57 h57.live st57.symm
  have loc57 : s57.regs.get .rdi + 96 = addr (a.pre + 96) := by rw [r53,r49 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ (96)).symm
  rw [loc57] at d57
  have p57 := single ha h57 i57 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st57.symm
    (xs:=[rd (a.pre + 96) 8]) (by simp [accessOf,dataAccesses,operandAccess,i57,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc57)
  have h61 : Ready e a s61 61 := h57.move pc57 l57 df57 m57 .rax (by simp [sysvCalleeSaved])
    r57 (by rw [r57 _ (by decide)];exact h57.slot)
  have x57 : s61.regs.get .rax = addr (u64At m (a.pre + 96)) := by exact d57.trans (readWord (s:=s57) (span57.fit he) (show u64At s57.mem.read (a.pre + 96) = u64At m (a.pre + 96) from (fromPre he span57 b57)))
  have b61 : Copied m a 6 s61.mem.read := by rw [m57]; exact b57
  generalize st61 : step i61 s61 = s65
  obtain ⟨pc61,l61,df61,m61,r61⟩ := exec61 h61.live st61.symm
  have loc61 : s61.regs.get .rdx + 48 = addr (a.bid+6*8) := by rw [r57 .rdx (by decide),r53,r49 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (48)).symm
  rw [loc61] at m61
  have p61 := single ha h61 i61 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st61.symm
    (xs:=[wr (a.bid+6*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i61,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc61)
  obtain ⟨fr61,data61,same61⟩ := publish (t:=s65) h61.frame (he.wordFits (d:=6*8) (by decide))
    (output (a:=a) (j:=6) (by decide)) (n:=u64At m (a.pre + 96)) (ComputeForkVersion.u64At_lt _ _) (by rw [m61,x57])
  have wr61 : Wrote s61.mem.read s65.mem.read (a.bid+6*8) 8 (u64At m (a.pre + 96)) := ⟨data61.2,same61⟩
  have h65 : Ready e a s65 65 := h61.store pc61 l61 df61 r61 fr61 rfl
  have b65 := record b61 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr61 (by rfl)
  have span65 : Input a (a.pre + 104) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  generalize st65 : step i65 s65 = s69
  obtain ⟨pc65,l65,df65,m65,d65,r65⟩ := exec65 h65.live st65.symm
  have loc65 : s65.regs.get .rdi + 104 = addr (a.pre + 104) := by rw [r61,r57 .rdi (by decide),r53,r49 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ (104)).symm
  rw [loc65] at d65
  have p65 := single ha h65 i65 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st65.symm
    (xs:=[rd (a.pre + 104) 8]) (by simp [accessOf,dataAccesses,operandAccess,i65,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc65)
  have h69 : Ready e a s69 69 := h65.move pc65 l65 df65 m65 .rax (by simp [sysvCalleeSaved])
    r65 (by rw [r65 _ (by decide)];exact h65.slot)
  have x65 : s69.regs.get .rax = addr (u64At m (a.pre + 104)) := by exact d65.trans (readWord (s:=s65) (span65.fit he) (show u64At s65.mem.read (a.pre + 104) = u64At m (a.pre + 104) from (fromPre he span65 b65)))
  have b69 : Copied m a 7 s69.mem.read := by rw [m65]; exact b65
  generalize st69 : step i69 s69 = s73
  obtain ⟨pc69,l69,df69,m69,r69⟩ := exec69 h69.live st69.symm
  have loc69 : s69.regs.get .rdx + 56 = addr (a.bid+7*8) := by rw [r65 .rdx (by decide),r61,r57 .rdx (by decide),r53,r49 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (56)).symm
  rw [loc69] at m69
  have p69 := single ha h69 i69 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st69.symm
    (xs:=[wr (a.bid+7*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i69,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc69)
  obtain ⟨fr69,data69,same69⟩ := publish (t:=s73) h69.frame (he.wordFits (d:=7*8) (by decide))
    (output (a:=a) (j:=7) (by decide)) (n:=u64At m (a.pre + 104)) (ComputeForkVersion.u64At_lt _ _) (by rw [m69,x65])
  have wr69 : Wrote s69.mem.read s73.mem.read (a.bid+7*8) 8 (u64At m (a.pre + 104)) := ⟨data69.2,same69⟩
  have h73 : Ready e a s73 73 := h69.store pc69 l69 df69 r69 fr69 rfl
  have b73 := record b69 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr69 (by rfl)
  have span73 : Input a (a.pre + 112) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  generalize st73 : step i73 s73 = s77
  obtain ⟨pc73,l73,df73,m73,d73,r73⟩ := exec73 h73.live st73.symm
  have loc73 : s73.regs.get .rdi + 112 = addr (a.pre + 112) := by rw [r69,r65 .rdi (by decide),r61,r57 .rdi (by decide),r53,r49 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ (112)).symm
  rw [loc73] at d73
  have p73 := single ha h73 i73 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st73.symm
    (xs:=[rd (a.pre + 112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc73)
  have h77 : Ready e a s77 77 := h73.move pc73 l73 df73 m73 .rax (by simp [sysvCalleeSaved])
    r73 (by rw [r73 _ (by decide)];exact h73.slot)
  have x73 : s77.regs.get .rax = addr (u64At m (a.pre + 112)) := by exact d73.trans (readWord (s:=s73) (span73.fit he) (show u64At s73.mem.read (a.pre + 112) = u64At m (a.pre + 112) from (fromPre he span73 b73)))
  have b77 : Copied m a 8 s77.mem.read := by rw [m73]; exact b73
  generalize st77 : step i77 s77 = s81
  obtain ⟨pc77,l77,df77,m77,r77⟩ := exec77 h77.live st77.symm
  have loc77 : s77.regs.get .rdx + 64 = addr (a.bid+8*8) := by rw [r73 .rdx (by decide),r69,r65 .rdx (by decide),r61,r57 .rdx (by decide),r53,r49 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (64)).symm
  rw [loc77] at m77
  have p77 := single ha h77 i77 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st77.symm
    (xs:=[wr (a.bid+8*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i77,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc77)
  obtain ⟨fr77,data77,same77⟩ := publish (t:=s81) h77.frame (he.wordFits (d:=8*8) (by decide))
    (output (a:=a) (j:=8) (by decide)) (n:=u64At m (a.pre + 112)) (ComputeForkVersion.u64At_lt _ _) (by rw [m77,x73])
  have wr77 : Wrote s77.mem.read s81.mem.read (a.bid+8*8) 8 (u64At m (a.pre + 112)) := ⟨data77.2,same77⟩
  have h81 : Ready e a s81 81 := h77.store pc77 l77 df77 r77 fr77 rfl
  have b81 := record b77 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr77 (by rfl)
  exact ⟨_,
    h81,
    (((((((p49.join p53).join p57).join p61).join p65).join p69).join p73).join p77),
    b81,
    (by rw [r77, r73 .rdi (by decide), r69, r65 .rdi (by decide), r61, r57 .rdi (by decide), r53, r49 .rdi (by decide), grdi]),
    (by rw [r77, r73 .rdx (by decide), r69, r65 .rdx (by decide), r61, r57 .rdx (by decide), r53, r49 .rdx (by decide), grdx]),
    (by rw [r77, r73 .rsi (by decide), r69, r65 .rsi (by decide), r61, r57 .rsi (by decide), r53, r49 .rsi (by decide), grsi])⟩

end Lantern.Proofs.X86_64.UpgradeBid
