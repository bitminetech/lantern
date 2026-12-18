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
def log4 (e : Env) (_a : Args) := [
    entry e 125 i125,
    entry e 132 i132,
    entry e 136 i136,
    entry e 143 i143,
    entry e 147 i147,
    entry e 154 i154,
    entry e 158 i158,
    entry e 165 i165]
def data4 (_e : Env) (a : Args) : List DataAccess := [
    rd (header a + 380) 8,
    wr (a.bid+13*8) 8,
    rd (header a + 388) 8,
    wr (a.bid+14*8) 8,
    rd (header a + 396) 8,
    wr (a.bid+15*8) 8,
    rd (header a + 404) 8,
    wr (a.bid+16*8) 8]

theorem run4 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 125) (bank : Copied m a 13 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.pre))
    (grdx : s.regs.get .rdx = addr (a.bid))
    (grsi : s.regs.get .rsi = addr (header a)) :
    ∃ t, Ready e a t 172 ∧
      Segment e s t (log4 e a) (data4 e a) ∧
      Copied m a 17 t.mem.read ∧
      t.regs.get .rdi = addr (a.pre) ∧
      t.regs.get .rdx = addr (a.bid) ∧
      t.regs.get .rsi = addr (header a) := by
  let s125 := s
  have h125 : Ready e a s125 125 := h
  have b125 : Copied m a 13 s125.mem.read := bank
  have span125 : Input a (header a + 380) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st125 : step i125 s125 = s132
  obtain ⟨pc125,l125,df125,m125,d125,r125⟩ := exec125 h125.live st125.symm
  have loc125 : s125.regs.get .rsi + 380 = addr (header a + 380) := by rw [grsi];exact (BitVec.ofNat_add _ (380)).symm
  rw [loc125] at d125
  have p125 := single ha h125 i125 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st125.symm
    (xs:=[rd (header a + 380) 8]) (by simp [accessOf,dataAccesses,operandAccess,i125,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc125)
  have h132 : Ready e a s132 132 := h125.move pc125 l125 df125 m125 .rax (by simp [sysvCalleeSaved])
    r125 (by rw [r125 _ (by decide)];exact h125.slot)
  have x125 : s132.regs.get .rax = addr (u64At m (header a + 380)) := by exact d125.trans (readWord (s:=s125) (span125.fit he) (show u64At s125.mem.read (header a + 380) = u64At m (header a + 380) from (fromPre he span125 b125)))
  have b132 : Copied m a 13 s132.mem.read := by rw [m125]; exact b125
  generalize st132 : step i132 s132 = s136
  obtain ⟨pc132,l132,df132,m132,r132⟩ := exec132 h132.live st132.symm
  have loc132 : s132.regs.get .rdx + 104 = addr (a.bid+13*8) := by rw [r125 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (104)).symm
  rw [loc132] at m132
  have p132 := single ha h132 i132 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st132.symm
    (xs:=[wr (a.bid+13*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i132,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc132)
  obtain ⟨fr132,data132,same132⟩ := publish (t:=s136) h132.frame (he.wordFits (d:=13*8) (by decide))
    (output (a:=a) (j:=13) (by decide)) (n:=u64At m (header a + 380)) (ComputeForkVersion.u64At_lt _ _) (by rw [m132,x125])
  have wr132 : Wrote s132.mem.read s136.mem.read (a.bid+13*8) 8 (u64At m (header a + 380)) := ⟨data132.2,same132⟩
  have h136 : Ready e a s136 136 := h132.store pc132 l132 df132 r132 fr132 rfl
  have b136 := record b132 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr132 (by rfl)
  have span136 : Input a (header a + 388) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st136 : step i136 s136 = s143
  obtain ⟨pc136,l136,df136,m136,d136,r136⟩ := exec136 h136.live st136.symm
  have loc136 : s136.regs.get .rsi + 388 = addr (header a + 388) := by rw [r132,r125 .rsi (by decide),grsi];exact (BitVec.ofNat_add _ (388)).symm
  rw [loc136] at d136
  have p136 := single ha h136 i136 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st136.symm
    (xs:=[rd (header a + 388) 8]) (by simp [accessOf,dataAccesses,operandAccess,i136,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc136)
  have h143 : Ready e a s143 143 := h136.move pc136 l136 df136 m136 .rax (by simp [sysvCalleeSaved])
    r136 (by rw [r136 _ (by decide)];exact h136.slot)
  have x136 : s143.regs.get .rax = addr (u64At m (header a + 388)) := by exact d136.trans (readWord (s:=s136) (span136.fit he) (show u64At s136.mem.read (header a + 388) = u64At m (header a + 388) from (fromPre he span136 b136)))
  have b143 : Copied m a 14 s143.mem.read := by rw [m136]; exact b136
  generalize st143 : step i143 s143 = s147
  obtain ⟨pc143,l143,df143,m143,r143⟩ := exec143 h143.live st143.symm
  have loc143 : s143.regs.get .rdx + 112 = addr (a.bid+14*8) := by rw [r136 .rdx (by decide),r132,r125 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (112)).symm
  rw [loc143] at m143
  have p143 := single ha h143 i143 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st143.symm
    (xs:=[wr (a.bid+14*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i143,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc143)
  obtain ⟨fr143,data143,same143⟩ := publish (t:=s147) h143.frame (he.wordFits (d:=14*8) (by decide))
    (output (a:=a) (j:=14) (by decide)) (n:=u64At m (header a + 388)) (ComputeForkVersion.u64At_lt _ _) (by rw [m143,x136])
  have wr143 : Wrote s143.mem.read s147.mem.read (a.bid+14*8) 8 (u64At m (header a + 388)) := ⟨data143.2,same143⟩
  have h147 : Ready e a s147 147 := h143.store pc143 l143 df143 r143 fr143 rfl
  have b147 := record b143 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr143 (by rfl)
  have span147 : Input a (header a + 396) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st147 : step i147 s147 = s154
  obtain ⟨pc147,l147,df147,m147,d147,r147⟩ := exec147 h147.live st147.symm
  have loc147 : s147.regs.get .rsi + 396 = addr (header a + 396) := by rw [r143,r136 .rsi (by decide),r132,r125 .rsi (by decide),grsi];exact (BitVec.ofNat_add _ (396)).symm
  rw [loc147] at d147
  have p147 := single ha h147 i147 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st147.symm
    (xs:=[rd (header a + 396) 8]) (by simp [accessOf,dataAccesses,operandAccess,i147,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc147)
  have h154 : Ready e a s154 154 := h147.move pc147 l147 df147 m147 .rax (by simp [sysvCalleeSaved])
    r147 (by rw [r147 _ (by decide)];exact h147.slot)
  have x147 : s154.regs.get .rax = addr (u64At m (header a + 396)) := by exact d147.trans (readWord (s:=s147) (span147.fit he) (show u64At s147.mem.read (header a + 396) = u64At m (header a + 396) from (fromPre he span147 b147)))
  have b154 : Copied m a 15 s154.mem.read := by rw [m147]; exact b147
  generalize st154 : step i154 s154 = s158
  obtain ⟨pc154,l154,df154,m154,r154⟩ := exec154 h154.live st154.symm
  have loc154 : s154.regs.get .rdx + 120 = addr (a.bid+15*8) := by rw [r147 .rdx (by decide),r143,r136 .rdx (by decide),r132,r125 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (120)).symm
  rw [loc154] at m154
  have p154 := single ha h154 i154 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st154.symm
    (xs:=[wr (a.bid+15*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i154,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc154)
  obtain ⟨fr154,data154,same154⟩ := publish (t:=s158) h154.frame (he.wordFits (d:=15*8) (by decide))
    (output (a:=a) (j:=15) (by decide)) (n:=u64At m (header a + 396)) (ComputeForkVersion.u64At_lt _ _) (by rw [m154,x147])
  have wr154 : Wrote s154.mem.read s158.mem.read (a.bid+15*8) 8 (u64At m (header a + 396)) := ⟨data154.2,same154⟩
  have h158 : Ready e a s158 158 := h154.store pc154 l154 df154 r154 fr154 rfl
  have b158 := record b154 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr154 (by rfl)
  have span158 : Input a (header a + 404) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st158 : step i158 s158 = s165
  obtain ⟨pc158,l158,df158,m158,d158,r158⟩ := exec158 h158.live st158.symm
  have loc158 : s158.regs.get .rsi + 404 = addr (header a + 404) := by rw [r154,r147 .rsi (by decide),r143,r136 .rsi (by decide),r132,r125 .rsi (by decide),grsi];exact (BitVec.ofNat_add _ (404)).symm
  rw [loc158] at d158
  have p158 := single ha h158 i158 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st158.symm
    (xs:=[rd (header a + 404) 8]) (by simp [accessOf,dataAccesses,operandAccess,i158,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc158)
  have h165 : Ready e a s165 165 := h158.move pc158 l158 df158 m158 .rax (by simp [sysvCalleeSaved])
    r158 (by rw [r158 _ (by decide)];exact h158.slot)
  have x158 : s165.regs.get .rax = addr (u64At m (header a + 404)) := by exact d158.trans (readWord (s:=s158) (span158.fit he) (show u64At s158.mem.read (header a + 404) = u64At m (header a + 404) from (fromPre he span158 b158)))
  have b165 : Copied m a 16 s165.mem.read := by rw [m158]; exact b158
  generalize st165 : step i165 s165 = s172
  obtain ⟨pc165,l165,df165,m165,r165⟩ := exec165 h165.live st165.symm
  have loc165 : s165.regs.get .rdx + 128 = addr (a.bid+16*8) := by rw [r158 .rdx (by decide),r154,r147 .rdx (by decide),r143,r136 .rdx (by decide),r132,r125 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (128)).symm
  rw [loc165] at m165
  have p165 := single ha h165 i165 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st165.symm
    (xs:=[wr (a.bid+16*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i165,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc165)
  obtain ⟨fr165,data165,same165⟩ := publish (t:=s172) h165.frame (he.wordFits (d:=16*8) (by decide))
    (output (a:=a) (j:=16) (by decide)) (n:=u64At m (header a + 404)) (ComputeForkVersion.u64At_lt _ _) (by rw [m165,x158])
  have wr165 : Wrote s165.mem.read s172.mem.read (a.bid+16*8) 8 (u64At m (header a + 404)) := ⟨data165.2,same165⟩
  have h172 : Ready e a s172 172 := h165.store pc165 l165 df165 r165 fr165 rfl
  have b172 := record b165 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr165 (by rfl)
  exact ⟨_,
    h172,
    (((((((p125.join p132).join p136).join p143).join p147).join p154).join p158).join p165),
    b172,
    (by rw [r165, r158 .rdi (by decide), r154, r147 .rdi (by decide), r143, r136 .rdi (by decide), r132, r125 .rdi (by decide), grdi]),
    (by rw [r165, r158 .rdx (by decide), r154, r147 .rdx (by decide), r143, r136 .rdx (by decide), r132, r125 .rdx (by decide), grdx]),
    (by rw [r165, r158 .rsi (by decide), r154, r147 .rsi (by decide), r143, r136 .rsi (by decide), r132, r125 .rsi (by decide), grsi])⟩

end Lantern.Proofs.X86_64.UpgradeBid
