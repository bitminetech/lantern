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
def log5 (e : Env) (_a : Args) := [
    entry e 172 i172,
    entry e 183 i183,
    entry e 194 i194,
    entry e 205 i205,
    entry e 212 i212,
    entry e 219 i219]
def data5 (_e : Env) (a : Args) : List DataAccess := [
    wr (a.bid+17*8) 8,
    wr (a.bid+18*8) 8,
    wr (a.bid+19*8) 8,
    rd (header a + 424) 8,
    wr (a.bid+20*8) 8,
    wr (a.bid+21*8) 8]

theorem run5 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 172) (bank : Copied m a 17 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.pre))
    (grdx : s.regs.get .rdx = addr (a.bid))
    (grsi : s.regs.get .rsi = addr (header a)) :
    ∃ t, Ready e a t 230 ∧
      Segment e s t (log5 e a) (data5 e a) ∧
      Copied m a 22 t.mem.read ∧
      t.regs.get .rdi = addr (a.pre) ∧
      t.regs.get .rdx = addr (a.bid) ∧
      t.regs.get .rsi = addr (header a) := by
  let s172 := s
  have h172 : Ready e a s172 172 := h
  have b172 : Copied m a 17 s172.mem.read := bank
  generalize st172 : step i172 s172 = s183
  obtain ⟨pc172,l172,df172,m172,r172⟩ := exec172 h172.live st172.symm
  have loc172 : s172.regs.get .rdx + 136 = addr (a.bid+17*8) := by rw [grdx];exact (BitVec.ofNat_add _ (136)).symm
  rw [loc172] at m172
  have p172 := single ha h172 i172 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st172.symm
    (xs:=[wr (a.bid+17*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i172,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc172)
  obtain ⟨fr172,data172,same172⟩ := publish (t:=s183) h172.frame (he.wordFits (d:=17*8) (by decide))
    (output (a:=a) (j:=17) (by decide)) (n:=0) (by decide) m172
  have wr172 : Wrote s172.mem.read s183.mem.read (a.bid+17*8) 8 (0) := ⟨data172.2,same172⟩
  have h183 : Ready e a s183 183 := h172.store pc172 l172 df172 r172 fr172 rfl
  have b183 := record b172 he (by decide) (by decide) wr172 (by rfl)
  generalize st183 : step i183 s183 = s194
  obtain ⟨pc183,l183,df183,m183,r183⟩ := exec183 h183.live st183.symm
  have loc183 : s183.regs.get .rdx + 144 = addr (a.bid+18*8) := by rw [r172,grdx];exact (BitVec.ofNat_add _ (144)).symm
  rw [loc183] at m183
  have p183 := single ha h183 i183 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st183.symm
    (xs:=[wr (a.bid+18*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i183,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc183)
  obtain ⟨fr183,data183,same183⟩ := publish (t:=s194) h183.frame (he.wordFits (d:=18*8) (by decide))
    (output (a:=a) (j:=18) (by decide)) (n:=0) (by decide) m183
  have wr183 : Wrote s183.mem.read s194.mem.read (a.bid+18*8) 8 (0) := ⟨data183.2,same183⟩
  have h194 : Ready e a s194 194 := h183.store pc183 l183 df183 r183 fr183 rfl
  have b194 := record b183 he (by decide) (by decide) wr183 (by rfl)
  generalize st194 : step i194 s194 = s205
  obtain ⟨pc194,l194,df194,m194,r194⟩ := exec194 h194.live st194.symm
  have loc194 : s194.regs.get .rdx + 152 = addr (a.bid+19*8) := by rw [r183,r172,grdx];exact (BitVec.ofNat_add _ (152)).symm
  rw [loc194] at m194
  have p194 := single ha h194 i194 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st194.symm
    (xs:=[wr (a.bid+19*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i194,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc194)
  obtain ⟨fr194,data194,same194⟩ := publish (t:=s205) h194.frame (he.wordFits (d:=19*8) (by decide))
    (output (a:=a) (j:=19) (by decide)) (n:=0) (by decide) m194
  have wr194 : Wrote s194.mem.read s205.mem.read (a.bid+19*8) 8 (0) := ⟨data194.2,same194⟩
  have h205 : Ready e a s205 205 := h194.store pc194 l194 df194 r194 fr194 rfl
  have b205 := record b194 he (by decide) (by decide) wr194 (by rfl)
  have span205 : Input a (header a + 424) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  generalize st205 : step i205 s205 = s212
  obtain ⟨pc205,l205,df205,m205,d205,r205⟩ := exec205 h205.live st205.symm
  have loc205 : s205.regs.get .rsi + 424 = addr (header a + 424) := by rw [r194,r183,r172,grsi];exact (BitVec.ofNat_add _ (424)).symm
  rw [loc205] at d205
  have p205 := single ha h205 i205 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st205.symm
    (xs:=[rd (header a + 424) 8]) (by simp [accessOf,dataAccesses,operandAccess,i205,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc205)
  have h212 : Ready e a s212 212 := h205.move pc205 l205 df205 m205 .rax (by simp [sysvCalleeSaved])
    r205 (by rw [r205 _ (by decide)];exact h205.slot)
  have x205 : s212.regs.get .rax = addr (u64At m (header a + 424)) := by exact d205.trans (readWord (s:=s205) (span205.fit he) (show u64At s205.mem.read (header a + 424) = u64At m (header a + 424) from (fromPre he span205 b205)))
  have b212 : Copied m a 20 s212.mem.read := by rw [m205]; exact b205
  generalize st212 : step i212 s212 = s219
  obtain ⟨pc212,l212,df212,m212,r212⟩ := exec212 h212.live st212.symm
  have loc212 : s212.regs.get .rdx + 160 = addr (a.bid+20*8) := by rw [r205 .rdx (by decide),r194,r183,r172,grdx];exact (BitVec.ofNat_add _ (160)).symm
  rw [loc212] at m212
  have p212 := single ha h212 i212 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st212.symm
    (xs:=[wr (a.bid+20*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i212,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc212)
  obtain ⟨fr212,data212,same212⟩ := publish (t:=s219) h212.frame (he.wordFits (d:=20*8) (by decide))
    (output (a:=a) (j:=20) (by decide)) (n:=u64At m (header a + 424)) (ComputeForkVersion.u64At_lt _ _) (by rw [m212,x205])
  have wr212 : Wrote s212.mem.read s219.mem.read (a.bid+20*8) 8 (u64At m (header a + 424)) := ⟨data212.2,same212⟩
  have h219 : Ready e a s219 219 := h212.store pc212 l212 df212 r212 fr212 rfl
  have b219 := record b212 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr212 (by rfl)
  generalize st219 : step i219 s219 = s230
  obtain ⟨pc219,l219,df219,m219,r219⟩ := exec219 h219.live st219.symm
  have loc219 : s219.regs.get .rdx + 168 = addr (a.bid+21*8) := by rw [r212,r205 .rdx (by decide),r194,r183,r172,grdx];exact (BitVec.ofNat_add _ (168)).symm
  rw [loc219] at m219
  have p219 := single ha h219 i219 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st219.symm
    (xs:=[wr (a.bid+21*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i219,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc219)
  obtain ⟨fr219,data219,same219⟩ := publish (t:=s230) h219.frame (he.wordFits (d:=21*8) (by decide))
    (output (a:=a) (j:=21) (by decide)) (n:=18446744073709551615) (by decide) m219
  have wr219 : Wrote s219.mem.read s230.mem.read (a.bid+21*8) 8 (18446744073709551615) := ⟨data219.2,same219⟩
  have h230 : Ready e a s230 230 := h219.store pc219 l219 df219 r219 fr219 rfl
  have b230 := record b219 he (by decide) (by decide) wr219 (by rfl)
  exact ⟨_,
    h230,
    (((((p172.join p183).join p194).join p205).join p212).join p219),
    b230,
    (by rw [r219, r212, r205 .rdi (by decide), r194, r183, r172, grdi]),
    (by rw [r219, r212, r205 .rdx (by decide), r194, r183, r172, grdx]),
    (by rw [r219, r212, r205 .rsi (by decide), r194, r183, r172, grsi])⟩

end Lantern.Proofs.X86_64.UpgradeBid
