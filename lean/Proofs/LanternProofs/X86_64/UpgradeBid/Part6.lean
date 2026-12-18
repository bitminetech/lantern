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
def log6 (e : Env) (_a : Args) := [
    entry e 230 i230,
    entry e 234 i234,
    entry e 241 i241,
    entry e 252 i252,
    entry e 263 i263,
    entry e 274 i274]
def data6 (_e : Env) (a : Args) : List DataAccess := [
    rd (a.pre + 72) 8,
    wr (a.bid+22*8) 8,
    wr (a.bid+23*8) 8,
    wr (a.bid+24*8) 8,
    wr (a.bid+25*8) 8,
    wr (a.bid+26*8) 8]

theorem run6 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 230) (bank : Copied m a 22 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.pre))
    (grdx : s.regs.get .rdx = addr (a.bid))
    (grsi : s.regs.get .rsi = addr (header a)) :
    ∃ t, Ready e a t 285 ∧
      Segment e s t (log6 e a) (data6 e a) ∧
      Copied m a 27 t.mem.read ∧
      t.regs.get .rdi = addr (a.pre) ∧
      t.regs.get .rdx = addr (a.bid) ∧
      t.regs.get .rsi = addr (header a) := by
  let s230 := s
  have h230 : Ready e a s230 230 := h
  have b230 : Copied m a 22 s230.mem.read := bank
  have span230 : Input a (a.pre + 72) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  generalize st230 : step i230 s230 = s234
  obtain ⟨pc230,l230,df230,m230,d230,r230⟩ := exec230 h230.live st230.symm
  have loc230 : s230.regs.get .rdi + 72 = addr (a.pre + 72) := by rw [grdi];exact (BitVec.ofNat_add _ (72)).symm
  rw [loc230] at d230
  have p230 := single ha h230 i230 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st230.symm
    (xs:=[rd (a.pre + 72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i230,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc230)
  have h234 : Ready e a s234 234 := h230.move pc230 l230 df230 m230 .rax (by simp [sysvCalleeSaved])
    r230 (by rw [r230 _ (by decide)];exact h230.slot)
  have x230 : s234.regs.get .rax = addr (u64At m (a.pre + 72)) := by exact d230.trans (readWord (s:=s230) (span230.fit he) (show u64At s230.mem.read (a.pre + 72) = u64At m (a.pre + 72) from (fromPre he span230 b230)))
  have b234 : Copied m a 22 s234.mem.read := by rw [m230]; exact b230
  generalize st234 : step i234 s234 = s241
  obtain ⟨pc234,l234,df234,m234,r234⟩ := exec234 h234.live st234.symm
  have loc234 : s234.regs.get .rdx + 176 = addr (a.bid+22*8) := by rw [r230 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (176)).symm
  rw [loc234] at m234
  have p234 := single ha h234 i234 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st234.symm
    (xs:=[wr (a.bid+22*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i234,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc234)
  obtain ⟨fr234,data234,same234⟩ := publish (t:=s241) h234.frame (he.wordFits (d:=22*8) (by decide))
    (output (a:=a) (j:=22) (by decide)) (n:=u64At m (a.pre + 72)) (ComputeForkVersion.u64At_lt _ _) (by rw [m234,x230])
  have wr234 : Wrote s234.mem.read s241.mem.read (a.bid+22*8) 8 (u64At m (a.pre + 72)) := ⟨data234.2,same234⟩
  have h241 : Ready e a s241 241 := h234.store pc234 l234 df234 r234 fr234 rfl
  have b241 := record b234 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr234 (by rfl)
  generalize st241 : step i241 s241 = s252
  obtain ⟨pc241,l241,df241,m241,r241⟩ := exec241 h241.live st241.symm
  have loc241 : s241.regs.get .rdx + 184 = addr (a.bid+23*8) := by rw [r234,r230 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (184)).symm
  rw [loc241] at m241
  have p241 := single ha h241 i241 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st241.symm
    (xs:=[wr (a.bid+23*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i241,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc241)
  obtain ⟨fr241,data241,same241⟩ := publish (t:=s252) h241.frame (he.wordFits (d:=23*8) (by decide))
    (output (a:=a) (j:=23) (by decide)) (n:=0) (by decide) m241
  have wr241 : Wrote s241.mem.read s252.mem.read (a.bid+23*8) 8 (0) := ⟨data241.2,same241⟩
  have h252 : Ready e a s252 252 := h241.store pc241 l241 df241 r241 fr241 rfl
  have b252 := record b241 he (by decide) (by decide) wr241 (by rfl)
  generalize st252 : step i252 s252 = s263
  obtain ⟨pc252,l252,df252,m252,r252⟩ := exec252 h252.live st252.symm
  have loc252 : s252.regs.get .rdx + 192 = addr (a.bid+24*8) := by rw [r241,r234,r230 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (192)).symm
  rw [loc252] at m252
  have p252 := single ha h252 i252 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st252.symm
    (xs:=[wr (a.bid+24*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i252,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc252)
  obtain ⟨fr252,data252,same252⟩ := publish (t:=s263) h252.frame (he.wordFits (d:=24*8) (by decide))
    (output (a:=a) (j:=24) (by decide)) (n:=0) (by decide) m252
  have wr252 : Wrote s252.mem.read s263.mem.read (a.bid+24*8) 8 (0) := ⟨data252.2,same252⟩
  have h263 : Ready e a s263 263 := h252.store pc252 l252 df252 r252 fr252 rfl
  have b263 := record b252 he (by decide) (by decide) wr252 (by rfl)
  generalize st263 : step i263 s263 = s274
  obtain ⟨pc263,l263,df263,m263,r263⟩ := exec263 h263.live st263.symm
  have loc263 : s263.regs.get .rdx + 200 = addr (a.bid+25*8) := by rw [r252,r241,r234,r230 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (200)).symm
  rw [loc263] at m263
  have p263 := single ha h263 i263 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st263.symm
    (xs:=[wr (a.bid+25*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i263,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc263)
  obtain ⟨fr263,data263,same263⟩ := publish (t:=s274) h263.frame (he.wordFits (d:=25*8) (by decide))
    (output (a:=a) (j:=25) (by decide)) (n:=248) (by decide) m263
  have wr263 : Wrote s263.mem.read s274.mem.read (a.bid+25*8) 8 (248) := ⟨data263.2,same263⟩
  have h274 : Ready e a s274 274 := h263.store pc263 l263 df263 r263 fr263 rfl
  have b274 := record b263 he (by decide) (by decide) wr263 (by rfl)
  generalize st274 : step i274 s274 = s285
  obtain ⟨pc274,l274,df274,m274,r274⟩ := exec274 h274.live st274.symm
  have loc274 : s274.regs.get .rdx + 208 = addr (a.bid+26*8) := by rw [r263,r252,r241,r234,r230 .rdx (by decide),grdx];exact (BitVec.ofNat_add _ (208)).symm
  rw [loc274] at m274
  have p274 := single ha h274 i274 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st274.symm
    (xs:=[wr (a.bid+26*8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i274,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc274)
  obtain ⟨fr274,data274,same274⟩ := publish (t:=s285) h274.frame (he.wordFits (d:=26*8) (by decide))
    (output (a:=a) (j:=26) (by decide)) (n:=0) (by decide) m274
  have wr274 : Wrote s274.mem.read s285.mem.read (a.bid+26*8) 8 (0) := ⟨data274.2,same274⟩
  have h285 : Ready e a s285 285 := h274.store pc274 l274 df274 r274 fr274 rfl
  have b285 := record b274 he (by decide) (by decide) wr274 (by rfl)
  exact ⟨_,
    h285,
    (((((p230.join p234).join p241).join p252).join p263).join p274),
    b285,
    (by rw [r274, r263, r252, r241, r234, r230 .rdi (by decide), grdi]),
    (by rw [r274, r263, r252, r241, r234, r230 .rdx (by decide), grdx]),
    (by rw [r274, r263, r252, r241, r234, r230 .rsi (by decide), grsi])⟩

end Lantern.Proofs.X86_64.UpgradeBid
