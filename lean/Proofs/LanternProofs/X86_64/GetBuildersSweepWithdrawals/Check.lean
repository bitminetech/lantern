import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuildersSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def checkLog (e : Env) (_a : Args) : Log := [
    entry e 288 i288,
    entry e 291 i291,
    entry e 294 i294,
    entry e 298 i298,
    entry e 302 i302,
    entry e 305 i305,
    entry e 308 i308,
    entry e 311 i311,
    entry e 314 i314,
    entry e 317 i317,
    entry e 321 i321]

def checkData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+32) 8,
    rd (a.out+0) 8]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hp : sum.toNat < balance m a idx)
    (h : Ready e a s 288)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (grax : s.regs.get .rax = addr (balance m a idx)) :
    ∃ t, Ready e a t (if next.toNat = 2^64-1 then 431 else 323) ∧
      Segment e s t (checkLog e a) (checkData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr ((remaining m a idx sum).toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (dest a ws.size) ∧
      t.regs.get .rax = addr (next.toNat) := by
  let s288 := s
  have h288 : Ready e a s288 288 := h
  have b288 : s288.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st288 : step i288 s288 = s291
  obtain ⟨pc288,l288,df288,m288,d288,r288⟩ := exec288 h288.live st288.symm
  have p288 := single ha h288 i288 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st288.symm (xs:=[]) rfl
  have h291 : Ready e a s291 291 := h288.move pc288 l288 df288 m288 .rax (by simp [sysvCalleeSaved])
    r288 (by rw [r288 _ (by decide)];exact h288.slot)
  have x288 : s291.regs.get .rax = addr ((remaining m a idx sum).toNat) := by rw [d288,grax,grsi,remWord hp]
  have b291 : s291.mem.read = s.mem.read := by rw [m288]
  generalize st291 : step i291 s291 = s294
  obtain ⟨pc291,l291,df291,m291,d291,r291⟩ := exec291 h291.live st291.symm
  have p291 := single ha h291 i291 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st291.symm (xs:=[]) rfl
  have h294 : Ready e a s294 294 := h291.move pc291 l291 df291 m291 .rsi (by simp [sysvCalleeSaved])
    r291 (by rw [r291 _ (by decide)];exact h291.slot)
  have x291 : s294.regs.get .rsi = addr ((remaining m a idx sum).toNat) := by rw [d291,x288]
  have b294 : s294.mem.read = s.mem.read := by rw [m291];exact b291
  generalize st294 : step i294 s294 = s298
  obtain ⟨pc294,l294,df294,m294,d294,r294⟩ := exec294 h294.live st294.symm
  have loc294 : s294.regs.get .r8 + 32 = addr (a.out+32) := by rw [r291 .r8 (by decide),r288 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  rw [loc294] at d294
  have p294 := single ha h294 i294 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st294.symm
    (xs:=[rd (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i294,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc294)
  have h298 : Ready e a s298 298 := h294.move pc294 l294 df294 m294 .rax (by simp [sysvCalleeSaved])
    r294 (by rw [r294 _ (by decide)];exact h294.slot)
  have x294 : s298.regs.get .rax = addr (ws.size) := by exact d294.trans (readWord (s:=s294) (outSpan he (off:=32) (by decide) (by decide)).fit (show u64At s294.mem.read (a.out+32) = ws.size from by rw [b294];exact pub.count.2))
  have b298 : s298.mem.read = s.mem.read := by rw [m294];exact b294
  generalize st298 : step i298 s298 = s302
  obtain ⟨pc298,l298,df298,m298,d298,r298⟩ := exec298 h298.live st298.symm
  have p298 := single ha h298 i298 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st298.symm (xs:=[]) rfl
  have h302 : Ready e a s302 302 := h298.move pc298 l298 df298 m298 .rax (by simp [sysvCalleeSaved])
    r298 (by rw [r298 _ (by decide)];exact h298.slot)
  have x298 : s302.regs.get .rax = addr (ws.size*16) := by rw [d298,x294,leftShift]
  have b302 : s302.mem.read = s.mem.read := by rw [m298];exact b298
  generalize st302 : step i302 s302 = s305
  obtain ⟨pc302,l302,df302,m302,d302,r302⟩ := exec302 h302.live st302.symm
  have p302 := single ha h302 i302 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st302.symm (xs:=[]) rfl
  have h305 : Ready e a s305 305 := h302.move pc302 l302 df302 m302 .r10 (by simp [sysvCalleeSaved])
    r302 (by rw [r302 _ (by decide)];exact h302.slot)
  have x302 : s305.regs.get .r10 = addr (a.out) := by rw [d302,r298 .r8 (by decide),r294 .r8 (by decide),r291 .r8 (by decide),r288 .r8 (by decide),gr8]
  have b305 : s305.mem.read = s.mem.read := by rw [m302];exact b302
  generalize st305 : step i305 s305 = s308
  obtain ⟨pc305,l305,df305,m305,d305,r305⟩ := exec305 h305.live st305.symm
  have p305 := single ha h305 i305 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st305.symm (xs:=[]) rfl
  have h308 : Ready e a s308 308 := h305.move pc305 l305 df305 m305 .r10 (by simp [sysvCalleeSaved])
    r305 (by rw [r305 _ (by decide)];exact h305.slot)
  have x305 : s308.regs.get .r10 = addr (a.out+ws.size*16) := by rw [d305,x302,r302 .rax (by decide),x298];exact (BitVec.ofNat_add (a.out) (ws.size*16)).symm
  have b308 : s308.mem.read = s.mem.read := by rw [m305];exact b305
  generalize st308 : step i308 s308 = s311
  obtain ⟨pc308,l308,df308,m308,d308,r308⟩ := exec308 h308.live st308.symm
  have p308 := single ha h308 i308 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st308.symm (xs:=[]) rfl
  have h311 : Ready e a s311 311 := h308.move pc308 l308 df308 m308 .rax (by simp [sysvCalleeSaved])
    r308 (by rw [r308 _ (by decide)];exact h308.slot)
  have x308 : s311.regs.get .rax = addr (ws.size*16+ws.size*16) := by rw [d308,r305 .rax (by decide),r302 .rax (by decide),x298];exact (BitVec.ofNat_add (ws.size*16) (ws.size*16)).symm
  have b311 : s311.mem.read = s.mem.read := by rw [m308];exact b308
  generalize st311 : step i311 s311 = s314
  obtain ⟨pc311,l311,df311,m311,d311,r311⟩ := exec311 h311.live st311.symm
  have p311 := single ha h311 i311 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st311.symm (xs:=[]) rfl
  have h314 : Ready e a s314 314 := h311.move pc311 l311 df311 m311 .r10 (by simp [sysvCalleeSaved])
    r311 (by rw [r311 _ (by decide)];exact h311.slot)
  have x311 : s314.regs.get .r10 = addr (dest a ws.size) := by rw [d311,r308 .r10 (by decide),x305,x308];exact rowEnd a.out ws.size 16
  have b314 : s314.mem.read = s.mem.read := by rw [m311];exact b311
  generalize st314 : step i314 s314 = s317
  obtain ⟨pc314,l314,df314,m314,d314,r314⟩ := exec314 h314.live st314.symm
  have loc314 : s314.regs.get .r8 = addr (a.out+0) := by rw [r311 .r8 (by decide),r308 .r8 (by decide),r305 .r8 (by decide),r302 .r8 (by decide),r298 .r8 (by decide),r294 .r8 (by decide),r291 .r8 (by decide),r288 .r8 (by decide),gr8];rfl
  rw [loc314] at d314
  have p314 := single ha h314 i314 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st314.symm
    (xs:=[rd (a.out+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i314,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc314)
  have h317 : Ready e a s317 317 := h314.move pc314 l314 df314 m314 .rax (by simp [sysvCalleeSaved])
    r314 (by rw [r314 _ (by decide)];exact h314.slot)
  have x314 : s317.regs.get .rax = addr (next.toNat) := by exact d314.trans (readWord (s:=s314) (outSpan he (off:=0) (by decide) (by decide)).fit (show u64At s314.mem.read (a.out+0) = next.toNat from by rw [b314];exact pub.index.2))
  have b317 : s317.mem.read = s.mem.read := by rw [m314];exact b314
  generalize st317 : step i317 s317 = s321
  obtain ⟨pc317,l317,df317,m317,cf317,zf317,r317⟩ := exec317 h317.live st317.symm
  have p317 := single ha h317 i317 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st317.symm (xs:=[]) rfl
  have h321 : Ready e a s321 321 := h317.store pc317 l317 df317 r317 (by unfold Frame;rw [m317];exact h317.frame) rfl
  have b321 : s321.mem.read = s.mem.read := by rw [m317];exact b317
  obtain ⟨s323,h323,p321,m321,r321⟩ := branch321 ha h321 (next.toNat = 2^64-1) (by
      simp only [Cc.eval,zf317,x314];exact last next)
  have b323 : s323.mem.read = s.mem.read := by rw [m321];exact b321
  exact ⟨_,
    h323,
    ((((((((((p288.join p291).join p294).join p298).join p302).join p305).join p308).join p311).join p314).join p317).join p321),
    b323,
    (by rw [r321, r317, r314 .rdi (by decide), r311 .rdi (by decide), r308 .rdi (by decide), r305 .rdi (by decide), r302 .rdi (by decide), r298 .rdi (by decide), r294 .rdi (by decide), r291 .rdi (by decide), r288 .rdi (by decide), grdi]),
    (by rw [r321, r317, r314 .rdx (by decide), r311 .rdx (by decide), r308 .rdx (by decide), r305 .rdx (by decide), r302 .rdx (by decide), r298 .rdx (by decide), r294 .rdx (by decide), r291 .rdx (by decide), r288 .rdx (by decide), grdx]),
    (by rw [r321, r317, r314 .r8 (by decide), r311 .r8 (by decide), r308 .r8 (by decide), r305 .r8 (by decide), r302 .r8 (by decide), r298 .r8 (by decide), r294 .r8 (by decide), r291 .r8 (by decide), r288 .r8 (by decide), gr8]),
    (by rw [r321, r317, r314 .r9 (by decide), r311 .r9 (by decide), r308 .r9 (by decide), r305 .r9 (by decide), r302 .r9 (by decide), r298 .r9 (by decide), r294 .r9 (by decide), r291 .r9 (by decide), r288 .r9 (by decide), gr9]),
    (by rw [r321, r317, r314 .r11 (by decide), r311 .r11 (by decide), r308 .r11 (by decide), r305 .r11 (by decide), r302 .r11 (by decide), r298 .r11 (by decide), r294 .r11 (by decide), r291 .r11 (by decide), r288 .r11 (by decide), gr11]),
    (by rw [r321, r317, r314 .rsi (by decide), r311 .rsi (by decide), r308 .rsi (by decide), r305 .rsi (by decide), r302 .rsi (by decide), r298 .rsi (by decide), r294 .rsi (by decide), x291]),
    (by rw [r321, r317, r314 .rcx (by decide), r311 .rcx (by decide), r308 .rcx (by decide), r305 .rcx (by decide), r302 .rcx (by decide), r298 .rcx (by decide), r294 .rcx (by decide), r291 .rcx (by decide), r288 .rcx (by decide), grcx]),
    (by rw [r321, r317, r314 .r10 (by decide), x311]),
    (by rw [r321, r317, x314])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals
