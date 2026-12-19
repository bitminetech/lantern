import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def balanceLog (e : Env) (a : Args) (_idx : Nat) : Log := [
    entry e 229 (i229 a.mode),
    entry e 236 i236,
    entry e 239 i239,
    entry e 242 i242,
    entry e 246 i246,
    entry e 249 i249,
    entry e 252 i252,
    entry e 255 i255]

def balanceData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (field a+16) 8,
    rd (account a idx) 8]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.validators)
    (h : Ready e a s 229)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat)) :
    ∃ t, Ready e a t (if balance m a idx < sum.toNat then 503 else 261) ∧
      Segment e s t (balanceLog e a idx) (balanceData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rax = addr (balance m a idx) := by
  let s229 := s
  have h229 : Ready e a s229 229 := h
  have b229 : s229.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st229 : step (i229 a.mode) s229 = s236
  obtain ⟨pc229,l229,df229,m229,d229,r229⟩ := exec229 a.mode h229.live st229.symm
  have loc229 : s229.regs.get .rdi + addr (validatorsOffset a.mode.preset + 16) = addr (field a+16) := by rw [grdi];rw [modePreset];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc229] at d229
  have p229 := single ha h229 (i229 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st229.symm
    (xs:=[rd (field a+16) 8]) (by generalize a.mode = pr at loc229 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i229,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,validatorsOffset,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc229 ⊢ <;> exact loc229)
  have h236 : Ready e a s236 236 := h229.move pc229 l229 df229 m229 .rcx (by simp [sysvCalleeSaved])
    r229 (by rw [r229 _ (by decide)];exact h229.slot)
  have x229 : s236.regs.get .rcx = addr (a.funds) := by exact d229.trans (readWord (s:=s229) (fieldSpan he (off:=16) (by decide) (by decide)).fit (show u64At s229.mem.read (field a+16) = a.funds from by rw [b229];exact (read.read he (fieldSpan he (off:=16) (by decide) (by decide)).toInput).trans he.funds))
  have b236 : s236.mem.read = s.mem.read := by rw [m229]
  generalize st236 : step i236 s236 = s239
  obtain ⟨pc236,l236,df236,m236,d236,r236⟩ := exec236 h236.live st236.symm
  have p236 := single ha h236 i236 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st236.symm (xs:=[]) rfl
  have h239 : Ready e a s239 239 := h236.move pc236 l236 df236 m236 .rcx (by simp [sysvCalleeSaved])
    r236 (by rw [r236 _ (by decide)];exact h236.slot)
  have x236 : s239.regs.get .rcx = addr (pool a) := by rw [d236,x229,r229 .rdi (by decide),grdi];exact (BitVec.add_comm _ _).trans (BitVec.ofNat_add a.state a.funds).symm
  have b239 : s239.mem.read = s.mem.read := by rw [m236];exact b236
  generalize st239 : step i239 s239 = s242
  obtain ⟨pc239,l239,df239,m239,d239,r239⟩ := exec239 h239.live st239.symm
  have p239 := single ha h239 i239 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st239.symm (xs:=[]) rfl
  have h242 : Ready e a s242 242 := h239.move pc239 l239 df239 m239 .rax (by simp [sysvCalleeSaved])
    r239 (by rw [r239 _ (by decide)];exact h239.slot)
  have x239 : s242.regs.get .rax = addr (idx) := by rw [d239,r236 .r9 (by decide),r229 .r9 (by decide),gr9]
  have b242 : s242.mem.read = s.mem.read := by rw [m239];exact b239
  generalize st242 : step i242 s242 = s246
  obtain ⟨pc242,l242,df242,m242,d242,r242⟩ := exec242 h242.live st242.symm
  have p242 := single ha h242 i242 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st242.symm (xs:=[]) rfl
  have h246 : Ready e a s246 246 := h242.move pc242 l242 df242 m242 .rax (by simp [sysvCalleeSaved])
    r242 (by rw [r242 _ (by decide)];exact h242.slot)
  have x242 : s246.regs.get .rax = addr (idx*8) := by rw [d242,x239,leftShift]
  have b246 : s246.mem.read = s.mem.read := by rw [m242];exact b242
  generalize st246 : step i246 s246 = s249
  obtain ⟨pc246,l246,df246,m246,d246,r246⟩ := exec246 h246.live st246.symm
  have p246 := single ha h246 i246 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st246.symm (xs:=[]) rfl
  have h249 : Ready e a s249 249 := h246.move pc246 l246 df246 m246 .rcx (by simp [sysvCalleeSaved])
    r246 (by rw [r246 _ (by decide)];exact h246.slot)
  have x246 : s249.regs.get .rcx = addr (account a idx) := by rw [d246,r242 .rcx (by decide),r239 .rcx (by decide),x236,x242];exact (BitVec.ofNat_add (pool a) (idx*8)).symm
  have b249 : s249.mem.read = s.mem.read := by rw [m246];exact b246
  generalize st249 : step i249 s249 = s252
  obtain ⟨pc249,l249,df249,m249,d249,r249⟩ := exec249 h249.live st249.symm
  have loc249 : s249.regs.get .rcx = addr (account a idx) := by rw [x246]
  erw [loc249] at d249
  have p249 := single ha h249 i249 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st249.symm
    (xs:=[rd (account a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i249,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc249)
  have h252 : Ready e a s252 252 := h249.move pc249 l249 df249 m249 .rax (by simp [sysvCalleeSaved])
    r249 (by rw [r249 _ (by decide)];exact h249.slot)
  have x249 : s252.regs.get .rax = addr (balance m a idx) := by exact d249.trans (readWord (s:=s249) (accountSpan he hi).fit (show u64At s249.mem.read (account a idx) = balance m a idx from by rw [b249];exact (read.read he (accountSpan he hi).toInput).trans rfl))
  have b252 : s252.mem.read = s.mem.read := by rw [m249];exact b249
  generalize st252 : step i252 s252 = s255
  obtain ⟨pc252,l252,df252,m252,cf252,zf252,r252⟩ := exec252 h252.live st252.symm
  have p252 := single ha h252 i252 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st252.symm (xs:=[]) rfl
  have h255 : Ready e a s255 255 := h252.store pc252 l252 df252 r252 (by unfold Frame;rw [m252];exact h252.frame) rfl
  have b255 : s255.mem.read = s.mem.read := by rw [m252];exact b252
  obtain ⟨s261,h261,p255,m255,r255⟩ := branch255 ha h255 (balance m a idx < sum.toNat) (by
      simp [Cc.eval,cf252];rw [x249,addrVal (show balance m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),r249 .rsi (by decide),r246 .rsi (by decide),r242 .rsi (by decide),r239 .rsi (by decide),r236 .rsi (by decide),r229 .rsi (by decide),grsi,addrVal (UInt64.toNat_lt _)])
  have b261 : s261.mem.read = s.mem.read := by rw [m255];exact b255
  exact ⟨_,
    h261,
    (((((((p229.join p236).join p239).join p242).join p246).join p249).join p252).join p255),
    b261,
    (by rw [r255, r252, r249 .rdi (by decide), r246 .rdi (by decide), r242 .rdi (by decide), r239 .rdi (by decide), r236 .rdi (by decide), r229 .rdi (by decide), grdi]),
    (by rw [r255, r252, r249 .rdx (by decide), r246 .rdx (by decide), r242 .rdx (by decide), r239 .rdx (by decide), r236 .rdx (by decide), r229 .rdx (by decide), grdx]),
    (by rw [r255, r252, r249 .r8 (by decide), r246 .r8 (by decide), r242 .r8 (by decide), r239 .r8 (by decide), r236 .r8 (by decide), r229 .r8 (by decide), gr8]),
    (by rw [r255, r252, r249 .r9 (by decide), r246 .r9 (by decide), r242 .r9 (by decide), r239 .r9 (by decide), r236 .r9 (by decide), r229 .r9 (by decide), gr9]),
    (by rw [r255, r252, r249 .r11 (by decide), r246 .r11 (by decide), r242 .r11 (by decide), r239 .r11 (by decide), r236 .r11 (by decide), r229 .r11 (by decide), gr11]),
    (by rw [r255, r252, r249 .rsi (by decide), r246 .rsi (by decide), r242 .rsi (by decide), r239 .rsi (by decide), r236 .rsi (by decide), r229 .rsi (by decide), grsi]),
    (by rw [r255, r252, x249])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
