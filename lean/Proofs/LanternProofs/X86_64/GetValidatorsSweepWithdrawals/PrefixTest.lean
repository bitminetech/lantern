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

def prefixtestLog (e : Env) (a : Args) (_idx : Nat) : Log := [
    entry e 261 i261,
    entry e 264 i264,
    entry e 267 (i267 a.mode),
    entry e 274 i274,
    entry e 277 i277,
    entry e 280 i280,
    entry e 284 i284,
    entry e 287 i287,
    entry e 291 i291,
    entry e 295 i295]

def prefixtestData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (field a+0) 8,
    rd (source a idx+48) 1]


theorem runPrefixTest (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (safe : sum.toNat ≤ balance m a idx)
    (hi : idx < a.validators)
    (h : Ready e a s 261)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grax : s.regs.get .rax = addr (balance m a idx)) :
    ∃ t, Ready e a t (if prefixByte m a idx = 1 then 307 else 297) ∧
      Segment e s t (prefixtestLog e a idx) (prefixtestData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr ((net m a idx sum).toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .rax = addr (prefixByte m a idx) := by
  let s261 := s
  have h261 : Ready e a s261 261 := h
  have b261 : s261.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st261 : step i261 s261 = s264
  obtain ⟨pc261,l261,df261,m261,d261,r261⟩ := exec261 h261.live st261.symm
  have p261 := single ha h261 i261 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st261.symm (xs:=[]) rfl
  have h264 : Ready e a s264 264 := h261.move pc261 l261 df261 m261 .rax (by simp [sysvCalleeSaved])
    r261 (by rw [r261 _ (by decide)];exact h261.slot)
  have x261 : s264.regs.get .rax = addr ((net m a idx sum).toNat) := by rw [d261,grax,grsi,netWord safe]
  have b264 : s264.mem.read = s.mem.read := by rw [m261]
  generalize st264 : step i264 s264 = s267
  obtain ⟨pc264,l264,df264,m264,d264,r264⟩ := exec264 h264.live st264.symm
  have p264 := single ha h264 i264 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st264.symm (xs:=[]) rfl
  have h267 : Ready e a s267 267 := h264.move pc264 l264 df264 m264 .rsi (by simp [sysvCalleeSaved])
    r264 (by rw [r264 _ (by decide)];exact h264.slot)
  have x264 : s267.regs.get .rsi = addr ((net m a idx sum).toNat) := by rw [d264,x261]
  have b267 : s267.mem.read = s.mem.read := by rw [m264];exact b264
  generalize st267 : step (i267 a.mode) s267 = s274
  obtain ⟨pc267,l267,df267,m267,d267,r267⟩ := exec267 a.mode h267.live st267.symm
  have loc267 : s267.regs.get .rdi + addr (validatorsOffset a.mode.preset + 0) = addr (field a+0) := by rw [r264 .rdi (by decide),r261 .rdi (by decide),grdi];rw [modePreset];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc267] at d267
  have p267 := single ha h267 (i267 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st267.symm
    (xs:=[rd (field a+0) 8]) (by generalize a.mode = pr at loc267 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i267,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,validatorsOffset,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc267 ⊢ <;> exact loc267)
  have h274 : Ready e a s274 274 := h267.move pc267 l267 df267 m267 .rcx (by simp [sysvCalleeSaved])
    r267 (by rw [r267 _ (by decide)];exact h267.slot)
  have x267 : s274.regs.get .rcx = addr (a.offset) := by exact d267.trans (readWord (s:=s267) (fieldSpan he (off:=0) (by decide) (by decide)).fit (show u64At s267.mem.read (field a+0) = a.offset from by rw [b267];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off))
  have b274 : s274.mem.read = s.mem.read := by rw [m267];exact b267
  generalize st274 : step i274 s274 = s277
  obtain ⟨pc274,l274,df274,m274,d274,r274⟩ := exec274 h274.live st274.symm
  have p274 := single ha h274 i274 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st274.symm (xs:=[]) rfl
  have h277 : Ready e a s277 277 := h274.move pc274 l274 df274 m274 .rcx (by simp [sysvCalleeSaved])
    r274 (by rw [r274 _ (by decide)];exact h274.slot)
  have x274 : s277.regs.get .rcx = addr (base a) := by rw [d274,x267,r267 .rdi (by decide),r264 .rdi (by decide),r261 .rdi (by decide),grdi];exact (BitVec.add_comm _ _).trans (BitVec.ofNat_add a.state a.offset).symm
  have b277 : s277.mem.read = s.mem.read := by rw [m274];exact b274
  generalize st277 : step i277 s277 = s280
  obtain ⟨pc277,l277,df277,m277,d277,r277⟩ := exec277 h277.live st277.symm
  have p277 := single ha h277 i277 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st277.symm (xs:=[]) rfl
  have h280 : Ready e a s280 280 := h277.move pc277 l277 df277 m277 .rax (by simp [sysvCalleeSaved])
    r277 (by rw [r277 _ (by decide)];exact h277.slot)
  have x277 : s280.regs.get .rax = addr (idx) := by rw [d277,r274 .r9 (by decide),r267 .r9 (by decide),r264 .r9 (by decide),r261 .r9 (by decide),gr9]
  have b280 : s280.mem.read = s.mem.read := by rw [m277];exact b277
  generalize st280 : step i280 s280 = s284
  obtain ⟨pc280,l280,df280,m280,d280,r280⟩ := exec280 h280.live st280.symm
  have p280 := single ha h280 i280 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st280.symm (xs:=[]) rfl
  have h284 : Ready e a s284 284 := h280.move pc280 l280 df280 m280 .rax (by simp [sysvCalleeSaved])
    r280 (by rw [r280 _ (by decide)];exact h280.slot)
  have x280 : s284.regs.get .rax = addr (idx*128) := by rw [d280,x277,leftShift]
  have b284 : s284.mem.read = s.mem.read := by rw [m280];exact b280
  generalize st284 : step i284 s284 = s287
  obtain ⟨pc284,l284,df284,m284,d284,r284⟩ := exec284 h284.live st284.symm
  have p284 := single ha h284 i284 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st284.symm (xs:=[]) rfl
  have h287 : Ready e a s287 287 := h284.move pc284 l284 df284 m284 .rcx (by simp [sysvCalleeSaved])
    r284 (by rw [r284 _ (by decide)];exact h284.slot)
  have x284 : s287.regs.get .rcx = addr (source a idx) := by rw [d284,r280 .rcx (by decide),r277 .rcx (by decide),x274,x280];exact (BitVec.ofNat_add (base a) (idx*128)).symm
  have b287 : s287.mem.read = s.mem.read := by rw [m284];exact b284
  generalize st287 : step i287 s287 = s291
  obtain ⟨pc287,l287,df287,m287,d287,r287⟩ := exec287 h287.live st287.symm
  have loc287 : s287.regs.get .rcx + 48 = addr (source a idx+48) := by rw [x284];exact (BitVec.ofNat_add (source a idx) 48).symm
  erw [loc287] at d287
  have p287 := single ha h287 i287 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st287.symm
    (xs:=[rd (source a idx+48) 1]) (by simp [accessOf,dataAccesses,operandAccess,i287,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc287)
  have h291 : Ready e a s291 291 := h287.move pc287 l287 df287 m287 .rax (by simp [sysvCalleeSaved])
    r287 (by rw [r287 _ (by decide)];exact h287.slot)
  have x287 : s291.regs.get .rax = addr (prefixByte m a idx) := by exact d287.trans (readFlag (s:=s287) (itemSpan he hi (off:=48) (n:=1) (by decide)).fit (show readLE s287.mem.read (source a idx+48) 1 = prefixByte m a idx from by rw [b287];exact (read.read he (itemSpan he hi (off:=48) (n:=1) (by decide))).trans (prefixRead _ _ _)))
  have b291 : s291.mem.read = s.mem.read := by rw [m287];exact b287
  generalize st291 : step i291 s291 = s295
  obtain ⟨pc291,l291,df291,m291,cf291,zf291,r291⟩ := exec291 h291.live st291.symm
  have p291 := single ha h291 i291 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st291.symm (xs:=[]) rfl
  have h295 : Ready e a s295 295 := h291.store pc291 l291 df291 r291 (by unfold Frame;rw [m291];exact h291.frame) rfl
  have b295 : s295.mem.read = s.mem.read := by rw [m291];exact b291
  obtain ⟨s297,h297,p295,m295,r295⟩ := branch295 ha h295 (prefixByte m a idx = 1) (by
      simp only [Cc.eval,zf291];rw [x287];exact wordEq (prefixLt _ _ _) (by decide : 1 < 2^64))
  have b297 : s297.mem.read = s.mem.read := by rw [m295];exact b295
  exact ⟨_,
    h297,
    (((((((((p261.join p264).join p267).join p274).join p277).join p280).join p284).join p287).join p291).join p295),
    b297,
    (by rw [r295, r291, r287 .rdi (by decide), r284 .rdi (by decide), r280 .rdi (by decide), r277 .rdi (by decide), r274 .rdi (by decide), r267 .rdi (by decide), r264 .rdi (by decide), r261 .rdi (by decide), grdi]),
    (by rw [r295, r291, r287 .rdx (by decide), r284 .rdx (by decide), r280 .rdx (by decide), r277 .rdx (by decide), r274 .rdx (by decide), r267 .rdx (by decide), r264 .rdx (by decide), r261 .rdx (by decide), grdx]),
    (by rw [r295, r291, r287 .r8 (by decide), r284 .r8 (by decide), r280 .r8 (by decide), r277 .r8 (by decide), r274 .r8 (by decide), r267 .r8 (by decide), r264 .r8 (by decide), r261 .r8 (by decide), gr8]),
    (by rw [r295, r291, r287 .r9 (by decide), r284 .r9 (by decide), r280 .r9 (by decide), r277 .r9 (by decide), r274 .r9 (by decide), r267 .r9 (by decide), r264 .r9 (by decide), r261 .r9 (by decide), gr9]),
    (by rw [r295, r291, r287 .r11 (by decide), r284 .r11 (by decide), r280 .r11 (by decide), r277 .r11 (by decide), r274 .r11 (by decide), r267 .r11 (by decide), r264 .r11 (by decide), r261 .r11 (by decide), gr11]),
    (by rw [r295, r291, r287 .rsi (by decide), r284 .rsi (by decide), r280 .rsi (by decide), r277 .rsi (by decide), r274 .rsi (by decide), r267 .rsi (by decide), x264]),
    (by rw [r295, r291, r287 .rcx (by decide), x284]),
    (by rw [r295, r291, x287])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
