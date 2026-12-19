import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetPendingPartialWithdrawals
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

def exittestLog (e : Env) (a : Args) (_idx : Nat) : Log := [
    entry e 277 i277,
    entry e 280 i280,
    entry e 283 (i283 a.mode),
    entry e 290 i290,
    entry e 293 i293,
    entry e 296 i296,
    entry e 300 i300,
    entry e 303 i303,
    entry e 307 i307,
    entry e 311 i311]

def exittestData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (field a+0) 8,
    rd (source a idx+112) 8]


theorem runExitTest (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (safe : sum.toNat ≤ balance m a idx)
    (hi : idx < a.validators)
    (h : Ready e a s 277)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grax : s.regs.get .rax = addr (balance m a idx)) :
    ∃ t, Ready e a t (if exitAt m a idx ≠ 2^64-1 then 435 else 313) ∧
      Segment e s t (exittestLog e a idx) (exittestData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr ((net m a idx sum).toNat) ∧
      t.regs.get .rcx = addr (source a idx) := by
  let s277 := s
  have h277 : Ready e a s277 277 := h
  have b277 : s277.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st277 : step i277 s277 = s280
  obtain ⟨pc277,l277,df277,m277,d277,r277⟩ := exec277 h277.live st277.symm
  have p277 := single ha h277 i277 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st277.symm (xs:=[]) rfl
  have h280 : Ready e a s280 280 := h277.move pc277 l277 df277 m277 .rax (by simp [sysvCalleeSaved])
    r277 (by rw [r277 _ (by decide)];exact h277.slot)
  have x277 : s280.regs.get .rax = addr ((net m a idx sum).toNat) := by rw [d277,grax,grsi,netWord safe]
  have b280 : s280.mem.read = s.mem.read := by rw [m277]
  generalize st280 : step i280 s280 = s283
  obtain ⟨pc280,l280,df280,m280,d280,r280⟩ := exec280 h280.live st280.symm
  have p280 := single ha h280 i280 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st280.symm (xs:=[]) rfl
  have h283 : Ready e a s283 283 := h280.move pc280 l280 df280 m280 .rsi (by simp [sysvCalleeSaved])
    r280 (by rw [r280 _ (by decide)];exact h280.slot)
  have x280 : s283.regs.get .rsi = addr ((net m a idx sum).toNat) := by rw [d280,x277]
  have b283 : s283.mem.read = s.mem.read := by rw [m280];exact b280
  generalize st283 : step (i283 a.mode) s283 = s290
  obtain ⟨pc283,l283,df283,m283,d283,r283⟩ := exec283 a.mode h283.live st283.symm
  have loc283 : s283.regs.get .rdi + addr (validatorsOffset a.mode.preset + 0) = addr (field a+0) := by rw [r280 .rdi (by decide),r277 .rdi (by decide),grdi];rw [modePreset];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc283] at d283
  have p283 := single ha h283 (i283 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st283.symm
    (xs:=[rd (field a+0) 8]) (by generalize a.mode = pr at loc283 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i283,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,validatorsOffset,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc283 ⊢ <;> exact loc283)
  have h290 : Ready e a s290 290 := h283.move pc283 l283 df283 m283 .rcx (by simp [sysvCalleeSaved])
    r283 (by rw [r283 _ (by decide)];exact h283.slot)
  have x283 : s290.regs.get .rcx = addr (a.offset) := by exact d283.trans (readWord (s:=s283) (fieldSpan he (off:=0) (by decide) (by decide)).fit (show u64At s283.mem.read (field a+0) = a.offset from by rw [b283];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off))
  have b290 : s290.mem.read = s.mem.read := by rw [m283];exact b283
  generalize st290 : step i290 s290 = s293
  obtain ⟨pc290,l290,df290,m290,d290,r290⟩ := exec290 h290.live st290.symm
  have p290 := single ha h290 i290 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st290.symm (xs:=[]) rfl
  have h293 : Ready e a s293 293 := h290.move pc290 l290 df290 m290 .rcx (by simp [sysvCalleeSaved])
    r290 (by rw [r290 _ (by decide)];exact h290.slot)
  have x290 : s293.regs.get .rcx = addr (base a) := by rw [d290,x283,r283 .rdi (by decide),r280 .rdi (by decide),r277 .rdi (by decide),grdi];exact (BitVec.add_comm _ _).trans (BitVec.ofNat_add a.state a.offset).symm
  have b293 : s293.mem.read = s.mem.read := by rw [m290];exact b290
  generalize st293 : step i293 s293 = s296
  obtain ⟨pc293,l293,df293,m293,d293,r293⟩ := exec293 h293.live st293.symm
  have p293 := single ha h293 i293 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st293.symm (xs:=[]) rfl
  have h296 : Ready e a s296 296 := h293.move pc293 l293 df293 m293 .rax (by simp [sysvCalleeSaved])
    r293 (by rw [r293 _ (by decide)];exact h293.slot)
  have x293 : s296.regs.get .rax = addr (idx) := by rw [d293,r290 .r11 (by decide),r283 .r11 (by decide),r280 .r11 (by decide),r277 .r11 (by decide),gr11]
  have b296 : s296.mem.read = s.mem.read := by rw [m293];exact b293
  generalize st296 : step i296 s296 = s300
  obtain ⟨pc296,l296,df296,m296,d296,r296⟩ := exec296 h296.live st296.symm
  have p296 := single ha h296 i296 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st296.symm (xs:=[]) rfl
  have h300 : Ready e a s300 300 := h296.move pc296 l296 df296 m296 .rax (by simp [sysvCalleeSaved])
    r296 (by rw [r296 _ (by decide)];exact h296.slot)
  have x296 : s300.regs.get .rax = addr (idx*128) := by rw [d296,x293,leftShift]
  have b300 : s300.mem.read = s.mem.read := by rw [m296];exact b296
  generalize st300 : step i300 s300 = s303
  obtain ⟨pc300,l300,df300,m300,d300,r300⟩ := exec300 h300.live st300.symm
  have p300 := single ha h300 i300 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st300.symm (xs:=[]) rfl
  have h303 : Ready e a s303 303 := h300.move pc300 l300 df300 m300 .rcx (by simp [sysvCalleeSaved])
    r300 (by rw [r300 _ (by decide)];exact h300.slot)
  have x300 : s303.regs.get .rcx = addr (source a idx) := by rw [d300,r296 .rcx (by decide),r293 .rcx (by decide),x290,x296];exact (BitVec.ofNat_add (base a) (idx*128)).symm
  have b303 : s303.mem.read = s.mem.read := by rw [m300];exact b300
  generalize st303 : step i303 s303 = s307
  obtain ⟨pc303,l303,df303,m303,d303,r303⟩ := exec303 h303.live st303.symm
  have loc303 : s303.regs.get .rcx + 112 = addr (source a idx+112) := by rw [x300];exact (BitVec.ofNat_add (source a idx) 112).symm
  erw [loc303] at d303
  have p303 := single ha h303 i303 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st303.symm
    (xs:=[rd (source a idx+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i303,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc303)
  have h307 : Ready e a s307 307 := h303.move pc303 l303 df303 m303 .rax (by simp [sysvCalleeSaved])
    r303 (by rw [r303 _ (by decide)];exact h303.slot)
  have x303 : s307.regs.get .rax = addr (exitAt m a idx) := by exact d303.trans (readWord (s:=s303) (itemAligned he hi (off:=112) (by decide) (by decide)).fit (show u64At s303.mem.read (source a idx+112) = exitAt m a idx from by rw [b303];exact (read.read he (itemAligned he hi (off:=112) (by decide) (by decide)).toInput).trans rfl))
  have b307 : s307.mem.read = s.mem.read := by rw [m303];exact b303
  generalize st307 : step i307 s307 = s311
  obtain ⟨pc307,l307,df307,m307,cf307,zf307,r307⟩ := exec307 h307.live st307.symm
  have p307 := single ha h307 i307 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st307.symm (xs:=[]) rfl
  have h311 : Ready e a s311 311 := h307.store pc307 l307 df307 r307 (by unfold Frame;rw [m307];exact h307.frame) rfl
  have b311 : s311.mem.read = s.mem.read := by rw [m307];exact b307
  obtain ⟨s313,h313,p311,m311,r311⟩ := branch311 ha h311 (exitAt m a idx ≠ 2^64-1) (by
      simp only [Cc.eval,zf307];rw [x303];exact notEq (GetIndexForNewBuilder.u64At_lt _ _) (by decide : 2^64-1 < 2^64))
  have b313 : s313.mem.read = s.mem.read := by rw [m311];exact b311
  exact ⟨_,
    h313,
    (((((((((p277.join p280).join p283).join p290).join p293).join p296).join p300).join p303).join p307).join p311),
    b313,
    (by rw [r311, r307, r303 .rdi (by decide), r300 .rdi (by decide), r296 .rdi (by decide), r293 .rdi (by decide), r290 .rdi (by decide), r283 .rdi (by decide), r280 .rdi (by decide), r277 .rdi (by decide), grdi]),
    (by rw [r311, r307, r303 .rdx (by decide), r300 .rdx (by decide), r296 .rdx (by decide), r293 .rdx (by decide), r290 .rdx (by decide), r283 .rdx (by decide), r280 .rdx (by decide), r277 .rdx (by decide), grdx]),
    (by rw [r311, r307, r303 .r8 (by decide), r300 .r8 (by decide), r296 .r8 (by decide), r293 .r8 (by decide), r290 .r8 (by decide), r283 .r8 (by decide), r280 .r8 (by decide), r277 .r8 (by decide), gr8]),
    (by rw [r311, r307, r303 .r9 (by decide), r300 .r9 (by decide), r296 .r9 (by decide), r293 .r9 (by decide), r290 .r9 (by decide), r283 .r9 (by decide), r280 .r9 (by decide), r277 .r9 (by decide), gr9]),
    (by rw [r311, r307, r303 .r11 (by decide), r300 .r11 (by decide), r296 .r11 (by decide), r293 .r11 (by decide), r290 .r11 (by decide), r283 .r11 (by decide), r280 .r11 (by decide), r277 .r11 (by decide), gr11]),
    (by rw [r311, r307, r303 .rsi (by decide), r300 .rsi (by decide), r296 .rsi (by decide), r293 .rsi (by decide), r290 .rsi (by decide), r283 .rsi (by decide), x280]),
    (by rw [r311, r307, r303 .rcx (by decide), x300])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
