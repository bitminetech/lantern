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

def balanceLog (e : Env) (a : Args) (_idx : Nat) : Log := [
    entry e 245 (i245 a.mode),
    entry e 252 i252,
    entry e 255 i255,
    entry e 258 i258,
    entry e 262 i262,
    entry e 265 i265,
    entry e 268 i268,
    entry e 271 i271]

def balanceData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (field a+16) 8,
    rd (account a idx) 8]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.validators)
    (h : Ready e a s 245)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat)) :
    ∃ t, Ready e a t (if balance m a idx < sum.toNat then 477 else 277) ∧
      Segment e s t (balanceLog e a idx) (balanceData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rax = addr (balance m a idx) := by
  let s245 := s
  have h245 : Ready e a s245 245 := h
  have b245 : s245.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st245 : step (i245 a.mode) s245 = s252
  obtain ⟨pc245,l245,df245,m245,d245,r245⟩ := exec245 a.mode h245.live st245.symm
  have loc245 : s245.regs.get .rdi + addr (validatorsOffset a.mode.preset + 16) = addr (field a+16) := by rw [grdi];rw [modePreset];unfold field;rw [Nat.add_assoc];exact (BitVec.ofNat_add _ _).symm
  erw [loc245] at d245
  have p245 := single ha h245 (i245 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st245.symm
    (xs:=[rd (field a+16) 8]) (by generalize a.mode = pr at loc245 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i245,Ea.addr,Ea.offset,rd,wr,Size.bytes,AddBuilderToRegistry.lastField,validatorsOffset,Mode.preset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc245 ⊢ <;> exact loc245)
  have h252 : Ready e a s252 252 := h245.move pc245 l245 df245 m245 .rcx (by simp [sysvCalleeSaved])
    r245 (by rw [r245 _ (by decide)];exact h245.slot)
  have x245 : s252.regs.get .rcx = addr (a.funds) := by exact d245.trans (readWord (s:=s245) (fieldSpan he (off:=16) (by decide) (by decide)).fit (show u64At s245.mem.read (field a+16) = a.funds from by rw [b245];exact (read.read he (fieldSpan he (off:=16) (by decide) (by decide)).toInput).trans he.funds))
  have b252 : s252.mem.read = s.mem.read := by rw [m245]
  generalize st252 : step i252 s252 = s255
  obtain ⟨pc252,l252,df252,m252,d252,r252⟩ := exec252 h252.live st252.symm
  have p252 := single ha h252 i252 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st252.symm (xs:=[]) rfl
  have h255 : Ready e a s255 255 := h252.move pc252 l252 df252 m252 .rcx (by simp [sysvCalleeSaved])
    r252 (by rw [r252 _ (by decide)];exact h252.slot)
  have x252 : s255.regs.get .rcx = addr (pool a) := by rw [d252,x245,r245 .rdi (by decide),grdi];exact (BitVec.add_comm _ _).trans (BitVec.ofNat_add a.state a.funds).symm
  have b255 : s255.mem.read = s.mem.read := by rw [m252];exact b252
  generalize st255 : step i255 s255 = s258
  obtain ⟨pc255,l255,df255,m255,d255,r255⟩ := exec255 h255.live st255.symm
  have p255 := single ha h255 i255 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st255.symm (xs:=[]) rfl
  have h258 : Ready e a s258 258 := h255.move pc255 l255 df255 m255 .rax (by simp [sysvCalleeSaved])
    r255 (by rw [r255 _ (by decide)];exact h255.slot)
  have x255 : s258.regs.get .rax = addr (idx) := by rw [d255,r252 .r11 (by decide),r245 .r11 (by decide),gr11]
  have b258 : s258.mem.read = s.mem.read := by rw [m255];exact b255
  generalize st258 : step i258 s258 = s262
  obtain ⟨pc258,l258,df258,m258,d258,r258⟩ := exec258 h258.live st258.symm
  have p258 := single ha h258 i258 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st258.symm (xs:=[]) rfl
  have h262 : Ready e a s262 262 := h258.move pc258 l258 df258 m258 .rax (by simp [sysvCalleeSaved])
    r258 (by rw [r258 _ (by decide)];exact h258.slot)
  have x258 : s262.regs.get .rax = addr (idx*8) := by rw [d258,x255,leftShift]
  have b262 : s262.mem.read = s.mem.read := by rw [m258];exact b258
  generalize st262 : step i262 s262 = s265
  obtain ⟨pc262,l262,df262,m262,d262,r262⟩ := exec262 h262.live st262.symm
  have p262 := single ha h262 i262 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st262.symm (xs:=[]) rfl
  have h265 : Ready e a s265 265 := h262.move pc262 l262 df262 m262 .rcx (by simp [sysvCalleeSaved])
    r262 (by rw [r262 _ (by decide)];exact h262.slot)
  have x262 : s265.regs.get .rcx = addr (account a idx) := by rw [d262,r258 .rcx (by decide),r255 .rcx (by decide),x252,x258];exact (BitVec.ofNat_add (pool a) (idx*8)).symm
  have b265 : s265.mem.read = s.mem.read := by rw [m262];exact b262
  generalize st265 : step i265 s265 = s268
  obtain ⟨pc265,l265,df265,m265,d265,r265⟩ := exec265 h265.live st265.symm
  have loc265 : s265.regs.get .rcx = addr (account a idx) := by rw [x262]
  erw [loc265] at d265
  have p265 := single ha h265 i265 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st265.symm
    (xs:=[rd (account a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i265,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc265)
  have h268 : Ready e a s268 268 := h265.move pc265 l265 df265 m265 .rax (by simp [sysvCalleeSaved])
    r265 (by rw [r265 _ (by decide)];exact h265.slot)
  have x265 : s268.regs.get .rax = addr (balance m a idx) := by exact d265.trans (readWord (s:=s265) (accountSpan he hi).fit (show u64At s265.mem.read (account a idx) = balance m a idx from by rw [b265];exact (read.read he (accountSpan he hi).toInput).trans rfl))
  have b268 : s268.mem.read = s.mem.read := by rw [m265];exact b265
  generalize st268 : step i268 s268 = s271
  obtain ⟨pc268,l268,df268,m268,cf268,zf268,r268⟩ := exec268 h268.live st268.symm
  have p268 := single ha h268 i268 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st268.symm (xs:=[]) rfl
  have h271 : Ready e a s271 271 := h268.store pc268 l268 df268 r268 (by unfold Frame;rw [m268];exact h268.frame) rfl
  have b271 : s271.mem.read = s.mem.read := by rw [m268];exact b268
  obtain ⟨s277,h277,p271,m271,r271⟩ := branch271 ha h271 (balance m a idx < sum.toNat) (by
      simp [Cc.eval,cf268];rw [x265,addrVal (show balance m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),r265 .rsi (by decide),r262 .rsi (by decide),r258 .rsi (by decide),r255 .rsi (by decide),r252 .rsi (by decide),r245 .rsi (by decide),grsi,addrVal (UInt64.toNat_lt _)])
  have b277 : s277.mem.read = s.mem.read := by rw [m271];exact b271
  exact ⟨_,
    h277,
    (((((((p245.join p252).join p255).join p258).join p262).join p265).join p268).join p271),
    b277,
    (by rw [r271, r268, r265 .rdi (by decide), r262 .rdi (by decide), r258 .rdi (by decide), r255 .rdi (by decide), r252 .rdi (by decide), r245 .rdi (by decide), grdi]),
    (by rw [r271, r268, r265 .rdx (by decide), r262 .rdx (by decide), r258 .rdx (by decide), r255 .rdx (by decide), r252 .rdx (by decide), r245 .rdx (by decide), grdx]),
    (by rw [r271, r268, r265 .r8 (by decide), r262 .r8 (by decide), r258 .r8 (by decide), r255 .r8 (by decide), r252 .r8 (by decide), r245 .r8 (by decide), gr8]),
    (by rw [r271, r268, r265 .r9 (by decide), r262 .r9 (by decide), r258 .r9 (by decide), r255 .r9 (by decide), r252 .r9 (by decide), r245 .r9 (by decide), gr9]),
    (by rw [r271, r268, r265 .r11 (by decide), r262 .r11 (by decide), r258 .r11 (by decide), r255 .r11 (by decide), r252 .r11 (by decide), r245 .r11 (by decide), gr11]),
    (by rw [r271, r268, r265 .rsi (by decide), r262 .rsi (by decide), r258 .rsi (by decide), r255 .rsi (by decide), r252 .rsi (by decide), r245 .rsi (by decide), grsi]),
    (by rw [r271, r268, x265])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
