import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}


private theorem lowBits {x : Nat} (hx : x < 256) :
    Value.trunc .d (addr x) = addr x := by
  apply BitVec.eq_of_toNat_eq
  change (addr x &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and,show (4294967295#64).toNat = 2^32-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod,addrVal (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem shiftBits {x k : Nat} (hx : x < 256) (hk : k < 8) :
    Value.trunc .d (Value.trunc .d (addr x) >>> (addr k).toNat) = addr (x >>> k) := by
  have hs : x >>> k < 256 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) hx
  have eq : (addr k).toNat = ((addr k).setWidth 6).toNat := by
    rw [BitVec.toNat_setWidth,addrVal (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [lowBits hx,eq,bitShift hx hk,lowBits hs]

private theorem maskBits {x : Nat} (hx : x < 256) :
    Value.trunc .d (Value.trunc .d (addr x) &&& 1) = addr (x &&& 1) := by
  rw [lowBits hx,maskEq,lowBits (by rw [Nat.and_one_is_mod];omega)]

def flagLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 158 i158,
    entry e 161 i161,
    entry e 163 i163,
    entry e 166 i166,
    entry e 169 i169]

def flagData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (atFlag a idx) 1]


theorem runFlag (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read)
    (hi : idx < a.validators)
    (h : Ready e a s 158)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (atFlag a idx))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (j)) :
    ∃ t, Ready e a t (if ¬ ((flags m a idx >>> a.bit) &&& 1) = 1 then 189 else 171) ∧
      Segment e s t (flagLog e a idx) (flagData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (atFlag a idx) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (j) := by
  let s158 := s
  have h158 : Ready e a s158 158 := h
  have b158 : s158.mem.read = s.mem.read := rfl
  generalize st158 : step i158 s158 = s161
  obtain ⟨pc158,l158,df158,m158,d158,r158⟩ := exec158 h158.live st158.symm
  have loc158 : s158.regs.get .rsi = addr (atFlag a idx) := by rw [grsi]
  erw [loc158] at d158
  have p158 := single ha h158 i158 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st158.symm
    (xs:=[rd (atFlag a idx) 1]) (by simp [accessOf,dataAccesses,operandAccess,i158,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc158)
  have h161 : Ready e a s161 161 := h158.move pc158 l158 df158 m158 .rax (by simp [sysvCalleeSaved])
    r158 (by rw [r158 _ (by decide)];exact h158.slot)
  have x158 : s161.regs.get .rax = addr (flags m a idx) := by exact d158.trans (readFlag (s:=s158) (flagSpan he hi).fit (show readLE s158.mem.read (atFlag a idx) 1 = flags m a idx from by rw [b158];exact (read.read he (flagSpan he hi)).trans (byteEq _ _)))
  have b161 : s161.mem.read = s.mem.read := by rw [m158]
  have step161 := exec161 s161 h161.live (by rw [r158 .rcx (by decide),grcx,addrVal (show a.bit < 2^64 by have := he.bitLt;omega)];exact he.bitLt)
  dsimp only at step161
  generalize st161 : step i161 s161 = s163 at step161
  obtain ⟨l161,m161,pc161,df161,d161,r161⟩ := step161
  have p161 := single ha h161 i161 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st161.symm (xs:=[]) rfl
  have h163 : Ready e a s163 163 := h161.move pc161 l161 df161 m161 .rax (by simp [sysvCalleeSaved])
    r161 (by rw [r161 _ (by decide)];exact h161.slot)
  have x161 : s163.regs.get .rax = addr (flags m a idx >>> a.bit) := by rw [d161,x158,r158 .rcx (by decide),grcx];exact shiftBits (byteAt m (atFlag a idx)).toBitVec.isLt he.bitLt
  have b163 : s163.mem.read = s.mem.read := by rw [m161];exact b161
  have step163 := exec163 s163 h163.live
  dsimp only at step163
  generalize st163 : step i163 s163 = s166 at step163
  obtain ⟨l163,m163,pc163,df163,d163,r163⟩ := step163
  have p163 := single ha h163 i163 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st163.symm (xs:=[]) rfl
  have h166 : Ready e a s166 166 := h163.move pc163 l163 df163 m163 .rax (by simp [sysvCalleeSaved])
    r163 (by rw [r163 _ (by decide)];exact h163.slot)
  have x163 : s166.regs.get .rax = addr ((flags m a idx >>> a.bit) &&& 1) := by rw [d163,x161];exact maskBits (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (byteAt m (atFlag a idx)).toBitVec.isLt)
  have b166 : s166.mem.read = s.mem.read := by rw [m163];exact b163
  generalize st166 : step i166 s166 = s169
  obtain ⟨pc166,l166,df166,m166,zf166,r166⟩ := exec166 h166.live st166.symm
  have p166 := single ha h166 i166 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st166.symm (xs:=[]) rfl
  have h169 : Ready e a s169 169 := h166.store pc166 l166 df166 r166 (by unfold Frame;rw [m166];exact h166.frame) rfl
  have b169 : s169.mem.read = s.mem.read := by rw [m166];exact b166
  obtain ⟨s171,h171,p169,m169,r169⟩ := branch169 ha h169 (¬ ((flags m a idx >>> a.bit) &&& 1) = 1) (by
      simp only [Cc.eval,zf166];rw [x163];rw [beq_iff_eq];exact maskZero)
  have b171 : s171.mem.read = s.mem.read := by rw [m169];exact b169
  exact ⟨_,
    h171,
    ((((p158.join p161).join p163).join p166).join p169),
    b171,
    (by rw [r169, r166, r163 .rdi (by decide), r161 .rdi (by decide), r158 .rdi (by decide), grdi]),
    (by rw [r169, r166, r163 .rsi (by decide), r161 .rsi (by decide), r158 .rsi (by decide), grsi]),
    (by rw [r169, r166, r163 .rdx (by decide), r161 .rdx (by decide), r158 .rdx (by decide), grdx]),
    (by rw [r169, r166, r163 .rcx (by decide), r161 .rcx (by decide), r158 .rcx (by decide), grcx]),
    (by rw [r169, r166, r163 .r8 (by decide), r161 .r8 (by decide), r158 .r8 (by decide), gr8]),
    (by rw [r169, r166, r163 .r9 (by decide), r161 .r9 (by decide), r158 .r9 (by decide), gr9]),
    (by rw [r169, r166, r163 .r10 (by decide), r161 .r10 (by decide), r158 .r10 (by decide), gr10]),
    (by rw [r169, r166, r163 .r11 (by decide), r161 .r11 (by decide), r158 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
