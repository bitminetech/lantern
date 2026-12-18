import LanternProofs.X86_64.ConsolidationUpdate.Read
import LanternProofs.X86_64.ConsolidationUpdate.Scalar3

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


theorem val {n : Nat} (h : n < 2^64) : (addr n).toNat = n := Nat.mod_eq_of_lt h

theorem lessEq (u v : Val) : (decide (u.toNat < v.toNat) || (u - v == 0)) = true ↔
    u.toNat ≤ v.toNat := by
  rw [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  bv_omega

theorem chooseEpoch (y : ChurnQueue.Input) :
    (if decide (y.earliest < y.first) then addr y.first else addr y.earliest) = addr y.epoch := by
  unfold ChurnQueue.Input.epoch
  simp only [decide_eq_true_eq]
  split <;> apply congrArg addr <;> omega

theorem chooseAmount (y : ChurnQueue.Input) :
    (if decide (y.earliest < y.first) then addr y.rate else addr y.left) = addr y.available := by
  unfold ChurnQueue.Input.available ChurnQueue.Input.epoch
  simp only [decide_eq_true_eq]
  by_cases z : y.earliest < y.first
  · rw [ite_eq_left z,ite_eq_left (by omega)]
  · rw [ite_eq_right z,ite_eq_right (by omega)]

def selectLog (e : Env) := [entry e 106 i106, entry e 109 i109, entry e 113 i113, entry e 117 i117, entry e 120 i120]

theorem selectQueue (ha : admitted e m a) (hb : (x m a).Bounded) (h : Data e m a s 106)
    (first : s.regs.get .rsi = addr (x m a).first) (earliest : s.regs.get .rax = addr (x m a).earliest)
    (left : s.regs.get .rcx = addr (x m a).left) :
    ∃ t, Segment e s t (selectLog e) [] ∧
      Data e m a t (if (x m a).amount ≤ (x m a).available then 162 else 122) ∧
      t.regs.get .rsi = addr (x m a).epoch ∧ t.regs.get .rcx = addr (x m a).available := by
  let s106 := s
  have h106 : Ready e a s106 106 := h.ready
  generalize st106 : step i106 s106 = s109
  obtain ⟨pc106,l106,df106,m106,cf106,r106⟩ := exec106 h106.live st106.symm
  have p106 := single ha h106 i106 rfl (by decide) (by decide) st106.symm (xs:=[]) rfl
  have h109 : Ready e a s109 109 := h106.store pc106 l106 df106 r106 (by unfold Frame;rw [m106];exact h106.frame) rfl
  generalize st109 : step i109 s109 = s113
  obtain ⟨pc109,l109,df109,m109,cf109,x109,r109⟩ := exec109 h109.live st109.symm
  have p109 := single ha h109 i109 rfl (by decide) (by decide) st109.symm (xs:=[]) rfl
  have h113 : Ready e a s113 113 := h109.move pc109 l109 df109 m109 .rsi (by simp [sysvCalleeSaved]) r109 (by rw [r109 _ (by decide)];exact h109.slot)
  generalize st113 : step i113 s113 = s117
  obtain ⟨pc113,l113,df113,m113,cf113,x113,r113⟩ := exec113 h113.live st113.symm
  have p113 := single ha h113 i113 rfl (by decide) (by decide) st113.symm (xs:=[]) rfl
  have h117 : Ready e a s117 117 := h113.move pc113 l113 df113 m113 .rcx (by simp [sysvCalleeSaved]) r113 (by rw [r113 _ (by decide)];exact h113.slot)
  generalize st117 : step i117 s117 = s120
  obtain ⟨pc117,l117,df117,m117,cf117,zf117,r117⟩ := exec117 h117.live st117.symm
  have p117 := single ha h117 i117 rfl (by decide) (by decide) st117.symm (xs:=[]) rfl
  have h120 : Ready e a s120 120 := h117.store pc117 l117 df117 r117 (by unfold Frame;rw [m117];exact h117.frame) rfl

  have cf : s109.flags.cf = decide ((x m a).earliest < (x m a).first) := by
    rw [cf106,earliest,first,val hb.earliest,val hb.first]
  have ep : s113.regs.get .rsi = addr (x m a).epoch := by
    rw [x109,cf,r106,earliest,first]
    exact chooseEpoch _
  have av : s117.regs.get .rcx = addr (x m a).available := by
    rw [x113,cf109,cf,r109 .rdi (by decide),r109 .rcx (by decide),r106,h.limit,left]
    exact chooseAmount _
  obtain ⟨t,ht,p120,m120,r120⟩ := branch120 ha h120 ((x m a).amount ≤ (x m a).available) (by
    change (s120.flags.cf || s120.flags.zf) = true ↔ _
    rw [cf117,zf117,lessEq,av,r113 .r11 (by decide),r109 .r11 (by decide),r106,h.amount,
      val hb.amount,val ((x m a).availableLt hb)])
  exact ⟨t,((((p106.join p109).join p113).join p117).join p120),⟨⟨ht,by rw [m120,m117,m113,m109,m106];exact h.original,by rw [r120,r117,r113 .r9 (by decide),r109 .r9 (by decide),r106,h.verdict]⟩,by rw [m120,m117,m113,m109,m106];exact h.out,by rw [r120,r117,r113 .r8 (by decide),r109 .r8 (by decide),r106,h.state],by rw [r120,r117,r113 .r11 (by decide),r109 .r11 (by decide),r106,h.amount],by rw [r120,r117,r113 .rdi (by decide),r109 .rdi (by decide),r106,h.limit]⟩,by rw [r120,r117,r113 .rsi (by decide),ep],by rw [r120,r117,av]⟩

def zeroLog (e : Env) := [entry e 122 i122, entry e 125 i125]
theorem zeroCheck (ha : admitted e m a) (hb : (x m a).Bounded) (h : Data e m a s 122)
    (ep : s.regs.get .rsi = addr (x m a).epoch) (av : s.regs.get .rcx = addr (x m a).available) :
    ∃ t, Segment e s t (zeroLog e) [] ∧
      Data e m a t (if (x m a).rate = 0 then 196 else 127) ∧
      t.regs.get .rsi = addr (x m a).epoch ∧ t.regs.get .rcx = addr (x m a).available := by
  let s122 := s
  have h122 : Ready e a s122 122 := h.ready
  generalize st122 : step i122 s122 = s125
  obtain ⟨pc122,l122,df122,m122,zf122,r122⟩ := exec122 h122.live st122.symm
  have p122 := single ha h122 i122 rfl (by decide) (by decide) st122.symm (xs:=[]) rfl
  have h125 : Ready e a s125 125 := h122.store pc122 l122 df122 r122 (by unfold Frame;rw [m122];exact h122.frame) rfl

  obtain ⟨t,ht,p125,m125,r125⟩ := branch125 ha h125 ((x m a).rate = 0) (by
    change s125.flags.zf = true ↔ _
    rw [zf122,beq_iff_eq,h.limit,← BitVec.toNat_inj,val hb.rate];rfl)
  exact ⟨t,p122.join p125,⟨⟨ht,by rw [m125,m122];exact h.original,by rw [r125,r122,h.verdict]⟩,by rw [m125,m122];exact h.out,by rw [r125,r122,h.state],by rw [r125,r122,h.amount],by rw [r125,r122,h.limit]⟩,by rw [r125,r122,ep],by rw [r125,r122,av]⟩

end Lantern.Proofs.X86_64.ConsolidationUpdate
