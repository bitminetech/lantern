import LanternProofs.X86_64.ConsolidationUpdate.More
import LanternProofs.X86_64.ConsolidationUpdate.Scalar5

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


open ChurnQueue (Input)
def prodLog (e : Env) := [entry e 149 i149, entry e 152 i152, entry e 155 i155]
theorem product (ha : admitted e m a) (hb : (x m a).Bounded) (h : Data e m a s 149)
    (gt : (x m a).available < (x m a).amount) (hi : s.regs.get .rax = addr (x m a).more)
    (ep : s.regs.get .rsi = addr (x m a).advanced) (av : s.regs.get .rcx = addr (x m a).available) :
    ∃ t, Segment e s t (prodLog e) [] ∧
      Data e m a t (if ¬(x m a).product < 2^64 then 196 else 157) ∧
      t.regs.get .rsi = addr (x m a).advanced ∧ t.regs.get .rcx = addr (x m a).available ∧
      ((x m a).product < 2^64 → t.regs.get .rax = addr (x m a).product) := by
  let s149 := s
  have h149 : Ready e a s149 149 := h.ready

  have mul := step_mul_reg .rdi 3 s149 h149.live
  dsimp only at mul
  generalize st149 : step i149 s149 = s152 at mul
  obtain ⟨l149,m149,pc149,df149,x149,y149,r149⟩ := mul
  have p149 := single ha h149 i149 rfl (by decide) (by decide) st149.symm (xs:=[]) rfl
  have h152 : Ready e a s152 152 := h149.pair pc149 l149 df149 m149 r149 rfl
  generalize st152 : step i152 s152 = s155
  obtain ⟨pc152,l152,df152,m152,zf152,r152⟩ := exec152 h152.live st152.symm
  have p152 := single ha h152 i152 rfl (by decide) (by decide) st152.symm (xs:=[]) rfl
  have h155 : Ready e a s155 155 := h152.store pc152 l152 df152 r152 (by unfold Frame;rw [m152];exact h152.frame) rfl

  have eq : (s149.regs.get .rax).toNat * (s149.regs.get .rdi).toNat = (x m a).product := by
    rw [hi,h.limit,val (Input.moreLt hb gt),val hb.rate];rfl
  obtain ⟨t,ht,p155,m155,r155⟩ := branch155 ha h155 (¬(x m a).product < 2^64) (by
    change (!s155.flags.zf) = true ↔ _
    rw [zf152,y149,show (0 : Val) = 0#64 from rfl,mulPair_hi_zero_iff,eq,Bool.not_eq_true',decide_eq_false_iff_not])
  refine ⟨t,((p149.join p152).join p155),⟨⟨ht,by rw [m155,m152,m149];exact h.original,by rw [r155,r152,r149 .r9 (by decide) (by decide),h.verdict]⟩,by rw [m155,m152,m149];exact h.out,by rw [r155,r152,r149 .r8 (by decide) (by decide),h.state],by rw [r155,r152,r149 .r11 (by decide) (by decide),h.amount],by rw [r155,r152,r149 .rdi (by decide) (by decide),h.limit]⟩,by rw [r155,r152,r149 .rsi (by decide) (by decide),ep],
    by rw [r155,r152,r149 .rcx (by decide) (by decide),av],fun fit => ?_⟩
  rw [r155,r152,x149,mulPair_fst_toNat _ _ (eq.symm ▸ fit),eq]

def addLog (e : Env) := [entry e 157 i157, entry e 160 i160]
theorem addAmount (ha : admitted e m a) (hb : (x m a).Bounded) (h : Data e m a s 157)
    (fit : (x m a).product < 2^64) (hi : s.regs.get .rax = addr (x m a).product)
    (ep : s.regs.get .rsi = addr (x m a).advanced) (av : s.regs.get .rcx = addr (x m a).available) :
    ∃ t, Segment e s t (addLog e) [] ∧
      Data e m a t (if 2^64 ≤ (x m a).enough then 196 else 162) ∧
      t.regs.get .rsi = addr (x m a).advanced ∧ t.regs.get .rcx = addr (x m a).enough := by
  let s157 := s
  have h157 : Ready e a s157 157 := h.ready
  generalize st157 : step i157 s157 = s160
  obtain ⟨pc157,l157,df157,m157,cf157,x157,r157⟩ := exec157 h157.live st157.symm
  have p157 := single ha h157 i157 rfl (by decide) (by decide) st157.symm (xs:=[]) rfl
  have h160 : Ready e a s160 160 := h157.move pc157 l157 df157 m157 .rcx (by simp [sysvCalleeSaved]) r157 (by rw [r157 _ (by decide)];exact h157.slot)

  obtain ⟨t,ht,p160,m160,r160⟩ := branch160 ha h160 (2^64 ≤ (x m a).enough) (by
    change s160.flags.cf = true ↔ _
    rw [cf157,av,hi,val (Input.availableLt hb),val fit,decide_eq_true_eq];rfl)
  exact ⟨t,p157.join p160,⟨⟨ht,by rw [m160,m157];exact h.original,by rw [r160,r157 .r9 (by decide),h.verdict]⟩,by rw [m160,m157];exact h.out,by rw [r160,r157 .r8 (by decide),h.state],by rw [r160,r157 .r11 (by decide),h.amount],by rw [r160,r157 .rdi (by decide),h.limit]⟩,by rw [r160,r157 .rsi (by decide),ep],
    by rw [r160,x157,av,hi];exact (BitVec.ofNat_add _ _).symm⟩

def subLog (e : Env) := [entry e 162 i162]
theorem subtract (ha : admitted e m a) (h : Data e m a s 162)
    (av : s.regs.get .rcx = addr n) (le : (x m a).amount ≤ n) :
    ∃ t, Segment e s t (subLog e) [] ∧ Data e m a t 165 ∧
      t.regs.get .rsi = s.regs.get .rsi ∧ t.regs.get .rcx = addr (n - (x m a).amount) := by
  let s162 := s
  have h162 : Ready e a s162 162 := h.ready
  generalize st162 : step i162 s162 = s165
  obtain ⟨pc162,l162,df162,m162,x162,r162⟩ := exec162 h162.live st162.symm
  have p162 := single ha h162 i162 rfl (by decide) (by decide) st162.symm (xs:=[]) rfl
  have h165 : Ready e a s165 165 := h162.move pc162 l162 df162 m162 .rcx (by simp [sysvCalleeSaved]) r162 (by rw [r162 _ (by decide)];exact h162.slot)

  exact ⟨s165,p162,⟨⟨h165,by rw [m162];exact h.original,by rw [r162 .r9 (by decide),h.verdict]⟩,by rw [m162];exact h.out,by rw [r162 .r8 (by decide),h.state],by rw [r162 .r11 (by decide),h.amount],by rw [r162 .rdi (by decide),h.limit]⟩,r162 .rsi (by decide),by rw [x162,av,h.amount,addrDiff le]⟩

end Lantern.Proofs.X86_64.ConsolidationUpdate
