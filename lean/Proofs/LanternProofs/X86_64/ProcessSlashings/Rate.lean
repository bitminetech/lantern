import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.X86_64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def rateLog (e : Env) (_a : Args) : Log := [
    entry e 232 i232,
    entry e 235 i235,
    entry e 241 i241,
    entry e 243 i243,
    entry e 246 i246,
    entry e 249 i249,
    entry e 252 i252,
    entry e 254 i254,
    entry e 257 i257,
    entry e 260 i260]

def rateData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runRate (ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (_later : modern a.fork = true)
    (h : Ready e a s 232)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (gr10 : s.regs.get .r10 = addr (adjusted a)) :
    ∃ t, Ready e a t 263 ∧
      Segment e s t (rateLog e a) (rateData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (adjusted a / (stake a / 1000000000)) ∧
      t.regs.get .r11 = addr (0) := by
  let s232 := s
  have h232 : Ready e a s232 232 := h
  have b232 : s232.mem.read = s.mem.read := rfl
  generalize st232 : step i232 s232 = s235
  obtain ⟨pc232,l232,df232,m232,d232,r232⟩ := exec232 h232.live st232.symm
  have p232 := single ha h232 i232 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st232.symm (xs:=[]) rfl
  have h235 : Ready e a s235 235 := h232.move pc232 l232 df232 m232 .rax (by simp [sysvCalleeSaved])
    r232 (by rw [r232 _ (by decide)];exact h232.slot)
  have x232 : s235.regs.get .rax = addr (stake a) := by rw [d232,gr11]
  have b235 : s235.mem.read = s.mem.read := by rw [m232]
  generalize st235 : step i235 s235 = s241
  obtain ⟨pc235,l235,df235,m235,d235,r235⟩ := exec235 h235.live st235.symm
  have p235 := single ha h235 i235 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st235.symm (xs:=[]) rfl
  have h241 : Ready e a s241 241 := h235.move pc235 l235 df235 m235 .r8 (by simp [sysvCalleeSaved])
    r235 (by rw [r235 _ (by decide)];exact h235.slot)
  have x235 : s241.regs.get .r8 = addr (1000000000) := by rw [d235];rfl
  have b241 : s241.mem.read = s.mem.read := by rw [m235];exact b235
  generalize st241 : step i241 s241 = s243
  obtain ⟨pc241,l241,df241,m241,d241,r241⟩ := exec241 h241.live st241.symm
  have p241 := single ha h241 i241 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st241.symm (xs:=[]) rfl
  have h243 : Ready e a s243 243 := h241.move pc241 l241 df241 m241 .rdx (by simp [sysvCalleeSaved])
    r241 (by rw [r241 _ (by decide)];exact h241.slot)
  have x241 : s243.regs.get .rdx = addr (0) := by exact d241
  have b243 : s243.mem.read = s.mem.read := by rw [m241];exact b241

  have step243 := exec243 s243 h243.live (by rw [x241]) (by rw [r241 .r8 (by decide),x235,Ne,addrZero (show 1000000000 < 2^64 by decide)];exact (by decide : (1000000000:Nat) ≠ 0))
  dsimp only at step243
  generalize st243 : step i243 s243 = s246 at step243
  obtain ⟨l243,m243,pc243,df243,d243,r243⟩ := step243
  have p243 := single ha h243 i243 rfl (by decide) (by decide) st243.symm (xs:=[]) rfl
  have h246 : Ready e a s246 246 := by
    refine ⟨?_,l243,(r243 .rsp (by decide) (by decide)).trans h243.slot,?_,df243.trans h243.df,?_⟩
    · rw [pc243,h243.pc,BitVec.add_assoc];rfl
    · intro g hg
      exact (r243 g (by intro e;subst g;contradiction) (by intro e;subst g;contradiction)).trans (h243.kept _ hg)
    · unfold Frame;rw [m243];exact h243.frame
  have x243 : s246.regs.get .rax = addr (stake a / 1000000000) := by
    rw [d243,r241 .rax (by decide),r235 .rax (by decide),x232,r241 .r8 (by decide),x235,addrVal (stakeLt ok),addrVal (show 1000000000 < 2^64 by decide)]
  have b246 : s246.mem.read = s.mem.read := by rw [m243];exact b243
  generalize st246 : step i246 s246 = s249
  obtain ⟨pc246,l246,df246,m246,d246,r246⟩ := exec246 h246.live st246.symm
  have p246 := single ha h246 i246 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st246.symm (xs:=[]) rfl
  have h249 : Ready e a s249 249 := h246.move pc246 l246 df246 m246 .r8 (by simp [sysvCalleeSaved])
    r246 (by rw [r246 _ (by decide)];exact h246.slot)
  have x246 : s249.regs.get .r8 = addr (stake a / 1000000000) := by rw [d246,x243]
  have b249 : s249.mem.read = s.mem.read := by rw [m246];exact b246
  generalize st249 : step i249 s249 = s252
  obtain ⟨pc249,l249,df249,m249,d249,r249⟩ := exec249 h249.live st249.symm
  have p249 := single ha h249 i249 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st249.symm (xs:=[]) rfl
  have h252 : Ready e a s252 252 := h249.move pc249 l249 df249 m249 .rax (by simp [sysvCalleeSaved])
    r249 (by rw [r249 _ (by decide)];exact h249.slot)
  have x249 : s252.regs.get .rax = addr (adjusted a) := by rw [d249,r246 .r10 (by decide),r243 .r10 (by decide) (by decide),r241 .r10 (by decide),r235 .r10 (by decide),r232 .r10 (by decide),gr10]
  have b252 : s252.mem.read = s.mem.read := by rw [m249];exact b249
  generalize st252 : step i252 s252 = s254
  obtain ⟨pc252,l252,df252,m252,d252,r252⟩ := exec252 h252.live st252.symm
  have p252 := single ha h252 i252 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st252.symm (xs:=[]) rfl
  have h254 : Ready e a s254 254 := h252.move pc252 l252 df252 m252 .rdx (by simp [sysvCalleeSaved])
    r252 (by rw [r252 _ (by decide)];exact h252.slot)
  have x252 : s254.regs.get .rdx = addr (0) := by exact d252
  have b254 : s254.mem.read = s.mem.read := by rw [m252];exact b252

  have step254 := exec254 s254 h254.live (by rw [x252]) (by rw [r252 .r8 (by decide),r249 .r8 (by decide),x246,Ne,addrZero (divUnitLt ok)];exact (divUnitNz a))
  dsimp only at step254
  generalize st254 : step i254 s254 = s257 at step254
  obtain ⟨l254,m254,pc254,df254,d254,r254⟩ := step254
  have p254 := single ha h254 i254 rfl (by decide) (by decide) st254.symm (xs:=[]) rfl
  have h257 : Ready e a s257 257 := by
    refine ⟨?_,l254,(r254 .rsp (by decide) (by decide)).trans h254.slot,?_,df254.trans h254.df,?_⟩
    · rw [pc254,h254.pc,BitVec.add_assoc];rfl
    · intro g hg
      exact (r254 g (by intro e;subst g;contradiction) (by intro e;subst g;contradiction)).trans (h254.kept _ hg)
    · unfold Frame;rw [m254];exact h254.frame
  have x254 : s257.regs.get .rax = addr (adjusted a / (stake a / 1000000000)) := by
    rw [d254,r252 .rax (by decide),x249,r252 .r8 (by decide),r249 .r8 (by decide),x246,addrVal (capLt ok),addrVal (divUnitLt ok)]
  have b257 : s257.mem.read = s.mem.read := by rw [m254];exact b254
  generalize st257 : step i257 s257 = s260
  obtain ⟨pc257,l257,df257,m257,d257,r257⟩ := exec257 h257.live st257.symm
  have p257 := single ha h257 i257 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st257.symm (xs:=[]) rfl
  have h260 : Ready e a s260 260 := h257.move pc257 l257 df257 m257 .r10 (by simp [sysvCalleeSaved])
    r257 (by rw [r257 _ (by decide)];exact h257.slot)
  have x257 : s260.regs.get .r10 = addr (adjusted a / (stake a / 1000000000)) := by rw [d257,x254]
  have b260 : s260.mem.read = s.mem.read := by rw [m257];exact b257
  generalize st260 : step i260 s260 = s263
  obtain ⟨pc260,l260,df260,m260,d260,r260⟩ := exec260 h260.live st260.symm
  have p260 := single ha h260 i260 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st260.symm (xs:=[]) rfl
  have h263 : Ready e a s263 263 := h260.move pc260 l260 df260 m260 .r11 (by simp [sysvCalleeSaved])
    r260 (by rw [r260 _ (by decide)];exact h260.slot)
  have x260 : s263.regs.get .r11 = addr (0) := by exact d260
  have b263 : s263.mem.read = s.mem.read := by rw [m260];exact b260
  exact ⟨_,
    h263,
    (((((((((p232.join p235).join p241).join p243).join p246).join p249).join p252).join p254).join p257).join p260),
    b263,
    (by rw [r260 .rdi (by decide), r257 .rdi (by decide), r254 .rdi (by decide) (by decide), r252 .rdi (by decide), r249 .rdi (by decide), r246 .rdi (by decide), r243 .rdi (by decide) (by decide), r241 .rdi (by decide), r235 .rdi (by decide), r232 .rdi (by decide), grdi]),
    (by rw [r260 .rcx (by decide), r257 .rcx (by decide), r254 .rcx (by decide) (by decide), r252 .rcx (by decide), r249 .rcx (by decide), r246 .rcx (by decide), r243 .rcx (by decide) (by decide), r241 .rcx (by decide), r235 .rcx (by decide), r232 .rcx (by decide), grcx]),
    (by rw [r260 .r10 (by decide), x257]),
    x260⟩

end Lantern.Proofs.X86_64.ProcessSlashings
