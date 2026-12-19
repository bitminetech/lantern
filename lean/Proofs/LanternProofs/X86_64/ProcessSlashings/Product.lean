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
def productLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 335 i335,
    entry e 339 i339,
    entry e 343 i343,
    entry e 353 i353,
    entry e 356 i356,
    entry e 360 i360,
    entry e 363 i363,
    entry e 366 i366,
    entry e 369 i369]

def productData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a idx+80) 8]


theorem runProduct (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (record a idx+80) = (a.effective idx).toNat)
    (hi : idx < a.validators)
    (ok : safe a)
    (h : Ready e a s 335)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a)) :
    ∃ t, Ready e a t (if 2^64 ≤ product a idx then 432 else 371) ∧
      Segment e s t (productLog e a idx) (productData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) ∧
      t.regs.get .rax = addr (product a idx) ∧
      t.regs.get .rdx = addr (product a idx / 2^64) := by
  let s335 := s
  have h335 : Ready e a s335 335 := h
  have b335 : s335.mem.read = s.mem.read := rfl
  generalize st335 : step i335 s335 = s339
  obtain ⟨pc335,l335,df335,m335,d335,r335⟩ := exec335 h335.live st335.symm
  have loc335 : s335.regs.get .rsi + 80 = addr (record a idx+80) := by rw [grsi];apply plusAddr (y:=80);omega
  erw [loc335] at d335
  have p335 := single ha h335 i335 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st335.symm
    (xs:=[rd (record a idx+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i335,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc335)
  have h339 : Ready e a s339 339 := h335.move pc335 l335 df335 m335 .rax (by simp [sysvCalleeSaved])
    r335 (by rw [r335 _ (by decide)];exact h335.slot)
  have x335 : s339.regs.get .rax = addr ((a.effective idx).toNat) := by exact d335.trans (readWord (s:=s335) (itemSpan he hi (off:=80) (by decide) (by decide)).fit (show u64At s335.mem.read (record a idx+80) = (a.effective idx).toNat from by rw [b335];exact load))
  have b339 : s339.mem.read = s.mem.read := by rw [m335]
  generalize st339 : step i339 s339 = s343
  obtain ⟨pc339,l339,df339,m339,d339,r339⟩ := exec339 h339.live st339.symm
  have p339 := single ha h339 i339 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st339.symm (xs:=[]) rfl
  have h343 : Ready e a s343 343 := h339.move pc339 l339 df339 m339 .rax (by simp [sysvCalleeSaved])
    r339 (by rw [r339 _ (by decide)];exact h339.slot)
  have x339 : s343.regs.get .rax = addr ((a.effective idx).toNat / 512) := by rw [d339,x335];exact removeNine (a.effective idx).toNat_lt
  have b343 : s343.mem.read = s.mem.read := by rw [m339];exact b339
  generalize st343 : step i343 s343 = s353
  obtain ⟨pc343,l343,df343,m343,d343,r343⟩ := exec343 h343.live st343.symm
  have p343 := single ha h343 i343 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st343.symm (xs:=[]) rfl
  have h353 : Ready e a s353 353 := h343.move pc343 l343 df343 m343 .rdx (by simp [sysvCalleeSaved])
    r343 (by rw [r343 _ (by decide)];exact h343.slot)
  have x343 : s353.regs.get .rdx = addr (19342813113834067) := by exact d343
  have b353 : s353.mem.read = s.mem.read := by rw [m343];exact b343

  have step353 := step_mul_reg .rdx 3 s353 h353.live
  dsimp only at step353
  have shape353 : step (⟨.muldiv .mul .q (.reg .rdx),3⟩) s353 = step i353 s353 := rfl
  rw [shape353] at step353
  generalize st353 : step i353 s353 = s356 at step353
  obtain ⟨l353,m353,pc353,df353,d353,hi353,r353⟩ := step353
  have p353 := single ha h353 i353 rfl (by decide) (by decide) st353.symm (xs:=[]) rfl
  have h356 : Ready e a s356 356 := by
    refine ⟨?_,l353,(r353 .rsp (by decide) (by decide)).trans h353.slot,?_,df353.trans h353.df,?_⟩
    · rw [pc353,h353.pc,BitVec.add_assoc];rfl
    · intro g hg
      exact (r353 g (by intro e;subst g;contradiction) (by intro e;subst g;contradiction)).trans (h353.kept _ hg)
    · unfold Frame;rw [m353];exact h353.frame
  have x353 : s356.regs.get .rax = addr ((a.effective idx).toNat / 512 * 19342813113834067) := by
    rw [d353,r343 .rax (by decide),x339,x343,Value.mulPair,uval_q,uval_q,addrVal (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (a.effective idx).toNat_lt),addrVal (show 19342813113834067 < 2^64 by decide)]
    change BitVec.ofNat 64 (((a.effective idx).toNat / 512 * 19342813113834067) % 2^64) = _
    apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat]
  have high353 : s356.regs.get .rdx = addr (((a.effective idx).toNat / 512 * 19342813113834067) / 2^64) := by
    rw [hi353,r343 .rax (by decide),x339,x343,Value.mulPair,uval_q,uval_q,addrVal (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (a.effective idx).toNat_lt),addrVal (show 19342813113834067 < 2^64 by decide)]
    rfl
  have b356 : s356.mem.read = s.mem.read := by rw [m353];exact b353
  generalize st356 : step i356 s356 = s360
  obtain ⟨pc356,l356,df356,m356,d356,r356⟩ := exec356 h356.live st356.symm
  have p356 := single ha h356 i356 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st356.symm (xs:=[]) rfl
  have h360 : Ready e a s360 360 := h356.move pc356 l356 df356 m356 .rdx (by simp [sysvCalleeSaved])
    r356 (by rw [r356 _ (by decide)];exact h356.slot)
  have x356 : s360.regs.get .rdx = addr ((a.effective idx).toNat / 1000000000) := by rw [d356,high353];exact magicDiv (a.effective idx).toNat_lt
  have b360 : s360.mem.read = s.mem.read := by rw [m356];exact b356
  generalize st360 : step i360 s360 = s363
  obtain ⟨pc360,l360,df360,m360,d360,r360⟩ := exec360 h360.live st360.symm
  have p360 := single ha h360 i360 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st360.symm (xs:=[]) rfl
  have h363 : Ready e a s363 363 := h360.move pc360 l360 df360 m360 .rax (by simp [sysvCalleeSaved])
    r360 (by rw [r360 _ (by decide)];exact h360.slot)
  have x360 : s363.regs.get .rax = addr ((a.effective idx).toNat / 1000000000) := by rw [d360,x356]
  have b363 : s363.mem.read = s.mem.read := by rw [m360];exact b360

  have step363 := step_mul_reg .r10 3 s363 h363.live
  dsimp only at step363
  have shape363 : step (⟨.muldiv .mul .q (.reg .r10),3⟩) s363 = step i363 s363 := rfl
  rw [shape363] at step363
  generalize st363 : step i363 s363 = s366 at step363
  obtain ⟨l363,m363,pc363,df363,d363,hi363,r363⟩ := step363
  have p363 := single ha h363 i363 rfl (by decide) (by decide) st363.symm (xs:=[]) rfl
  have h366 : Ready e a s366 366 := by
    refine ⟨?_,l363,(r363 .rsp (by decide) (by decide)).trans h363.slot,?_,df363.trans h363.df,?_⟩
    · rw [pc363,h363.pc,BitVec.add_assoc];rfl
    · intro g hg
      exact (r363 g (by intro e;subst g;contradiction) (by intro e;subst g;contradiction)).trans (h363.kept _ hg)
    · unfold Frame;rw [m363];exact h363.frame
  have x363 : s366.regs.get .rax = addr (product a idx) := by
    rw [d363,x360,r360 .r10 (by decide),r356 .r10 (by decide),r353 .r10 (by decide) (by decide),r343 .r10 (by decide),r339 .r10 (by decide),r335 .r10 (by decide),gr10,Value.mulPair,uval_q,uval_q,addrVal (unitsLt a idx),addrVal (rateLt ok)]
    change BitVec.ofNat 64 ((product a idx) % 2^64) = _
    apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat]
  have high363 : s366.regs.get .rdx = addr ((product a idx) / 2^64) := by
    rw [hi363,x360,r360 .r10 (by decide),r356 .r10 (by decide),r353 .r10 (by decide) (by decide),r343 .r10 (by decide),r339 .r10 (by decide),r335 .r10 (by decide),gr10,Value.mulPair,uval_q,uval_q,addrVal (unitsLt a idx),addrVal (rateLt ok)]
    rfl
  have b366 : s366.mem.read = s.mem.read := by rw [m363];exact b363
  generalize st366 : step i366 s366 = s369
  obtain ⟨pc366,l366,df366,m366,zf366,r366⟩ := exec366 h366.live st366.symm
  have p366 := single ha h366 i366 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st366.symm (xs:=[]) rfl
  have h369 : Ready e a s369 369 := h366.store pc366 l366 df366 r366 (by unfold Frame;rw [m366];exact h366.frame) rfl
  have b369 : s369.mem.read = s.mem.read := by rw [m366];exact b366
  obtain ⟨s371,h371,p369,m369,r369⟩ := branch369 ha h369 (2^64 ≤ product a idx) (by
      simp only [Cc.eval,zf366];rw [high363];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact productHigh a ok idx)
  have b371 : s371.mem.read = s.mem.read := by rw [m369];exact b369
  exact ⟨_,
    h371,
    ((((((((p335.join p339).join p343).join p353).join p356).join p360).join p363).join p366).join p369),
    b371,
    (by rw [r369, r366, r363 .rcx (by decide) (by decide), r360 .rcx (by decide), r356 .rcx (by decide), r353 .rcx (by decide) (by decide), r343 .rcx (by decide), r339 .rcx (by decide), r335 .rcx (by decide), grcx]),
    (by rw [r369, r366, r363 .rsi (by decide) (by decide), r360 .rsi (by decide), r356 .rsi (by decide), r353 .rsi (by decide) (by decide), r343 .rsi (by decide), r339 .rsi (by decide), r335 .rsi (by decide), grsi]),
    (by rw [r369, r366, r363 .r8 (by decide) (by decide), r360 .r8 (by decide), r356 .r8 (by decide), r353 .r8 (by decide) (by decide), r343 .r8 (by decide), r339 .r8 (by decide), r335 .r8 (by decide), gr8]),
    (by rw [r369, r366, r363 .rdi (by decide) (by decide), r360 .rdi (by decide), r356 .rdi (by decide), r353 .rdi (by decide) (by decide), r343 .rdi (by decide), r339 .rdi (by decide), r335 .rdi (by decide), grdi]),
    (by rw [r369, r366, r363 .r9 (by decide) (by decide), r360 .r9 (by decide), r356 .r9 (by decide), r353 .r9 (by decide) (by decide), r343 .r9 (by decide), r339 .r9 (by decide), r335 .r9 (by decide), gr9]),
    (by rw [r369, r366, r363 .r10 (by decide) (by decide), r360 .r10 (by decide), r356 .r10 (by decide), r353 .r10 (by decide) (by decide), r343 .r10 (by decide), r339 .r10 (by decide), r335 .r10 (by decide), gr10]),
    (by rw [r369, r366, r363 .r11 (by decide) (by decide), r360 .r11 (by decide), r356 .r11 (by decide), r353 .r11 (by decide) (by decide), r343 .r11 (by decide), r339 .r11 (by decide), r335 .r11 (by decide), gr11]),
    (by rw [r369, r366, x363]),
    (by rw [r369,r366,high363] <;> rfl)⟩

end Lantern.Proofs.X86_64.ProcessSlashings
