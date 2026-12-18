import LanternProofs.X86_64.MerkleRoot.Scalar4
import LanternProofs.X86_64.MerkleRoot.Read

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem closePrefix (l r : List (Val × Instr))
    (hl : ∀ p ∈ l, isReturn p.2 = false ∧ isCall p.2 = false) (hr : closes 0 r = true) :
    closes 0 (l ++ r) = true := by
  induction l with
  | nil => exact hr
  | cons hd tl ih =>
    have hhd := hl hd (by simp)
    simp [closes, hhd.1, hhd.2]
    exact ih (fun p hp => hl p (by simp [hp]))


variable {l : Log} {xs : List DataAccess}

theorem Segment.close (h : Segment e s t l xs) {r : Log} (c : closes 0 r = true) :
    closes 0 (l++r) = true :=
  closePrefix l r (fun p hp => (h.flat p hp).symm) c

theorem Segment.silent (h : Segment e s t l xs) : calls e (obs s l) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [← eq]
  exact (h.flat p hp).1


def Keep (s t : Cpu) := ∀ g ∈ sysvCalleeSaved, t.regs.get g = s.regs.get g

theorem Keep.update (h : Keep s t) (d : GPR) (hd : d ∉ sysvCalleeSaved)
    (rest : ∀ g, g ≠ d → b.regs.get g = t.regs.get g) : Keep s b :=
  fun g hg => (rest g (by intro eq;subst g;contradiction)).trans (h g hg)

theorem Keep.trans (h : Keep s t) (k : Keep t b) : Keep s b :=
  fun g hg => (k g hg).trans (h g hg)

theorem flagZero (x : Nat) : addr x &&& 1#64 = 0 ↔ x%2 = 0 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_ofNat]
  change (x % 2^64) &&& 1 = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 1)]
  omega

theorem branch91 (ha : admitted e m a) (h : Ready e a s 91) (flag : Prop) [Decidable flag]
    (test : s.regs.get .rbp = 0 ↔ flag) :
    ∃ t, Ready e a t (if flag then 114 else 96) ∧
      Segment e s t [entry e 91 i91,entry e 94 i94] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  generalize st : step i91 s = b
  obtain ⟨pc,l,fp,df,mem,zf,regs⟩ := exec91 h.live st.symm
  have pre := single ha h i91 rfl (by decide) (by decide) st.symm (xs := []) rfl
  have g : Ready e a b 94 := h.store pc l fp df regs (by unfold Frame;rw [mem];exact h.frame) rfl
  have cond : Cc.eval .e b.flags = decide flag := by
    change b.flags.zf = decide flag
    rw [zf]
    exact Bool.eq_iff_iff.mpr ((beq_iff_eq).trans (test.trans (Iff.of_eq decide_eq_true_eq.symm)))
  have jump : b.rip + addr 2 + 18 = origin e + addr 114 := by rw [g.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : b.rip + addr 2 = origin e + addr 96 := by rw [g.pc,BitVec.add_assoc];rfl
  have can : canonical (b.rip + addr 2 + 18) = true := by
    rw [jump]
    exact ((initial ha).1.2 ⟨114,by decide⟩).1
  generalize ht : step i94 b = t
  have path := single ha g i94 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {b with rip := origin e + addr (if flag then 114 else 96)} := by
    rw [← ht,i94,step_jcc .e _ g.live (fun _ => can),cond]
    change b.setRip (if decide flag then b.rip + addr 2 + 18 else b.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [ok] <;> rfl
  refine ⟨t,?_,pre.join path,by rw [eq];exact mem,by rw [eq];exact regs⟩
  rw [eq]
  refine ⟨rfl,g.live,?_,g.fp,g.df,g.frame⟩
  split <;> exact g.slot

theorem branch99 (ha : admitted e m a) (h : Ready e a s 99) (flag : Prop) [Decidable flag]
    (test : s.regs.get .r12 &&& 1#64 = 0 ↔ flag) :
    ∃ t, Ready e a t (if flag then 114 else 108) ∧
      Segment e s t [entry e 99 i99,entry e 106 i106] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  generalize st : step i99 s = b
  obtain ⟨pc,l,fp,df,mem,zf,regs⟩ := exec99 h.live st.symm
  have pre := single ha h i99 rfl (by decide) (by decide) st.symm (xs := []) rfl
  have g : Ready e a b 106 := h.store pc l fp df regs (by unfold Frame;rw [mem];exact h.frame) rfl
  have cond : Cc.eval .e b.flags = decide flag := by
    change b.flags.zf = decide flag
    rw [zf]
    exact Bool.eq_iff_iff.mpr ((beq_iff_eq).trans (test.trans (Iff.of_eq decide_eq_true_eq.symm)))
  have jump : b.rip + addr 2 + 6 = origin e + addr 114 := by rw [g.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : b.rip + addr 2 = origin e + addr 108 := by rw [g.pc,BitVec.add_assoc];rfl
  have can : canonical (b.rip + addr 2 + 6) = true := by
    rw [jump]
    exact ((initial ha).1.2 ⟨114,by decide⟩).1
  generalize ht : step i106 b = t
  have path := single ha g i106 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {b with rip := origin e + addr (if flag then 114 else 108)} := by
    rw [← ht,i106,step_jcc .e _ g.live (fun _ => can),cond]
    change b.setRip (if decide flag then b.rip + addr 2 + 6 else b.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [ok] <;> rfl
  refine ⟨t,?_,pre.join path,by rw [eq];exact mem,by rw [eq];exact regs⟩
  rw [eq]
  refine ⟨rfl,g.live,?_,g.fp,g.df,g.frame⟩
  split <;> exact g.slot

theorem branch229 (ha : admitted e m a) (h : Ready e a s 229) (flag : Prop) [Decidable flag]
    (test : s.regs.get .rbp = 0 ↔ flag) :
    ∃ t, Ready e a t (if flag then 253 else 234) ∧
      Segment e s t [entry e 229 i229,entry e 232 i232] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  generalize st : step i229 s = b
  obtain ⟨pc,l,fp,df,mem,zf,regs⟩ := exec229 h.live st.symm
  have pre := single ha h i229 rfl (by decide) (by decide) st.symm (xs := []) rfl
  have g : Ready e a b 232 := h.store pc l fp df regs (by unfold Frame;rw [mem];exact h.frame) rfl
  have cond : Cc.eval .e b.flags = decide flag := by
    change b.flags.zf = decide flag
    rw [zf]
    exact Bool.eq_iff_iff.mpr ((beq_iff_eq).trans (test.trans (Iff.of_eq decide_eq_true_eq.symm)))
  have jump : b.rip + addr 2 + 19 = origin e + addr 253 := by rw [g.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : b.rip + addr 2 = origin e + addr 234 := by rw [g.pc,BitVec.add_assoc];rfl
  have can : canonical (b.rip + addr 2 + 19) = true := by
    rw [jump]
    exact ((initial ha).1.2 ⟨253,by decide⟩).1
  generalize ht : step i232 b = t
  have path := single ha g i232 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {b with rip := origin e + addr (if flag then 253 else 234)} := by
    rw [← ht,i232,step_jcc .e _ g.live (fun _ => can),cond]
    change b.setRip (if decide flag then b.rip + addr 2 + 19 else b.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [ok] <;> rfl
  refine ⟨t,?_,pre.join path,by rw [eq];exact mem,by rw [eq];exact regs⟩
  rw [eq]
  refine ⟨rfl,g.live,?_,g.fp,g.df,g.frame⟩
  split <;> exact g.slot

end Lantern.X86_64.MerkleRoot
