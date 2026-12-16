import LanternProofs.X86_64.NodeDbEnvelope.Ops

namespace Lantern.X86_64.NodeDbEnvelope

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t : Cpu} {i : Nat}


theorem minusNat (x y : Nat) (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq := congrArg addr (Nat.sub_add_cancel h)
  unfold addr at eq
  rw [BitVec.ofNat_add] at eq
  exact (congrArg (fun z => z - addr y) eq.symm).trans (BitVec.add_sub_cancel _ _)

def tagLog (e : Env) (_a : Args) :=
  (e.base+55,i55) :: (e.base+59,i59) :: (e.base+63,i63) :: (e.base+67,i67) :: (e.base+70,i70) :: (e.base+76,i76) :: (e.base+80,i80) :: endLog e

theorem shrr8 {j : Nat} (h : At e s j e.cpu.mem) (b : BitVec 8) (n : Nat)
    (cnt : Flags.shiftCount .q b = n) (pos : n ≠ 0) (ht : t = step (shift .shr .r8 b) s) :
    At e t (j+4) e.cpu.mem ∧ t.regs.get .r8 = s.regs.get .r8 >>> n ∧
      ∀ z, z ≠ .r8 → t.regs.get z = s.regs.get z := by
  rw [ht,shrStep s .r8 b n h.live cnt pos]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro z hz
    cases z <;> simp at hz <;> rfl
  · intro z hz
    cases z <;> simp at hz <;> rfl

theorem shlr8 {j : Nat} (h : At e s j e.cpu.mem) (b : BitVec 8) (n : Nat)
    (cnt : Flags.shiftCount .q b = n) (pos : n ≠ 0) (ht : t = step (shift .shl .r8 b) s) :
    At e t (j+4) e.cpu.mem ∧ t.regs.get .r8 = s.regs.get .r8 <<< n ∧
      ∀ z, z ≠ .r8 → t.regs.get z = s.regs.get z := by
  rw [ht,shlStep s .r8 b n h.live cnt pos]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro z hz
    cases z <;> simp at hz <;> rfl
  · intro z hz
    cases z <;> simp at hz <;> rfl

theorem shlr9 {j : Nat} (h : At e s j e.cpu.mem) (b : BitVec 8) (n : Nat)
    (cnt : Flags.shiftCount .q b = n) (pos : n ≠ 0) (ht : t = step (shift .shl .r9 b) s) :
    At e t (j+4) e.cpu.mem ∧ t.regs.get .r9 = s.regs.get .r9 <<< n ∧
      ∀ z, z ≠ .r9 → t.regs.get z = s.regs.get z := by
  rw [ht,shlStep s .r9 b n h.live cnt pos]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro z hz
    cases z <;> simp at hz <;> rfl
  · intro z hz
    cases z <;> simp at hz <;> rfl

theorem encode (he : Entry m a) (ha : admitted e m a)
    (h : At e s 55 e.cpu.mem)
    (queryVal : s.regs.get .r8 = addr a.slot) (wordVal : s.regs.get .rax = addr a.value)
    (live : a.live) (nz : a.value ≠ 0) :
    Runs e a s (ref m a) (tagLog e a) (exitData e a) := by
  refine putStep ha h i55 rfl (by decide) rfl rfl rfl .rax (addr (a.value-1)) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op55 h.live]
    refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · change s.regs.get .rax - addr 1 = _;rw [show s.regs.get .rax = _ from wordVal,minusNat a.value 1 (by omega)]
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · rfl
  intro s1 h1 val1 keep1
  refine putStep ha h1 i59 rfl (by decide) rfl rfl rfl .r8 (addr a.slot >>> 13) [] ?_ _ _ ?_
  · intro t ht
    obtain ⟨H,V,K⟩ := shrr8 h1 13 13 rfl (by decide) ht
    refine ⟨H,?_,K,rfl⟩
    rw [V,show s1.regs.get .r8 = _ from ((keep1 .r8 (by decide)).trans queryVal)]
  intro s2 h2 val2 keep2
  refine putStep ha h2 i63 rfl (by decide) rfl rfl rfl .r8 ((addr a.slot >>> 13) <<< 44) [] ?_ _ _ ?_
  · intro t ht
    obtain ⟨H,V,K⟩ := shlr8 h2 44 44 rfl (by decide) ht
    refine ⟨H,?_,K,rfl⟩
    rw [V,show s2.regs.get .r8 = _ from val2]
  intro s3 h3 val3 keep3
  refine putStep ha h3 i67 rfl (by decide) rfl rfl rfl .rax (addr (a.value-1) ||| ((addr a.slot >>> 13) <<< 44)) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op67 h3.live]
    refine ⟨h3.same (len := 3) h3.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · change s3.regs.get .rax ||| s3.regs.get .r8 = _;rw [show s3.regs.get .rax = _ from ((keep3 .rax (by decide)).trans ((keep2 .rax (by decide)).trans val1)),show s3.regs.get .r8 = _ from val3]
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · rfl
  intro s4 h4 val4 keep4
  refine putStep ha h4 i70 rfl (by decide) rfl rfl rfl .r9 (1) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op70 h4.live]
    refine ⟨h4.same (len := 6) h4.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · rfl
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · rfl
  intro s5 h5 val5 keep5
  refine putStep ha h5 i76 rfl (by decide) rfl rfl rfl .r9 (((1 : BitVec 64) <<< 63)) [] ?_ _ _ ?_
  · intro t ht
    obtain ⟨H,V,K⟩ := shlr9 h5 63 63 rfl (by decide) ht
    refine ⟨H,?_,K,rfl⟩
    rw [V,show s5.regs.get .r9 = _ from val5]
  intro s6 h6 val6 keep6
  refine putStep ha h6 i80 rfl (by decide) rfl rfl rfl .rax (addr (a.value-1) ||| ((addr a.slot >>> 13) <<< 44) ||| ((1 : BitVec 64) <<< 63)) [] ?_ _ _ ?_
  · intro t ht
    rw [ht,op80 h6.live]
    refine ⟨h6.same (len := 3) h6.live rfl rfl ?_ rfl rfl,?_,?_,?_⟩
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · change s6.regs.get .rax ||| s6.regs.get .r9 = _;rw [show s6.regs.get .rax = _ from ((keep6 .rax (by decide)).trans ((keep5 .rax (by decide)).trans val4)),show s6.regs.get .r9 = _ from val6]
    · intro z hz
      cases z <;> simp at hz <;> rfl
    · rfl
  intro s7 h7 val7 keep7
  refine finish he ha _ h7 _ (val7.trans ?_)
  rw [reference he,ite_eq_right (Nat.not_lt.mpr live.1),ite_eq_right (Nat.not_le.mpr live.2),recordId,ite_eq_right nz]
  unfold addr;rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] <;> rfl

end Lantern.X86_64.NodeDbEnvelope
