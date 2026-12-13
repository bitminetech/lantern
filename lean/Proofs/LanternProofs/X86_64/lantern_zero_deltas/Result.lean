import LanternProofs.X86_64.lantern_zero_deltas.Success

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem headerAddrFits {m : Memory} {a : Args} (he : Entry m a)
    (hcap : required m a ≤ a.extent) {n : Nat} (hn : n = 8 ∨ n = 16) :
    Fits (a.list + n) 8 := by
  have h := he.listFits
  unfold Fits required at *
  omega

theorem headerInitialized {m : Memory} {a : Args} (he : Entry m a)
    (hcap : required m a ≤ a.extent) {n j : Nat}
    (hn : n = 8 ∨ n = 16) (hj : j < 8) :
    initialized m a (addr (a.list + n) + addr j) := by
  have h := within_of_add (headerAddrFits he hcap hn) hj
  unfold initialized Within
  change Within (a.list + n) 8 (addr (a.list + n) + addr j) at h
  unfold Within at h
  omega

theorem leafPreservesOutside (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} {f : Cpu} {t : List (Val × Instr)} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent)
    (hg : LeafGuarantees e m a c f t) (p : Val) (hi : ¬initialized m a p)
    (hs : ¬stack e p) : f.mem.read p = m p := by
  have hz : ¬Zero.writable (leafMem e m a) (leafArgs e a) p := by
    intro hw
    exact hi (stageDstWritable (e := e) he hcap
      (by simpa only [Zero.writable, frameWord e m a hm ha hn] using hw)).2
  have hp : f.mem.read p = leafMem e m a p := hg.result.2.2 p hz
  rw [hp]
  apply enteredKeepsByte e m a ha p
  · intro j hj hh
    exact hi (hh ▸ headerInitialized he hcap (.inl rfl) hj)
  · intro j hj hh
    exact hi (hh ▸ headerInitialized he hcap (.inr rfl) hj)
  · intro j hj hh
    exact hs (hh ▸ stagedStack hm j hj)
  · intro j hj hh
    exact hs (hh ▸ enteredStack hm j hj)

theorem outsideLeafWrite {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (hcap : required m a ≤ a.extent) {n i : Nat} (hn : n = 8 ∨ n = 16) (hi : i < 8) :
    ¬Within (leafArgs e a).dst (8 * count m a) (addr (a.list + n) + addr i) := by
  have h : Within (a.list + n) 8 (addr (a.list + n) + addr i) :=
    within_of_add (headerAddrFits he hcap hn) hi
  let p := addr (a.list + n) + addr i
  change a.list + n ≤ p.toNat ∧ p.toNat < a.list + n + 8 at h
  change ¬((leafArgs e a).dst ≤ p.toNat ∧ p.toNat < (leafArgs e a).dst + 8 * count m a)
  by_cases hzero : count m a = 0
  · rw [hzero, Nat.mul_zero, Nat.add_zero]
    omega
  · have hf := he.listFits
    unfold required at hcap
    unfold Fits at hf
    have h24 : a.list + 24 < 2 ^ 64 := by omega
    have hd : (leafArgs e a).dst = a.list + 24 := by
      simp only [leafArgs, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24]
    rw [hd]
    omega

theorem headerWord (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} {f : Cpu} {t : List (Val × Instr)} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent)
    (hg : LeafGuarantees e m a c f t) {n : Nat} (hop : n = 8 ∨ n = 16) :
    readLE f.mem.read (a.list + n) 8 = if n = 8 then 24 else count m a := by
  have hf := headerAddrFits he hcap hop
  let src := if n = 8 then offsetMem e a else lengthMem e m a
  calc
    _ = readLE src.read (a.list + n) 8 := by
      apply AllZero.readLE_agree
      intro i hi
      let p := addr (a.list + n) + addr i
      have haddr : addr (a.list + n + i) = p := by simp only [p, addr, BitVec.ofNat_add]
      have hw : ¬Zero.writable (leafMem e m a) (leafArgs e a) p := by
        rw [Zero.writable, frameWord e m a hm ha hn]
        exact outsideLeafWrite he hcap hop hi
      have hp : f.mem.read p = leafMem e m a p := hg.result.2.2 p hw
      rw [haddr, hp]
      have hs : ¬stack e p := fun hs => (ha.stackApart p hs).2.2
        (headerWriteWithin hcap he (by omega))
      change ((stagedMem e m a).writeN (callSP e) (e.base + 67) 8).read p = _
      rw [writeN_read_outside _ _ _ _ _ (fun j hj h => hs (by rw [h]; exact enteredStack hm j hj))]
      change ((lengthMem e m a).writeN (frameSP e) (addr (8 * count m a)) 8).read p = _
      rw [writeN_read_outside _ _ _ _ _ (fun j hj h => hs (by rw [h]; exact stagedStack hm j hj))]
      rcases hop with rfl | rfl
      · change ((offsetMem e a).writeN (addr (a.list + 16)) (addr (count m a)) 8).read p = _
        rw [writeN_read_outside _ _ _ _ _]
        · rfl
        · intro j hj eq
          have hl := within_of_add hf hi
          have hr := within_of_add (headerAddrFits he hcap (.inr rfl)) hj
          have hr' : Within (a.list + 16) 8 p := by rw [eq]; exact hr
          change Within (a.list + 8) 8 p at hl
          unfold Within at hr' hl
          omega
      · rfl
    _ = _ := by
      rcases hop with rfl | rfl
      · change readLE ((e.cpu.mem).writeN (addr (a.list + 8)) 24 8).read (a.list + 8) 8 = _
        rw [readLE_write8 _ _ _ hf]
        rfl
      · change readLE ((offsetMem e a).writeN (addr (a.list + 16)) (addr (count m a)) 8).read
            (a.list + 16) 8 = _
        rw [readLE_write8 _ _ _ hf]
        have h := required_fits hn
        unfold required at h
        have hc : count m a < 2 ^ 64 := by omega
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, show (16 : Nat) ≠ 8 by decide,
          ite_false]

theorem successfulResult (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} {f : Cpu} {t : List (Val × Instr)} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent)
    (hg : LeafGuarantees e m a c f t) :
    result m a (f.regs.get .rax).toNat f.mem.read := by
  have hrax : (f.regs.get .rax).toNat = Status.OK := hg.result.1
  refine ⟨hrax.trans ?_, ?_⟩
  · simp [expectedStatus, Nat.not_lt.mpr hn, Nat.not_lt.mpr hcap]
  · rw [hrax, ite_eq_left rfl]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact headerWord e m a he hm ha hn hcap hg (.inl rfl)
    · exact headerWord e m a he hm ha hn hcap hg (.inr rfl)
    · have h := (Zero.expected_iff (leafMem e m a) (leafArgs e a) f.mem.read).mp hg.result.2.1
      rw [frameWord e m a hm ha hn] at h
      intro i hi
      have hf := he.listFits
      unfold Fits at hf
      unfold required at hcap
      have hw : a.list + 24 < 2 ^ 64 := by omega
      have hv : (leafArgs e a).dst = a.list + 24 := by
        simp only [leafArgs, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
      rw [hv] at h
      exact h i hi
    · intro p hw hi
      exact leafPreservesOutside e m a he hm ha hn hcap hg p hi
        (fun hs => (ha.stackApart p hs).2.2 hw)

end Lantern.Proofs.X86_64.lantern_zero_deltas
