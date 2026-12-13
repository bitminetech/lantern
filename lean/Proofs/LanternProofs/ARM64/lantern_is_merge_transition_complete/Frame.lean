import LanternProofs.ARM64.lantern_is_merge_transition_complete.Calls

/-! The wrapper's independent state borrow and aligned two-word callee frame. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

structure Admit (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  matching : Match a.preset e
  codeSize : e.textBytes = e.prog.code.length
  entry : Admissible (argsList a) 128 (readable m a) (writable m a) e m

def frameBase (e : Env) : Nat := e.state.sp.toNat - 128

def lenSlot (e : Env) : Nat := frameBase e + 104

def flagSlot (e : Env) : Nat := frameBase e + 112

def outSlot (e : Env) : Nat := frameBase e + 96

def callArgs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (sc : Scan) : AllZero.Args :=
  ⟨sc.base m a, lenSlot e, flagSlot e⟩

structure Prepared (e : Env) (m : Lantern.Reference.Memory) (a : Args) (sc : Scan) (s : State) : Prop where
  sp : s.sp = addr (frameBase e)
  bytes : s.readReg64 (argReg 0) = addr (sc.base m a)
  length : s.readReg64 (argReg 1) = addr (lenSlot e)
  flag : s.readReg64 (argReg 2) = addr (flagSlot e)
  lengthValue : u64At s.mem.read8 (lenSlot e) = sc.length
  running : s.status = .Running
  preserved : ∀ p, ¬stack e p → s.mem.read8 p = m p
  readPerm : ∀ p, e.state.mem.canRead p 1 = true → s.mem.canRead p 1 = true
  writePerm : ∀ p, e.state.mem.canWrite p 1 = true → s.mem.canWrite p 1 = true
  loaded : e.prog.CodeLoaded s.mem

theorem slotFits {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : Admit e m a) {k : Nat}
    (hk : k + 8 ≤ 128) : Fits (frameBase e + k) 8 := by
  have hr := ha.entry.stackRoom
  have hv := e.state.sp.isLt
  unfold Fits frameBase at *
  omega

theorem slotInside {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : Admit e m a) {k : Nat}
    (hk : k + 8 ≤ 128) (p : Lantern.Reference.Address) (h : Within (frameBase e + k) 8 p) :
    stack e p := by
  have hr := ha.entry.stackRoom
  unfold stack
  rw [ha.entry.stackBytes]
  unfold Within frameBase at h
  omega

theorem frameAlign {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : Admit e m a) :
    (frameBase e) % 16 = 0 ∧ lenSlot e % 8 = 0 ∧ flagSlot e % 8 = 0 := by
  have hroom := ha.entry.stackRoom
  have hal := ha.entry.spAligned
  unfold lenSlot flagSlot frameBase at *
  omega

private theorem leafImage {e : Env} {p : Preset} {s : State}
    (hm : Match p e) (hc : e.prog.CodeLoaded s.mem) :
    (leafEnv e s).prog.CodeLoaded s.mem ∧ 52 ≤ e.prog.code.length := by
  obtain ⟨gap, hg⟩ := hm.words
  rw [hg, Arm64.Program.CodeLoaded] at hc
  unfold assembly at hc
  let words := Lantern.Models.ARM64.lantern_all_zero.words0.toList
  let tail := List.ofFn gap ++ (linkedWords p).toList
  let pr := Program.ofWords e.base words
  let whole := Program.ofWords e.base (words ++ tail)
  have heq : whole.code = pr.code ++ (Program.ofWords e.base tail).code := by
    exact List.flatMap_append
  have hsz : pr.code.length = 52 := by
    unfold pr
    rw [ofWords_code_length, Array.length_toList, lantern_all_zero.wordsSize]
  have hlt : 52 ≤ whole.code.length := by rw [heq, List.length_append, hsz]; omega
  refine ⟨?_, hg.symm ▸ hlt⟩
  change pr.CodeLoaded s.mem
  rw [Arm64.Program.CodeLoaded]
  change _ ∧ e.base.toNat + pr.code.length ≤ 2 ^ 64 ∧ _
  refine ⟨hc.1, ?_, ?_⟩
  · have hfit : e.base.toNat + whole.code.length ≤ 2 ^ 64 := hc.2.1
    omega
  · intro i hi
    have h := hc.2.2 i (by change i < whole.code.length; omega)
    change s.mem.read8 (e.base + addr i) = whole.code[i]'(by omega) ∧ _ at h
    have hb : whole.code[i]'(by omega) = pr.code[i] := by
      simp only [heq, List.getElem_append_left hi]
    exact ⟨h.1.trans hb, h.2⟩

private theorem disjointApart {a b n k : Nat} (ha : Fits a n) (hb : Fits b k)
    (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p, Within a n p → Within b k p → False) : Apart a n b k := by
  unfold Apart
  by_cases hle : a ≤ b
  · left
    by_cases hr : a + n ≤ b
    · exact hr
    · exact (h (addr b) (by
        unfold Within
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hb; omega)]
        omega) (by simpa using within_addr hb (j := 0) hk)).elim
  · right
    by_cases hr : b + k ≤ a
    · exact hr
    · exact (h (addr a) (by simpa using within_addr ha (j := 0) hn) (by
        unfold Within
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ha; omega)]
        omega)).elim

private theorem calleeRegs (e : Env) (s : State) (i : Fin 3) :
    (calledState e s).readReg64 (argReg i) = s.readReg64 (argReg i) := by
  change (s.writeReg64 (.gpr 30#5) (s.pc + 4)).readReg64 (argReg i) = _
  exact writeReg64_readReg64_diff _ _ _ _ (by decide +revert)

theorem preparedEntry {e : Env} {m : Lantern.Reference.Memory} {a : Args} {sc : Scan} {s : State}
    (he : Entry m a) (ha : Admit e m a) (hp : Prepared e m a sc s) :
    AllZero.Entry (calledState e s).mem.read8 (callArgs e m a sc) := by
  have hscan := he.subHeaderFits sc.fits
  have h₁ := slotFits ha (by decide : 104 + 8 ≤ 128)
  have h₂ := slotFits ha (by decide : 112 + 8 ≤ 128)
  have hal := frameAlign ha
  have hcount : AllZero.count (calledState e s).mem.read8 (callArgs e m a sc) = sc.length := hp.lengthValue
  have hpositive : 0 < sc.length := by cases sc <;> decide
  refine ⟨?_, ?_, hal.2.1, hal.2.2, ?_, h₁, h₂, .inr ?_, ?_⟩
  · change sc.base m a < _
    unfold Scan.base Fits at *
    omega
  · change (headerBase m a + sc.offset) % 8 = 0
    simp [Nat.add_mod, he.headerBaseAligned, sc.aligned]
  · rw [hcount]
    exact hscan
  · rw [hcount]
    apply disjointApart h₂ hscan (by decide) hpositive
    intro q hf hs
    have hst := slotInside ha (by decide : 112 + 8 ≤ 128) q hf
    exact (ha.entry.stackApart q hst).2.1 (he.headerReadable sc.fits q hs)
  · change Apart (flagSlot e) 8 (lenSlot e) 8
    unfold Apart flagSlot lenSlot
    omega

theorem preparedAdmit {e : Env} {m : Lantern.Reference.Memory} {a : Args} {sc : Scan} {s : State}
    (he : Entry m a) (ha : Admit e m a) (hp : Prepared e m a sc s) :
    Admissible (AllZero.argsList (callArgs e m a sc)) 0
      (AllZero.readable (calledState e s).mem.read8 (callArgs e m a sc))
      (AllZero.writable (calledState e s).mem.read8 (callArgs e m a sc))
      (leafEnv e (calledState e s)) (calledState e s).mem.read8 := by
  let c := callArgs e m a sc
  have hentry := preparedEntry he ha hp
  have hlen : AllZero.count (calledState e s).mem.read8 c = sc.length := hp.lengthValue
  have hleaf := leafImage (s := s) ha.matching hp.loaded
  have hcode : (leafEnv e (calledState e s)).prog.CodeLoaded (calledState e s).mem := hleaf.1
  have hfit : e.base.toNat + 52 ≤ 2^64 := by
    have hf := ha.entry.placed
    rw [ha.codeSize] at hf
    omega
  have hsp : ((calledState e s).sp).toNat = frameBase e := by
    change s.sp.toNat = _
    rw [hp.sp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have h := (slotFits ha (by decide : 0 + 8 ≤ 128))
    unfold Fits at h
    omega
  have hlenSlot (q : Lantern.Reference.Address) (hr : Within c.length 8 q) : stack e q :=
    slotInside ha (by decide : 104 + 8 ≤ 128) q hr
  have hflagSlot (q : Lantern.Reference.Address) (hr : Within c.out 8 q) : stack e q :=
    slotInside ha (by decide : 112 + 8 ≤ 128) q hr
  refine { loaded := hcode
           placed := hfit
           running := hp.running
           pc := by change (calledState e s).pc = e.base + 0#64; simp [calledState, State.setPC]
           memory := fun _ => rfl
           argCount := by change 3 ≤ 8; decide
           argRegs := ?_
           argFit := ?_
           spAligned := by change (calledState e s).sp.toNat % 16 = 0; rw [hsp]; exact (frameAlign ha).1
           stackBytes := rfl
           stackRoom := Nat.zero_le _
           stackApart := ?_
           dataApart := ?_
           stackPerm := ?_
           readPerm := ?_
           writePerm := ?_ }
  · intro i hi
    have hi' : i < 3 := hi
    change (calledState e s).readReg64 (argReg i) = _
    rw [show (calledState e s).readReg64 (argReg i) = s.readReg64 (argReg i) from
      calleeRegs e s ⟨i, hi'⟩]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact hp.bytes
    · exact hp.length
    · exact hp.flag
  · intro z hz
    change z ∈ [c.bytes, c.length, c.out] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hentry.bytesValid
    · have h : Fits c.length 8 := hentry.lenFits; unfold Fits at h; omega
    · have h : Fits c.out 8 := hentry.outFits; unfold Fits at h; omega
  · intro p h
    change (calledState e s).sp.toNat - 0 ≤ p.toNat ∧ p.toNat < (calledState e s).sp.toNat at h
    omega
  · intro p h hcode
    have hz := (ha.entry.stackApart p (hflagSlot p h)).1
    apply hz
    change Within e.base.toNat 52 p at hcode
    unfold image Within at *
    rw [ha.codeSize]
    omega
  · intro p h
    change (calledState e s).sp.toNat - 0 ≤ p.toNat ∧ p.toNat < (calledState e s).sp.toNat at h
    omega
  · intro p h
    change s.mem.canRead p 1 = true
    apply hp.readPerm
    rcases h with h | h
    · exact (ha.entry.stackPerm p (hlenSlot p h)).1
    · rw [hlen] at h
      exact ha.entry.readPerm p (he.headerReadable sc.fits p h)
  · intro p h
    change s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true
    have hz := ha.entry.stackPerm p (hflagSlot p h)
    exact ⟨hp.readPerm p hz.1, hp.writePerm p hz.2⟩

open Classical in
theorem preparedFlag {e : Env} {m : Lantern.Reference.Memory} {a : Args} {sc : Scan} {s : State}
    (he : Entry m a) (ha : Admit e m a) (hp : Prepared e m a sc s) :
    AllZero.flag (calledState e s).mem.read8 (callArgs e m a sc) =
      if sc.zero m a then 1 else 0 := by
  refine sc.leafFlag m _ a (lenSlot e) (flagSlot e) hp.lengthValue (fun j hj => ?_)
  apply hp.preserved
  intro hs
  exact (ha.entry.stackApart _ hs).2.1
    (he.headerReadable sc.fits _ (within_addr (he.subHeaderFits sc.fits) hj))

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
