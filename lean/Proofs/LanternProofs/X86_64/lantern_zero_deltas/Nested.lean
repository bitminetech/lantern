import LanternProofs.X86_64.lantern_zero_deltas.Bridge

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem leafFetchInCode {c : Val} {s : Cpu} {i : Instr}
    (hf : fetchAt zBytes zInstrAt c s = some i) :
    calleeCode c s.rip := by
  unfold fetchAt at hf
  dsimp only at hf
  split at hf
  · rename_i j hj
    split at hf
    · rename_i hsize
      have hlen : 0 < j.len := by
        clear hf hsize
        unfold zInstrAt Lantern.Proofs.X86_64.lantern_zero.instrAt at hj
        split at hj <;> simp at hj <;> subst j <;> decide
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hlen) hsize.1
    · contradiction
  · contradiction

theorem reuseLeafRun {e : Env} {c : Val} (hm : Match e c)
    {s f : Cpu} {t : List (Val × Instr)}
    (hr : Run (fetchAt zBytes zInstrAt c) s t f) :
    Run e.fetch s t f := by
  induction hr with
  | nil => exact .nil _
  | @step s i _ _ hl hf _ ih =>
    apply Run.step hl _ ih
    rw [hm.fetch]
    unfold CombinedFetch
    rw [ite_eq_right (hm.calleeApart _ (leafFetchInCode hf))]
    exact hf

theorem leafReturnsLive {c r : Val} {s f : Cpu} {t : List (Val × Instr)}
    (hr : Run (fetchAt zBytes zInstrAt c) s t f) {d : Nat}
    (hc : closes d t = true) (hp : f.rip = r) (hn : ¬calleeCode c r) :
    Live f := by
  induction hr generalizing d with
  | nil => simp [closes] at hc
  | @step s i t f hl hf ht ih =>
    by_cases hi : isReturn i = true
    · cases d with
      | zero =>
        simp only [closes, hi, ↓reduceIte, List.isEmpty_iff] at hc
        subst t
        cases ht
        obtain ⟨op, len⟩ := i
        have he : op = .ret := by cases op <;> simp_all [isReturn]
        subst op
        cases hcan : canonical (s.readMem .q (s.regs.get .rsp)) with
        | false =>
          rw [(step_ret_refused_frame (len := len) hl hcan).2.1] at hp
          exact False.elim (hn (hp ▸ leafFetchInCode hf))
        | true =>
          rw [step_ret_taken hl hcan]
          exact hl
      | succ d =>
        exact ih (d := d) (by simpa [closes, hi] using hc) hp
    · simp [closes, hi] at hc
      split at hc
      · exact ih hc hp
      · exact ih hc hp

theorem continuesAfterLeaf {t suffix : List (Val × Instr)} {d : Nat}
    (hclose : closes d t = true) (hs : closes 0 suffix = true) :
    closes (d + 1) (t ++ suffix) = true := by
  induction t generalizing d with
  | nil => contradiction
  | cons p t ih =>
    by_cases hr : isReturn p.2 = true
    · simp only [List.cons_append, closes, hr, ↓reduceIte] at hclose ⊢
      cases d with
      | zero =>
        simp only [List.isEmpty_iff] at hclose
        subst t
        exact hs
      | succ d =>
        exact ih hclose
    · by_cases hcall : isCall p.2 = true
      · simp only [List.cons_append, closes, hr, hcall, ↓reduceIte] at hclose ⊢
        exact ih hclose
      · simp only [List.cons_append, closes, hr, hcall] at hclose ⊢
        exact ih hclose

theorem jumpAfterLeaf (e : Env) {c : Val} (hm : Match e c)
    {f : Cpu} {t : List (Val × Instr)} {acs : List DataAccess}
    (hp : Prefix e f t acs) (hl : Live f) (hr : f.rip = e.base + 67)
    (hsp : f.regs.get .rsp = frameSP e)
    (hmf : bytesLoaded (linkedBytes (callDisp e c)) e.base f.mem) :
    Prefix e (atPC e f 81) (t ++ [(e.base + 67, jumpDone)]) acs := by
  have hc : canonical (e.base + addr 81) = true :=
    bytesLoaded_canonical_at hmf _ (by rw [imageSize]; decide)
  have hj : step jumpDone f = atPC e f 81 := by
    rw [step_jmp_rel _ hl (by simpa [hr, addr, BitVec.add_assoc] using hc)]
    simp [hr, atPC, addr, BitVec.add_assoc]
  simpa [addr] using advance (ac := []) hm hp hmf hr
    (show instrAt (callDisp e c) 67 = some jumpDone by rfl) (by decide) (by decide)
    hl hj rfl (by rw [hsp]; exact frameCost e)

end Lantern.Proofs.X86_64.lantern_zero_deltas
