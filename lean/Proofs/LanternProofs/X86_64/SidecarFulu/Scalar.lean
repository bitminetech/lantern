import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Chunk


namespace Lantern.Proofs.X86_64.SidecarFulu

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}


open Lantern.Proofs.X86_64.lantern_get_blob_parameters (runTrace loopTrace epilogueTrace i0 i3 i10 i13 i15 i18 i21 i25 i33 i36 i38 i46 i49 i53 i55 i56 i60)

abbrev floatingState := Lantern.X86_64.SidecarGloas.floatingState
private def allowed : List Instr := [i0, i3, i10, i13, i15, i18, i21, i25, i33, i36, i38, i46, i49, i53, i55, i56, i60]

private theorem permitted (m : Memory) (a : GetBlobParameters.Args) (e : Contract.Env) :
    ∀ k, ∀ x ∈ loopTrace m a e k, x.2 ∈ allowed := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp [loopTrace, epilogueTrace] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [allowed]
  | succ k ih =>
    intro x hx
    rw [loopTrace] at hx
    split at hx
    · simp [epilogueTrace] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [allowed]
    · simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
      all_goals first | exact ih x h | simp [allowed]

@[simp] private theorem fpSetRip (s : Cpu) (v : Val) :
    floatingState (s.setRip v) = floatingState s := rfl

@[simp] private theorem fpSetRipChecked (s : Cpu) (v : Val) :
    floatingState (s.setRipChecked v) = floatingState s := by
  unfold Cpu.setRipChecked Cpu.halt
  split <;> first | rfl | (split <;> rfl)

@[simp] private theorem fpSetReg (s : Cpu) (z : Size) (r : GPR) (v : Val) :
    floatingState (s.setReg z r v) = floatingState s := rfl

@[simp] private theorem fpSetFlags (s : Cpu) (f : Flags) :
    floatingState (s.setFlags f) = floatingState s := rfl

@[simp] private theorem fpUndef (s : Cpu) : floatingState s.undefBit.2 = floatingState s := by
  unfold Cpu.undefBit
  split <;> rfl

@[simp] private theorem fpHalt (s : Cpu) (err : MsErr) : floatingState (s.halt err) = floatingState s := by
  unfold Cpu.halt; split <;> rfl

@[simp] private theorem fpIte (cond : Prop) [Decidable cond] (s t : Cpu) :
    floatingState (if cond then s else t) = (if cond then floatingState s else floatingState t) := by
  split <;> rfl

@[simp] private theorem fpWriteRip (s : Cpu) (v : Val) :
    floatingState { s with rip := v } = floatingState s := rfl

private theorem stepFloating (s : Cpu) (i : Instr) (hlive : s.ms = none)
    (hi : i ∈ allowed) : floatingState (X86.step i s) = floatingState s := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [i0, i3, i10, i13, i15, i18, i21, i25, i33, i36, i38, i46, i49, i53, i55, i56, i60,
      X86.step, hstop, Bool.false_eq_true, ↓reduceIte, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
    first | rfl | simp
  by_cases hc : canonical (s.readMem .q (s.regs.get .rsp)) = true
  · erw [ite_eq_left hc]; rfl
  · erw [ite_eq_right hc]; exact fpHalt ..

theorem traceFloating {fetch : Cpu → Option Instr} (s f : Cpu) (tr : List (Val × Instr))
    (h : Run fetch s tr f) (hs : ∀ x ∈ tr, x.2 ∈ allowed) :
    floatingState f = floatingState s := by
  induction h with
  | nil => rfl
  | @step q i tr' f' hl _ _ ih =>
    exact (ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))).trans
      (stepFloating q i hl (hs _ (List.mem_cons_self ..)))


theorem childFP {fetch : Cpu → Option Instr} (m : Memory) (a : GetBlobParameters.Args) (e : Contract.Env)
    (hr : Run fetch s (runTrace m a e) t) : fp t = fp s := by
  apply traceFloating _ _ _ hr
  intro x hx
  simp [runTrace] at hx
  rcases hx with rfl | rfl | h
  · simp [allowed]
  · simp [allowed]
  exact permitted m a e _ x h

end Lantern.Proofs.X86_64.SidecarFulu
