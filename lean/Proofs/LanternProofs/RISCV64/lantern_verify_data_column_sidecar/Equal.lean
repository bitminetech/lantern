import LanternProofs.RISCV64.SidecarFulu.Witness
import LanternProofs.RISCV64.SidecarGloas.Witness

noncomputable section
namespace Lantern.RISCV64.lantern_verify_data_column_sidecar

open Lantern.Contract Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar

set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

abbrev Instance := Lantern.Proofs.RISCV64.SidecarFulu.Instance
def full (e : Instance) : Lantern.Proofs.RISCV64.SidecarFulu.machine.Env := e

def admits (e : Instance) (m : Memory) (a : Args) :=
  if a.era = .fulu then Lantern.Proofs.RISCV64.SidecarFulu.machine.admissible (full e) m a else Lantern.Proofs.RISCV64.SidecarGloas.machine.admissible e.toEnv m a

def machine : Machine Args where
  Env := Instance
  Final := Lantern.Proofs.RISCV64.SidecarGloas.machine.Final
  admissible := admits
  stack e := Lantern.Proofs.RISCV64.SidecarGloas.machine.stack e.toEnv
  exec e := Lantern.Proofs.RISCV64.SidecarGloas.machine.exec e.toEnv
  returned e := Lantern.Proofs.RISCV64.SidecarGloas.machine.returned e.toEnv
  samePublic e z := Lantern.Proofs.RISCV64.SidecarFulu.machine.samePublic (full e) (full z)

def stepBound (m : Memory) (a : Args) :=
  if a.era = .fulu then Lantern.Proofs.RISCV64.SidecarFulu.stepBound m a else Lantern.Proofs.RISCV64.SidecarGloas.stepBound m a

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Instance at e
  change admits e m a at ha
  cases h : a.era
  · simp only [admits,h,ite_true] at ha
    obtain ⟨run,ok⟩ := Lantern.Proofs.RISCV64.SidecarFulu.equal (full e) m a ⟨h,he⟩ ha
    refine ⟨run,?_⟩
    intro final r hx
    obtain ⟨p,ret⟩ := ok final r hx
    refine ⟨⟨p.result,p.writes,p.reads,p.unchanged,p.rollback,p.noFailedEffects,p.calls,
      ?_,?_,p.effects⟩,ret⟩
    · simpa only [spec,h,reduceCtorEq,ite_true,ite_false,fuluSpec] using p.stack
    · simpa only [stepBound,h,reduceCtorEq,ite_true,ite_false] using p.steps
  · simp only [admits,h,reduceCtorEq,ite_false] at ha
    obtain ⟨run,ok⟩ := Lantern.Proofs.RISCV64.SidecarGloas.equal e.toEnv m a ⟨h,he⟩ ha
    refine ⟨run,?_⟩
    intro final r hx
    obtain ⟨p,ret⟩ := ok final r hx
    refine ⟨⟨p.result,p.writes,p.reads,p.unchanged,p.rollback,p.noFailedEffects,fun c hc => (List.not_mem_nil (p.calls c hc)).elim,
      ?_,?_,p.effects⟩,ret⟩
    · simpa only [spec,h,reduceCtorEq,ite_true,ite_false,gloasSpec] using p.stack
    · simpa only [stepBound,h,reduceCtorEq,ite_true,ite_false] using p.steps

def controlExecution (e : Instance) (f : machine.Final) (pcs : List Address) :=
  Lantern.Proofs.RISCV64.SidecarGloas.controlExecution e.toEnv f pcs

theorem publicTrace : spec.PublicTrace machine := by
  intro e z m n a f g xs ys he hz ha hb hp hm ex ez
  change Instance at e z
  change admits e m a at ha
  change admits z n a at hb
  change Lantern.Proofs.RISCV64.SidecarFulu.machine.samePublic (full e) (full z) at hp
  cases h : a.era
  · simp only [admits,h,ite_true] at ha hb
    exact Lantern.Proofs.RISCV64.SidecarFulu.publicTrace (full e) (full z) m n a f g xs ys ⟨h,he⟩ ⟨h,hz⟩ ha hb hp hm ex ez
  · simp only [admits,h,reduceCtorEq,ite_false] at ha hb
    exact Lantern.Proofs.RISCV64.SidecarGloas.publicTrace e.toEnv z.toEnv m n a f g xs ys ⟨h,he⟩ ⟨h,hz⟩ ha hb hp.1 hm ex ez

theorem controlTrace : VerifyDataColumnSidecar.ControlTrace spec machine controlExecution := by
  intro e z m n a f g xs ys he hz ha hb hp hm ex ez
  change Instance at e z
  change admits e m a at ha
  change admits z n a at hb
  change Lantern.Proofs.RISCV64.SidecarFulu.machine.samePublic (full e) (full z) at hp
  cases h : a.era
  · simp only [admits,h,ite_true] at ha hb
    exact Lantern.Proofs.RISCV64.SidecarFulu.controlTrace (full e) (full z) m n a f g xs ys ⟨h,he⟩ ⟨h,hz⟩ ha hb hp hm ex ez
  · simp only [admits,h,reduceCtorEq,ite_false] at ha hb
    exact Lantern.Proofs.RISCV64.SidecarGloas.controlTrace e.toEnv z.toEnv m n a f g xs ys ⟨h,he⟩ ⟨h,hz⟩ ha hb hp.1 hm ex ez


theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e,m,a,⟨h,he⟩,ha⟩ := Lantern.Proofs.RISCV64.SidecarFulu.nonVacuity
  refine ⟨(show Instance from e),m,a,he,?_⟩
  change admits (show Instance from e) m a
  unfold admits
  rw [ite_eq_left h]
  exact ha

end Lantern.RISCV64.lantern_verify_data_column_sidecar
