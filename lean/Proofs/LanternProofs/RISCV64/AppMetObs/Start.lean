import LanternProofs.RISCV64.AppMetObs.Frame
noncomputable section
namespace Lantern.Proofs.RISCV64.AppMetObs

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst accesses)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
theorem advance (h : Live e a i u s) {bytes : Nat} {d : Reg} {val : Addr}
    (hd : d = 1 ∨ d = 11 ∨ d = 12 ∨ d = 13)
    (step : ∃ v, Ready e a (i+bytes) v (cpuPut (cpuAdvance s bytes) d val) ∧
      Segment e u s v (cpuPut (cpuAdvance s bytes) d val) [row e i (s.reg 2) []]) :
    ∃ v t, Live e a (i+bytes) v t ∧ Segment e u s v t [quiet e i] ∧ t.reg d = val ∧ t.mem = s.mem ∧
      ∀ g, g ≠ d → t.reg g = s.reg g := by
  obtain ⟨v,hv,w⟩ := step
  have nd : d ≠ 2 := by rcases hd with rfl|rfl|rfl|rfl <;> decide
  have dz : d ≠ 0 := by rcases hd with rfl|rfl|rfl|rfl <;> decide
  have eq := putOther s bytes d
  rw [h.sp] at w
  exact ⟨v,cpuPut (cpuAdvance s bytes) d val,⟨hv,(eq 2 val (Ne.symm nd)).trans h.sp,fun k hk ne =>
    (eq _ val (distinct hk ne d (hd.imp_right Or.inr))).trans (h.held k hk ne),
    by rw [cpuPut_mem];exact h.memory⟩,w,putSelf _ _ _ _ dz,cpuPut_mem ..,fun g hg => eq g val hg⟩

def beforeCall (e : Env) : List Event :=
  [row e 0 (e.cpu.reg 2) [],frameEvent e 2 true,quiet e 4]

theorem enter (ha : admitted e m a) :
    ∃ u s, Live e a 8 u s ∧ Segment e e.sail e.cpu u s (beforeCall e) ∧
      s.reg 1 + (reloc e.base a).lo.signExtend 64 = a.target ∧
      s.reg 10 = addr a.plan.histogram ∧ s.reg 11 = addr a.plan.selector ∧
      s.reg 12 = addr a.plan.value ∧ (∀ q, Readable a q → s.mem q = m q) := by
  obtain ⟨u,s,h,i,o,j,mem,w⟩ := save ha
  let d := reloc e.base a
  let val := s.pc + (d.hi.append (0#12)).signExtend 64
  obtain ⟨v,t,ht,step,ra,tmem,same⟩ := advance h (Or.inl rfl)
    (putStep h.ready (by decide) (by decide) (auipcInst d.hi) (wide4 _)
      (decode4 _ _ h.ready.board) (lantern_zero_deltas.retireAuipc _ _ h.ready.agree h.ready.board _)
      rfl rfl 1 val rfl rfl)
  refine ⟨v,t,ht,w.join step,?_,(same 10 (by decide)).trans i,
    (same 11 (by decide)).trans o,(same 12 (by decide)).trans j,?_⟩
  · rw [ra];unfold val;rw [h.ready.pc];exact ha.1.reach
  · intro q hq
    rw [show t.mem = s.mem from ?_]
    · exact mem _ hq
    · exact tmem

end Lantern.Proofs.RISCV64.AppMetObs
