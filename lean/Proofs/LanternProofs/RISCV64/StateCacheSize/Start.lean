import LanternProofs.RISCV64.StateCacheSize.Frame
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheSize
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
    ∃ v t, Live e a (i+bytes) v t ∧ Segment e u s v t [quiet e i] ∧ t.reg d = val ∧
      ∀ g, g ≠ d → t.reg g = s.reg g := by
  obtain ⟨v,hv,w⟩ := step
  have nd : d ≠ 2 := by rcases hd with rfl|rfl|rfl|rfl <;> decide
  have dz : d ≠ 0 := by rcases hd with rfl|rfl|rfl|rfl <;> decide
  have eq := putOther s bytes d
  rw [h.sp] at w
  exact ⟨v,cpuPut (cpuAdvance s bytes) d val,⟨hv,(eq 2 val (Ne.symm nd)).trans h.sp,fun k hk ne =>
    (eq _ val (distinct hk ne d (hd.imp_right Or.inr))).trans (h.held k hk ne),
    by rw [cpuPut_mem];exact h.memory⟩,w,putSelf _ _ _ _ dz,fun g hg => eq g val hg⟩

def beforeCall (e : Env) : List Event :=
  [row e 0 (e.cpu.reg 2) [],frameEvent e 2 true,quiet e 4,quiet e 6,quiet e 10,
    quiet e 14,quiet e 16]

theorem enter (ha : admitted e m a) :
    ∃ u s, Live e a 20 u s ∧ Segment e e.sail e.cpu u s (beforeCall e) ∧
      s.reg 1 = e.base + addr 16 ∧ s.reg 10 = addr a.validators ∧ s.reg 11 = addr a.table ∧
      s.reg 12 = addr a.size ∧ s.reg 13 = 0 := by
  obtain ⟨u,s,h,i,o,w⟩ := save ha
  let d := reloc e.base a
  obtain ⟨u6,s6,h6,w4,y,k4⟩ := advance h (d:=12) (by decide)
    (putShort h.ready (by decide) (by decide) (cmove 12 11) (width4 _) (decode4 _ _ h.ready.board)
      (lantern_zero_deltas.retireCMove _ _ h.ready.agree h.ready.board _ _) rfl rfl 12 (s.reg 11) rfl rfl)
  obtain ⟨u10,s10,h10,w6,page,k6⟩ := advance h6 (d:=11) (by decide)
    (putStep h6.ready (by decide) (by decide) (tablePC d.hi) (wide6 _) (decode6 _ _ h6.ready.board)
      (retireUpper _ _ h6.ready.agree h6.ready.board _) rfl rfl 11
      (s6.pc + (d.hi.append (0#12)).signExtend 64) rfl rfl)
  obtain ⟨u14,s14,h14,w10,sum,k10⟩ := advance h10 (d:=11) (by decide)
    (putStep h10.ready (by decide) (by decide) (wideAdd d.lo 11 11) (wide10 _) (decode10 _ _ h10.ready.board)
      (retireLower _ _ h10.ready.agree h10.ready.board _) rfl rfl 11
      (s10.reg 11 + d.lo.signExtend 64) rfl rfl)
  obtain ⟨u16,s16,h16,w14,z,k14⟩ := advance h14 (d:=13) (by decide)
    (putShort h14.ready (by decide) (by decide) (cimm 0 13) (width14 _) (decode14 _ _ h14.ready.board)
      (lantern_zero_deltas.retireCLi _ _ h14.ready.agree h14.ready.board _ _) rfl rfl 13 0 rfl rfl)
  obtain ⟨u20,s20,h20,w16,ra,k16⟩ := advance h16 (d:=1) (by decide)
    (putStep h16.ready (by decide) (by decide) (auipcInst 0) (width16 _) (decode16 _ _ h16.ready.board)
      (lantern_zero_deltas.retireAuipc _ _ h16.ready.agree h16.ready.board _) rfl rfl 1 (s16.pc+0#64) rfl rfl)
  refine ⟨_,_,h20,((((w.join w4).join w6).join w10).join w14).join w16,?_,?_,?_,?_,?_⟩
  · rw [ra,BitVec.add_zero];exact h16.ready.pc
  · rw [k16 _ (by decide),k14 _ (by decide),k10 _ (by decide),k6 _ (by decide),k4 _ (by decide),i]
  · rw [k16 _ (by decide),k14 _ (by decide),sum,page,h6.ready.pc]
    exact ha.1.reach
  · rw [k16 _ (by decide),k14 _ (by decide),k10 _ (by decide),k6 _ (by decide),y,o]
  · rw [k16 _ (by decide),z]

end Lantern.Proofs.RISCV64.StateCacheSize
