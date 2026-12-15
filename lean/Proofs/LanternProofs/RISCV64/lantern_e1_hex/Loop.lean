import LanternProofs.RISCV64.lantern_e1_hex.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_e1_hex

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 7000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

abbrev kept (r : Reg) : Prop := r = 11 ∨ r.toNat ∈ lp64dPreservedRegs ∨ r = 1
abbrev get (s : CPU) (r : Reg) : Addr := s.reg r
abbrev put (s : CPU) (r : Reg) (v : Addr) : CPU := cpuPut s r v

@[simp] theorem getAluSame (s : CPU) (r : Reg) (v : Addr) (hn : r ≠ 0) :
    get (aluCpu s (r) v) r = v := by
  unfold get aluCpu
  rw [cpuPut_reg, ite_eq_right hn, ite_eq_left rfl]
@[simp] theorem getAluOther (s : CPU) (r d : Reg) (v : Addr)
    (hne : r ≠ d) :
    get (aluCpu s (d) v) r = get s r := by
  unfold get aluCpu
  rw [cpuPut_reg, ite_eq_right hne, cpuAdvance_reg]
  split
  · rename_i hz
    simp only [hz]
    rfl
  · rfl
@[simp] theorem getBranch (s : CPU) (r : Reg) (pc : Addr) : get {s with pc := pc} r = get s r := rfl
@[simp] theorem getNext (s : CPU) (r : Reg) (n : Nat) : get (cpuAdvance s n) r = get s r := rfl
@[simp] theorem wordZero (s : CPU) : get s 0 = 0 := rfl

def pcAt (e : Env) (i : Nat) : Addr := e.base + addr (4 * i)
def quietEvent (e : Env) (i : Nat) : Event := ⟨pcAt e i, get e.cpu 2, [], none⟩


structure Core (e : Env) (m : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  sys : SystemRegistersAgree e.sail m
  placed : Placed e.canRead e.base s.mem
  keptReg : ∀ r, kept r → s.reg r = e.cpu.reg r

structure At (e : Env) (m : SailMachine) (s : CPU) (i : Nat) : Prop where
  core : Core e m s
  pc : s.pc = pcAt e i

def Fragment (e : Env) (m : SailMachine) (s : CPU) (n : SailMachine) (t : CPU)
    (log : List Event) : Prop :=
  ∀ f out suffix, SailWalk e.canRead n t f out suffix →
    SailWalk e.canRead m s f out (log ++ suffix)

theorem fragmentAppend {e : Env} {m n p : SailMachine} {s t u : CPU}
    {head tail : List Event} (left : Fragment e m s n t head)
    (right : Fragment e n t p u tail) : Fragment e m s p u (head ++ tail) := by
  intro f out suffix hw
  simpa only [List.append_assoc] using left _ _ _ (right _ _ _ hw)

theorem stepAtState {e : Env} {m n : SailMachine} {s : CPU} {i : Fin 23}
    (agree : StateAgrees e.canRead m s) (board : ScalarBoard m)
    (placed : Placed e.canRead e.base s.mem) (pc : s.pc = pcAt e i.val)
    (retire : (retireScalar 4 (atIns i.val)).run m = .ok true n) :
    stepScalar.run m = .ok (some (atIns i.val)) n :=
  step32 agree board placed (4 * (i.val : Nat)) (by omega) (by have := i.isLt; omega)
    pc _ (notCompressed i) (decodeAt m board i) retire

theorem stepAt {e : Env} {m n : SailMachine} {s : CPU} {i : Fin 23}
    (core : Core e m s) (pc : s.pc = pcAt e i.val)
    (retire : (retireScalar 4 (atIns i.val)).run m = .ok true n) :
    stepScalar.run m = .ok (some (atIns i.val)) n :=
  stepAtState (i := i) core.agrees core.board core.placed pc retire

theorem fragmentStep {e : Env} {m n : SailMachine} {s t : CPU} {i : Fin 23} {ev : Event}
    (pos : At e m s i.val) (retired : (retireScalar 4 (atIns i.val)).run m = .ok true n)
    (continues : isRetIns (atIns i.val) = false) (sem : t = cpuStep s (atIns i.val))
    (agrees : StateAgrees e.canRead n t)
    (observed : (Event.mk s.pc (s.reg 2) (accesses s (atIns i.val)) none) = ev) :
    Fragment e m s n t [ev] := by
  intro f out suffix last
  rw [← observed]
  exact GenericSailWalk.step continues (stepAt pos.core pos.pc retired) sem agrees last

theorem increment {e : Env} {i : Nat} {s : CPU} (p : s.pc = pcAt e i) :
    (cpuAdvance s 4).pc = pcAt e (i+1) := by
  rw [cpuAdvance_pc, p]
  unfold pcAt
  rw [Nat.mul_add, show addr (4 * i + 4 * 1) = addr (4 * i) + addr (4 * 1) from BitVec.ofNat_add ..,
    ← BitVec.add_assoc]

theorem displace {e : Env} {i j : Nat} {s : CPU} (p : s.pc = pcAt e i)
    (d : Addr) (h : addr (4 * i) + d = addr (4 * j)) : s.pc + d = pcAt e j := by
  rw [p, pcAt, BitVec.add_assoc, h]
  rfl

theorem Even {e : Env} {m : SailMachine} {s : CPU} {i : Fin 23}
    (p : At e m s i.val) : s.pc.toNat % 2 = 0 := by
  have atNat : s.pc.toNat = e.base.toNat + 4 * i.val := by
    rw [p.pc]
    exact pcNat (off := 4 * (i.val)) p.core.placed (by have := i.isLt; omega)
  have aligned := p.core.placed.aligned
  rw [atNat]
  omega

theorem evenTarget {e : Env} {m : SailMachine} {s : CPU} {i : Fin 23} (p : At e m s i.val)
    {d : Addr} (even : d.toNat % 2 = 0) :
    Sail.BitVec.access (s.pc + d) 0 = 0#1 := by
  have mod2 : (s.pc + d).toNat % 2 = 0 := by
    have atEven := Even p
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    omega
  have ht : (s.pc + d)[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    exact decide_eq_false (by omega)
  simp [Sail.BitVec.access, ht]

theorem liftQuiet {e : Env} {m : SailMachine} {s t : CPU} {i : Fin 23} {j : Nat}
    (pos : At e m s i.val) (retired : Retired e.canRead m s 4 (atIns i.val))
    (continues : isRetIns (atIns i.val) = false) (empty : accesses s (atIns i.val) = [])
    (sem : cpuStep s (atIns i.val) = t)
    (tpc : t.pc = pcAt e j) (memory : t.mem = s.mem)
    (keeps : ∀ r, kept r → t.reg r = s.reg r) :
    ∃ n, At e n t j ∧ Fragment e m s n t [quietEvent e i.val] := by
  obtain ⟨n, evaluated, board, h, sys⟩ := retired
  have agree : StateAgrees e.canRead n t := sem ▸ h
  refine ⟨n, ⟨⟨board, agree, pos.core.sys.trans sys,
    memory.symm ▸ pos.core.placed,
    fun r hr => (keeps r hr).trans (pos.core.keptReg r hr)⟩, tpc⟩, ?_⟩
  apply fragmentStep pos evaluated continues sem.symm agree
  exact Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), empty, rfl⟩

theorem liftALU {e : Env} {m : SailMachine} {s : CPU} {i : Fin 23}
    (pos : At e m s i.val) (retired : Retired e.canRead m s 4 (atIns i.val))
    (continues : isRetIns (atIns i.val) = false) (empty : accesses s (atIns i.val) = [])
    (dst : Reg) (v : Addr) (dead : ¬kept dst) (sem : cpuStep s (atIns i.val) = aluCpu s dst v) :
    ∃ n, At e n (aluCpu s dst v) (i.val+1) ∧
      Fragment e m s n (aluCpu s dst v) [quietEvent e i.val] := by
  apply liftQuiet pos retired continues empty sem
  · rw [aluCpu, cpuPut_pc]
    exact increment pos.pc
  · simp [aluCpu]
  · intro r hr
    have different : r ≠ dst := fun same => dead (same ▸ hr)
    exact getAluOther s r dst v different

theorem liftJump {e : Env} {m : SailMachine} {s : CPU} {i : Fin 23} {j : Nat}
    (pos : At e m s i.val) (retired : Retired e.canRead m s 4 (atIns i.val))
    (continues : isRetIns (atIns i.val) = false) (empty : accesses s (atIns i.val) = [])
    (sem : cpuStep s (atIns i.val) = {s with pc := pcAt e j}) :
    ∃ n, At e n {s with pc := pcAt e j} j ∧
      Fragment e m s n {s with pc := pcAt e j} [quietEvent e i.val] :=
  liftQuiet pos retired continues empty sem rfl rfl (fun _ _ => rfl)

open Lantern.Proofs.E1Hex
variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

def readEvent (e : Env) (i p : Nat) : Event := ⟨pcAt e i, get e.cpu 2, [⟨false, addr p, 1⟩], none⟩
theorem initialCore {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    Core e e.sail e.cpu :=
  ⟨ha.1.board ▸ ha.2.1.board, ha.1.view ▸ ha.2.1.view, fun _ _ => rfl, ha.1.placed ▸ ha.2.1.placed,
    fun _ _ => rfl⟩

theorem alignedWord (base off : Nat) (hfit : Fits (base+off) 8)
    (hal : base % 8 = 0) (hoff : off % 8 = 0) : (addr (base+off)).toNat % 8 = 0 := by
  unfold Fits at hfit
  have hword : base + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hword, Nat.add_mod, hal, hoff]

end Lantern.Proofs.RISCV64.lantern_e1_hex
