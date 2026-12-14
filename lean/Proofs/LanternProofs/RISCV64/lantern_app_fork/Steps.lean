import LanternProofs.RISCV64.lantern_app_fork.Fetch

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_app_fork

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Contract
open Lantern.Reference Lantern.Reference.AppFork
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open lantern_app_store_slot (aluCpu branchCpu alu shift branch returnInst retire_system bytePermissions)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 7000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

abbrev kept (r : Reg) : Prop := r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 10
abbrev get (s : CPU) (r : Reg) : Addr := s.reg r
abbrev put (s : CPU) (r : Reg) (v : Addr) : CPU := cpuPut s r v

@[simp] theorem getAluSame (s : CPU) (r : Reg) (v : Addr) (hn : r ≠ 0) :
    get (aluCpu s r v) r = v := by
  unfold get aluCpu
  rw [cpuPut_reg, ite_eq_right hn, ite_eq_left rfl]

@[simp] theorem getAluOther (s : CPU) (r d : Reg) (v : Addr) (hne : r ≠ d) :
    get (aluCpu s d v) r = get s r := by
  unfold get aluCpu
  rw [cpuPut_reg, ite_eq_right hne, cpuAdvance_reg]
  split
  · rename_i hz; subst r; rfl
  · rfl

@[simp] theorem getBranch (s : CPU) (r : Reg) (pc : Addr) :
    get {s with pc := pc} r = get s r := rfl

def pcAt (e : Env) (i : Nat) : Addr := e.base + addr (4 * i)
def quietEvent (e : Env) (i : Nat) : Event := ⟨pcAt e i, get e.cpu 2, [], none⟩

structure Core (e : Env) (p : Preset) (m : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  sys : SystemRegistersAgree e.sail m
  placed : Placed p e.canRead e.base s.mem
  keptReg : ∀ r, kept r → s.reg r = e.cpu.reg r

structure At (e : Env) (p : Preset) (m : SailMachine) (s : CPU) (i : Nat) : Prop where
  core : Core e p m s
  pc : s.pc = pcAt e i

def Retired (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) (i : instruction) : Prop :=
  ∃ m', (retireScalar 4 i).run m = .ok true m' ∧ ScalarBoard m' ∧
    StateAgrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

def Fragment (e : Env) (m : SailMachine) (s : CPU) (n : SailMachine) (t : CPU)
    (log : List Event) : Prop :=
  ∀ f out suffix, SailWalk e.canRead n t f out suffix →
    SailWalk e.canRead m s f out (log ++ suffix)

theorem fragmentAppend {e : Env} {m n last : SailMachine} {s t u : CPU}
    {head tail : List Event} (left : Fragment e m s n t head)
    (right : Fragment e n t last u tail) : Fragment e m s last u (head ++ tail) := by
  intro f out suffix hw
  simpa only [List.append_assoc] using left _ _ _ (right _ _ _ hw)

theorem stepAtState {e : Env} {p : Preset} {m n : SailMachine} {s : CPU} {i : Fin 13}
    (agree : StateAgrees e.canRead m s) (board : ScalarBoard m)
    (placed : Placed p e.canRead e.base s.mem) (pc : s.pc = pcAt e i.val)
    (retire : (retireScalar 4 (atIns p i.val)).run m = .ok true n) :
    stepScalar.run m = .ok (some (atIns p i.val)) n :=
  step32 agree board placed (4 * (i.val : Nat)) (by omega) (by have := i.isLt; omega)
    pc _ (notCompressed p i) (decodeAt p m board i) retire

theorem stepAt {e : Env} {p : Preset} {m n : SailMachine} {s : CPU} {i : Fin 13}
    (core : Core e p m s) (pc : s.pc = pcAt e i.val)
    (retire : (retireScalar 4 (atIns p i.val)).run m = .ok true n) :
    stepScalar.run m = .ok (some (atIns p i.val)) n :=
  stepAtState (i := i) core.agrees core.board core.placed pc retire

theorem fragmentStep {e : Env} {p : Preset} {m n : SailMachine} {s t : CPU} {i : Fin 13} {ev : Event}
    (pos : At e p m s i.val) (retired : (retireScalar 4 (atIns p i.val)).run m = .ok true n)
    (continues : isRetIns (atIns p i.val) = false) (sem : t = cpuStep s (atIns p i.val))
    (agrees : StateAgrees e.canRead n t)
    (observed : (Event.mk s.pc (s.reg 2) (accesses s (atIns p i.val)) none) = ev) :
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

theorem Even {e : Env} {p : Preset} {m : SailMachine} {s : CPU} {i : Fin 13}
    (p : At e p m s i.val) : s.pc.toNat % 2 = 0 := by
  have atNat : s.pc.toNat = e.base.toNat + 4 * i.val := by
    rw [p.pc]
    exact pcNat (off := 4 * (i.val)) p.core.placed (by have := i.isLt; omega)
  have aligned := p.core.placed.aligned
  rw [atNat]
  omega

theorem evenTarget {e : Env} {p : Preset} {m : SailMachine} {s : CPU} {i : Fin 13} (p : At e p m s i.val)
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

theorem liftQuiet {e : Env} {p : Preset} {m : SailMachine} {s t : CPU} {i : Fin 13} {j : Nat}
    (pos : At e p m s i.val) (retired : Retired e.canRead m s (atIns p i.val))
    (continues : isRetIns (atIns p i.val) = false) (empty : accesses s (atIns p i.val) = [])
    (sem : cpuStep s (atIns p i.val) = t)
    (tpc : t.pc = pcAt e j) (memory : t.mem = s.mem)
    (keeps : ∀ r, kept r → t.reg r = s.reg r) :
    ∃ n, At e p n t j ∧ Fragment e m s n t [quietEvent e i.val] := by
  obtain ⟨n, evaluated, board, h, sys⟩ := retired
  have agree : StateAgrees e.canRead n t := sem ▸ h
  refine ⟨n, ⟨⟨board, agree, pos.core.sys.trans sys,
    memory.symm ▸ pos.core.placed,
    fun r hr => (keeps r hr).trans (pos.core.keptReg r hr)⟩, tpc⟩, ?_⟩
  apply fragmentStep pos evaluated continues sem.symm agree
  exact Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), empty, rfl⟩

theorem liftALU {e : Env} {p : Preset} {m : SailMachine} {s : CPU} {i : Fin 13}
    (pos : At e p m s i.val) (retired : Retired e.canRead m s (atIns p i.val))
    (continues : isRetIns (atIns p i.val) = false) (empty : accesses s (atIns p i.val) = [])
    (dst : Reg) (v : Addr) (dead : ¬kept dst) (sem : cpuStep s (atIns p i.val) = aluCpu s dst v) :
    ∃ n, At e p n (aluCpu s dst v) (i.val+1) ∧
      Fragment e m s n (aluCpu s dst v) [quietEvent e i.val] := by
  apply liftQuiet pos retired continues empty sem
  · rw [aluCpu, cpuPut_pc]
    exact increment pos.pc
  · simp [aluCpu]
  · intro r hr
    have different : r ≠ dst := fun same => dead (same ▸ hr)
    exact getAluOther s r dst v different

theorem liftJump {e : Env} {p : Preset} {m : SailMachine} {s : CPU} {i : Fin 13} {j : Nat}
    (pos : At e p m s i.val) (retired : Retired e.canRead m s (atIns p i.val))
    (continues : isRetIns (atIns p i.val) = false) (empty : accesses s (atIns p i.val) = [])
    (sem : cpuStep s (atIns p i.val) = {s with pc := pcAt e j}) :
    ∃ n, At e p n {s with pc := pcAt e j} j ∧
      Fragment e m s n {s with pc := pcAt e j} [quietEvent e i.val] :=
  liftQuiet pos retired continues empty sem rfl rfl (fun _ _ => rfl)


def readEvent (e : Env) (i p : Nat) : Event := ⟨pcAt e i, get e.cpu 2, [⟨false, addr p, 8⟩], none⟩

theorem loadWord {e : Env} {p : Preset} {m : SailMachine} {s : CPU} {i : Fin 13}
    (pos : At e p m s i.val) (src dst : Reg) (loc : Nat)
    (shown : atIns p i.val = load src dst) (where_ : s.reg src = addr loc)
    (fits : Fits loc 8) (hal : (addr loc).toNat % 8 = 0)
    (win : RAMWindow (addr loc) 8) (perm : canReadSpan e.canRead (addr loc) 8 = true)
    (dead : ¬kept dst) :
    ∃ n, At e p n (aluCpu s dst (addr (u64At s.mem loc))) (i.val+1) ∧
      Fragment e m s n (aluCpu s dst (addr (u64At s.mem loc))) [readEvent e i.val loc] := by
  have location : s.reg src + (0#12).signExtend 64 = addr loc := by rw [where_]; simp
  obtain ⟨n, retired, board, agrees, sys⟩ :=
    lantern_app_store_slot.retire_load_8 m s pos.core.agrees pos.core.board 4 src dst 0
      (location.symm ▸ win) (location.symm ▸ hal) (location.symm ▸ perm)
  let t := aluCpu s dst (addr (u64At s.mem loc))
  have hread : read64Mem s.mem (s.reg src + (0#12).signExtend 64) = addr (u64At s.mem loc) := by
    rw [location, read64Mem_eq_ofNat_u64At s.mem loc fits]
  have sem : cpuStep s (atIns p i.val) = t := by
    rw [shown]
    change aluCpu s dst (read64Mem s.mem (s.reg src + (0#12).signExtend 64)) = t
    rw [hread]
  have agree : StateAgrees e.canRead n t := by
    change StateAgrees e.canRead n (aluCpu s dst (read64Mem s.mem (s.reg src + (0#12).signExtend 64))) at agrees
    rw [hread] at agrees; exact agrees
  refine ⟨n, ⟨⟨board, agree, pos.core.sys.trans sys, ?_, ?_⟩, ?_⟩, ?_⟩
  · simpa only [aluCpu, cpuPut_mem, cpuAdvance_mem] using pos.core.placed
  · intro r hr
    have hne : r ≠ dst := fun he => dead (he ▸ hr)
    exact (getAluOther s r dst _ hne).trans (pos.core.keptReg r hr)
  · rw [aluCpu, cpuPut_pc]; exact increment pos.pc
  · apply fragmentStep pos (by rwa [shown]) (by rw [shown]; rfl) sem.symm agree
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), ?_, rfl⟩
    rw [shown]; change [DataAccess.mk false (s.reg src + (0#12).signExtend 64) 8] = _
    rw [location]

theorem retireBgeu (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s (branch x y imm .BGEU) := by
  let next := setNextPC m (cpuAdvance s 4).pc
  let cond := decide ((s.reg y).toNat ≤ (s.reg x).toNat)
  let target := s.pc + imm.signExtend 64
  have he := run_BTYPE_BGEU next s (h.regs.next _) (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
  have hx : (executeSupported (branch x y imm .BGEU)).run next =
      .ok (.Retire_Success ()) (if cond then setNextPC next target else next) := by
    by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simpa [cond, hc, target] using he
  obtain ⟨n, hr, hb, ha⟩ := retire_branch m s h b 4 _ cond target hx
  refine ⟨n, hr, hb, ?_, ?_⟩
  · by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;>
      simpa [cpuStep, branchCpu, cond, target, hc] using ha
  · by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat
    · have hx' : (executeSupported (branch x y imm .BGEU)).run next =
          .ok (.Retire_Success ()) (setNextPC next target) := by simpa [cond, hc] using hx
      exact retire_system h hx' (lookup_setNextPC _ _) hr
        ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))
    · have hx' : (executeSupported (branch x y imm .BGEU)).run next =
          .ok (.Retire_Success ()) next := by simpa [cond, hc] using hx
      exact retire_system h hx' (lookup_setNextPC _ _) hr (SystemRegistersAgree.setNextPC m _)

theorem retireJump (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s jump := by
  let next := setNextPC m (cpuAdvance s 4).pc
  let target := s.pc + (-20#21).signExtend 64
  have hx : (executeSupported jump).run next = .ok (.Retire_Success ()) (setNextPC next target) := by
    have he := run_JAL next s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 0 (-20#21) _ (lookup_setNextPC m _) (by decide) hp
    simpa [jump, writeGpr, target] using he
  have he : (executeSupported jump).run next =
      .ok (.Retire_Success ()) (if true then setNextPC next target else next) := hx
  obtain ⟨n, hr, hb, ha⟩ := retire_branch m s h b 4 jump true target he
  refine ⟨n, hr, hb, ha, retire_system h hx (lookup_setNextPC _ _) hr ?_⟩
  exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _)

end Lantern.Proofs.RISCV64.lantern_app_fork
