import LanternProofs.RISCV64.RlpHeader.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.RlpHeader

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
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

variable {preset : Bool}

structure Core (preset : Bool) (e : Env) (m : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  sys : SystemRegistersAgree e.sail m
  placed : Placed preset e.canRead e.base s.mem
  keptReg : ∀ r, kept r → s.reg r = e.cpu.reg r

structure At (preset : Bool) (e : Env) (m : SailMachine) (s : CPU) (i : Nat) : Prop where
  core : Core preset e m s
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

theorem stepAtState {e : Env} {m n : SailMachine} {s : CPU} {i : Fin 19}
    (agree : StateAgrees e.canRead m s) (board : ScalarBoard m)
    (placed : Placed preset e.canRead e.base s.mem) (pc : s.pc = pcAt e i.val)
    (retire : (retireScalar 4 (atIns preset i.val)).run m = .ok true n) :
    stepScalar.run m = .ok (some (atIns preset i.val)) n :=
  step32 agree board placed (4 * (i.val : Nat)) (by omega) (by have := i.isLt; omega)
    pc _ (notCompressed preset i) (decodeAt preset m board i) retire

theorem stepAt {e : Env} {m n : SailMachine} {s : CPU} {i : Fin 19}
    (core : Core preset e m s) (pc : s.pc = pcAt e i.val)
    (retire : (retireScalar 4 (atIns preset i.val)).run m = .ok true n) :
    stepScalar.run m = .ok (some (atIns preset i.val)) n :=
  stepAtState (i := i) core.agrees core.board core.placed pc retire

theorem fragmentStep {e : Env} {m n : SailMachine} {s t : CPU} {i : Fin 19} {ev : Event}
    (pos : At preset e m s i.val) (retired : (retireScalar 4 (atIns preset i.val)).run m = .ok true n)
    (continues : isRetIns (atIns preset i.val) = false) (sem : t = cpuStep s (atIns preset i.val))
    (agrees : StateAgrees e.canRead n t)
    (observed : (Event.mk s.pc (s.reg 2) (accesses s (atIns preset i.val)) none) = ev) :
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

theorem Even {e : Env} {m : SailMachine} {s : CPU} {i : Fin 19}
    (p : At preset e m s i.val) : s.pc.toNat % 2 = 0 := by
  have atNat : s.pc.toNat = e.base.toNat + 4 * i.val := by
    rw [p.pc]
    exact pcNat (off := 4 * (i.val)) p.core.placed (by have := i.isLt; omega)
  have aligned := p.core.placed.aligned
  rw [atNat]
  omega

theorem evenTarget {e : Env} {m : SailMachine} {s : CPU} {i : Fin 19} (p : At preset e m s i.val)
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

theorem liftQuiet {e : Env} {m : SailMachine} {s t : CPU} {i : Fin 19} {j : Nat}
    (pos : At preset e m s i.val) (retired : Retired e.canRead m s 4 (atIns preset i.val))
    (continues : isRetIns (atIns preset i.val) = false) (empty : accesses s (atIns preset i.val) = [])
    (sem : cpuStep s (atIns preset i.val) = t)
    (tpc : t.pc = pcAt e j) (memory : t.mem = s.mem)
    (keeps : ∀ r, kept r → t.reg r = s.reg r) :
    ∃ n, At preset e n t j ∧ Fragment e m s n t [quietEvent e i.val] := by
  obtain ⟨n, evaluated, board, h, sys⟩ := retired
  have agree : StateAgrees e.canRead n t := sem ▸ h
  refine ⟨n, ⟨⟨board, agree, pos.core.sys.trans sys,
    memory.symm ▸ pos.core.placed,
    fun r hr => (keeps r hr).trans (pos.core.keptReg r hr)⟩, tpc⟩, ?_⟩
  apply fragmentStep pos evaluated continues sem.symm agree
  exact Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), empty, rfl⟩

theorem liftALU {e : Env} {m : SailMachine} {s : CPU} {i : Fin 19}
    (pos : At preset e m s i.val) (retired : Retired e.canRead m s 4 (atIns preset i.val))
    (continues : isRetIns (atIns preset i.val) = false) (empty : accesses s (atIns preset i.val) = [])
    (dst : Reg) (v : Addr) (dead : ¬kept dst) (sem : cpuStep s (atIns preset i.val) = aluCpu s dst v) :
    ∃ n, At preset e n (aluCpu s dst v) (i.val+1) ∧
      Fragment e m s n (aluCpu s dst v) [quietEvent e i.val] := by
  apply liftQuiet pos retired continues empty sem
  · rw [aluCpu, cpuPut_pc]
    exact increment pos.pc
  · simp [aluCpu]
  · intro r hr
    have different : r ≠ dst := fun same => dead (same ▸ hr)
    exact getAluOther s r dst v different

theorem liftJump {e : Env} {m : SailMachine} {s : CPU} {i : Fin 19} {j : Nat}
    (pos : At preset e m s i.val) (retired : Retired e.canRead m s 4 (atIns preset i.val))
    (continues : isRetIns (atIns preset i.val) = false) (empty : accesses s (atIns preset i.val) = [])
    (sem : cpuStep s (atIns preset i.val) = {s with pc := pcAt e j}) :
    ∃ n, At preset e n {s with pc := pcAt e j} j ∧
      Fragment e m s n {s with pc := pcAt e j} [quietEvent e i.val] :=
  liftQuiet pos retired continues empty sem rfl rfl (fun _ _ => rfl)

open Lantern.Proofs.RlpHeader
variable {forward : Bool} {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

theorem headerFit {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) {d : Nat}
    (hd : d+8 ≤ 16) : Fits (a.view+d) 8 := by
  have := he.viewFits
  unfold Fits at *
  omega

def readEvent (e : Env) (i p : Nat) : Event := ⟨pcAt e i, get e.cpu 2, [⟨false, addr p, 8⟩], none⟩
theorem initialCore {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted forward e m a) :
    Core forward e e.sail e.cpu :=
  ⟨ha.1.board ▸ ha.2.1.board, ha.1.view ▸ ha.2.1.view, fun _ _ => rfl, ha.1.placed ▸ ha.2.1.placed,
    fun _ _ => rfl⟩

theorem alignedWord (base off : Nat) (hfit : Fits (base+off) 8)
    (hal : base % 8 = 0) (hoff : off % 8 = 0) : (addr (base+off)).toNat % 8 = 0 := by
  unfold Fits at hfit
  have hword : base + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hword, Nat.add_mod, hal, hoff]

theorem loadWord {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted forward e ref a) {m : SailMachine} {s : CPU} {i : Fin 19}
    (pos : At forward e m s i.val) (same : s.mem = e.cpu.mem) (view : get s 10 = addr a.view) (dst off : Nat) (imm : BitVec 12)
    (shown : atIns forward i.val = load (BitVec.ofNat 5 dst) imm)
    (encoded : imm.signExtend 64 = addr off)
    (fits : off+8 ≤ 16) (hal : off % 8 = 0)
    (allowed : ∀ j < 8, readable ref a (addr (a.view+off) + addr j)) (dead : ¬kept (BitVec.ofNat 5 dst)) :
    ∃ n, At forward e n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off)))) (i.val+1) ∧
      Fragment e m s n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off))))
        [readEvent e i.val (a.view+off)] := by
  have location : s.reg 10 + imm.signExtend 64 = addr (a.view+off) := by
    rw [encoded, show s.reg 10 = get s 10 from rfl, view]
    exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 10 + imm.signExtend 64) 8 := by
    rw [location, show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset fits
  have fit := headerFit he fits
  have perm : canReadSpan e.canRead (s.reg 10 + imm.signExtend 64) 8 = true := by
    rw [location]
    exact bytePermissions (fun j hj => ha.2.1.readPerm _ (allowed j hj))
  obtain ⟨n, retired, board, agrees, sys⟩ :=
    retireLoad m s pos.core.agrees pos.core.board _ imm win
      (location.symm ▸ alignedWord _ _ fit he.viewAligned hal) perm
  let t := aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off)))
  have sem : cpuStep s (atIns forward i.val) = t := by
    rw [shown]
    change aluCpu s _ (read64Mem s.mem (s.reg 10 + imm.signExtend 64)) = t
    rw [location]
    have memory : s.mem = ref := by
      funext q
      exact (congrFun same q).trans (ha.2.1.memory q)
    rw [memory, read64Mem_eq_ofNat_u64At ref _ fit]
  have heval : (retireScalar 4 (atIns forward i.val)).run m = .ok true n := by rwa [shown]
  have hagrees : StateAgrees e.canRead n t := by rw [← sem, shown]; exact agrees
  have memorySame : t.mem = s.mem := by simp [t, aluCpu]
  have hkept : ∀ r, kept r → t.reg r = s.reg r := by
    intro r hr
    have ne : r ≠ BitVec.ofNat 5 dst := fun eq => dead (eq ▸ hr)
    exact getAluOther s r (BitVec.ofNat 5 dst) _ ne
  refine ⟨n, ⟨⟨board, hagrees, pos.core.sys.trans sys, memorySame.symm ▸ pos.core.placed,
    fun r hr => (hkept r hr).trans (pos.core.keptReg r hr)⟩, ?_⟩, ?_⟩
  · rw [aluCpu, cpuPut_pc]
    exact increment pos.pc
  · refine fragmentStep pos heval (by rw [shown]; rfl) sem.symm hagrees ?_
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), ?_, rfl⟩
    rw [shown]
    change [DataAccess.mk false (s.reg 10 + imm.signExtend 64) 8] = _
    rw [location]

def written (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, get e.cpu 2, [⟨true, addr p, 8⟩], none⟩

theorem saveWord (he : Entry ref a) (ha : admitted forward e ref a) {i : Fin 19}
    (pos : At forward e b s i.val) (src : Reg) (d : Nat) (imm : BitVec 12)
    (op : atIns forward i.val = store src imm) (eq : imm.signExtend 64 = addr d)
    (le : d + 8 ≤ 24) (al : d % 8 = 0) (value : Nat) (lt : value < 2^64)
    (val : get s src = addr value) :
    ∃ n t, At forward e n t (i.val+1) ∧ t.reg = s.reg ∧ Store s.mem t.mem (a.out+d) value ∧
      Fragment e b s n t [written e i.val (a.out+d)] := by
  have fit := outFit he le
  have pointer : s.reg 11 = addr a.out :=
    (pos.core.keptReg 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))
  have loc : s.reg 11 + imm.signExtend 64 = addr (a.out+d) := by
    rw [eq,pointer];exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 11 + imm.signExtend 64) 8 := by
    rw [eq,pointer];exact ha.2.2.2.offset le
  have hal : (s.reg 11 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [loc];exact alignedWord _ _ fit he.outAligned al
  have retired : Retired e.canRead b s 4 (atIns forward i.val) := by
    rw [op];exact retire_store_8 b s pos.core.agrees pos.core.board 4 src 11 imm win hal
  obtain ⟨n,run,board,ag,sys⟩ := retired
  have step := stepAtState (i := i) pos.core.agrees pos.core.board pos.core.placed pos.pc run
  let t := {cpuAdvance s 4 with mem := store64Mem s.mem (addr (a.out+d)) (addr value)}
  have sem : cpuStep s (atIns forward i.val) = t := by
    rw [op]
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11 + imm.signExtend 64) (get s src)} = _
    rw [loc,val]
  rw [sem] at ag
  have st : Store s.mem t.mem (a.out+d) value :=
    ⟨⟨lt,(u64At_store64Mem _ _ _ fit).trans (Nat.mod_eq_of_lt lt)⟩,store64Mem_outside _ _ _ fit⟩
  have placed : Placed forward e.canRead e.base t.mem := by
    refine ⟨pos.core.placed.window,pos.core.placed.aligned,?_,pos.core.placed.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      unfold image Within
      rw [pcNat pos.core.placed hj,ha.1.size];omega
    exact (st.outside _ (fun hw => ha.2.1.dataApart _ (inOut le _ hw) hi)).trans (pos.core.placed.loaded j hj)
  refine ⟨n,t,⟨⟨board,ag,pos.core.sys.trans sys,placed,pos.core.keptReg⟩,increment pos.pc⟩,rfl,st,?_⟩
  have ev : (⟨s.pc,s.reg 2,accesses s (atIns forward i.val),none⟩ : Event) = written e i.val (a.out+d) := by
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc,pos.core.keptReg _ (by decide),?_,rfl⟩
    rw [op];change [DataAccess.mk true (s.reg 11 + imm.signExtend 64) 8] = _
    rw [loc]
  intro f out tail walk
  rw [← ev]
  exact .step (by rw [op];rfl) step sem.symm ag walk


end Lantern.Proofs.RISCV64.RlpHeader
