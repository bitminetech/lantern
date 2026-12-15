import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.AppPath.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.AppPath

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppPath
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireBne retireBltu mulOp mulhuOp retireSll retireAdd alu)

theorem advanceAt {s : CPU} {base : Addr} {i : Nat} (h : s.pc = base + addr i) (n : Nat) :
    (cpuAdvance s n).pc = base + addr (i + n) := by rw [cpuAdvance_pc, h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem putOther (s : CPU) (bytes : Nat) (rd r : Reg) (v : Addr) (h : r ≠ rd) :
    (cpuPut (cpuAdvance s bytes) rd v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr : r = 0
  · subst r; rfl
  · have hz : r ≠ 0#5 := hr
    simp [hz, h]

theorem putSelf (s : CPU) (bytes : Nat) (rd : Reg) (v : Addr) (h : rd ≠ 0) :
    (cpuPut (cpuAdvance s bytes) rd v).reg rd = v := by
  have hz : rd ≠ 0#5 := h
  rw [cpuPut_reg]
  simp [hz]

def pcAt (e : Env) (i : Nat) : Addr := e.base + addr i
private theorem toNext {e : Env} {m n : SailMachine} {s t : CPU} {i : instruction}
    (step : stepScalar.run m = .ok (some i) n) (ag : StateAgrees e.canRead n t)
    (ht : cpuStep s i = t) (nr : isRetIns i = false) {ev : Event}
    (obs : (⟨s.pc, s.reg 2, accesses s i, none⟩ : Event) = ev)
    {mf sf es} (rest : SailWalk e.canRead n t mf sf es) :
    SailWalk e.canRead m s mf sf (ev :: es) := by
  rw [← obs]
  exact .step nr step ht.symm ag rest

private theorem avoid : ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
    BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 10 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 5 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n off : Nat) (v : Nat) (mem : u64At s.mem (p+off) = v)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off)) :
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr v)
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro i dest
  have fit : Fits (p + off) 8 := by
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg base + imm.signExtend 64) 8 := by
    rw [ptr,show addr (p+off) = addr p + addr off from BitVec.ofNat_add ..]
    exact ram.offset ok
  have hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p + off < 2^64)]
    omega
  have hr : canReadSpan e.canRead (s.reg base + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (read _ (addr_within_sub hf ok hj)))
  obtain ⟨u2, rt, bv, av, sys⟩ := NodeForkLimit.retire_load_8 u s ag bd 4 base rd imm win hal hr
  have val : read64Mem s.mem (s.reg base + imm.signExtend 64) = addr v := by
    rw [ptr, read64Mem_eq_ofNat_u64At s.mem _ fit,mem]
  refine ⟨u2, rt, bv, ?_, sys, ?_, ?_⟩
  · unfold dest
    rw [← val]
    exact av
  · unfold dest
    rw [← val]
    rfl
  · exact congrArg (fun p => [DataAccess.mk false p 8]) ptr


private structure Ready (e : Env) (p : Preset) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 14 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Preset}

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e p i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ Post m a (f.cpu.reg 10).toNat f.cpu.mem

def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨true,addr p,8⟩],none⟩

private def Fragment (e : Env) (u : SailMachine) (s : CPU)
    (v : SailMachine) (t : CPU) (ev : Event) :=
  (∀ mf sf es, SailWalk e.canRead v t mf sf es → SailWalk e.canRead u s mf sf (ev :: es)) ∧
    SystemRegistersAgree u v

variable {e : Env} {u v : SailMachine} {s t : CPU} {k : Nat} {ev : Event}
  {m : Lantern.Reference.Memory} {a : Args}

private theorem Fragment.pre (frag : Fragment e u s v t ev) {log : List Event}
    (run : Runs e m a v t log) : Runs e m a u s (ev :: log) := by
  obtain ⟨f,walk,returned,sys,post⟩ := run
  exact ⟨f,frag.1 _ _ _ walk,returned,frag.2.trans sys,post⟩

private theorem Ready.unchanged (h : Ready e p k u s) (r : Reg)
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 14 ∧ r ≠ 17 ∧ r ≠ 16 ∧ r ≠ 12 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ length p) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ length p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 14 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ length p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst  = 28 ∨ dst = 14 ∨ dst = 17 ∨ dst  = 16 ∨ dst = 12 ∨ dst = 30 ∨ dst = 31)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e p (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31)

private theorem read (ha : admitted e m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ length a.preset)
    (base : Reg) (p n off : Nat) (v : Nat) (mem : u64At s.mem (p+off) = v)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd  = 28 ∨ rd = 14 ∨ rd = 17 ∨ rd  = 16 ∨ rd = 12 ∨ rd = 30 ∨ rd = 31)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr v)
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.preset (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off v mem hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ length a.preset)
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (publish src base off)) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e k p) ∧ Ready e a.preset (k+4) v dest ∧ Write s.mem p val post := by
  intro post dest
  have aligned : (addr p).toNat % 8 = 0 := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64)]
    exact hal
  have rt : Retired e.canRead u s 4 (publish src base off) :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 src base off (ptr.symm ▸ ram) (ptr.symm ▸ aligned)
  have cpu : cpuStep s (publish src base off) = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + off.signExtend 64) (s.reg src) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s (publish src base off),none⟩ : Event) = writeLog e k p :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 8]) ptr,rfl⟩
  have frame : ∀ q, ¬Within p 8 q → post q = s.mem q := store64Mem_outside _ _ _ hf
  have code : Placed a.preset e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have hw := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun w => ha.2.1.dataApart _ (allow _ w) hi)).trans (h.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 h even lim _ wide dec rt rfl cpu obs (j := k+4)
    (advanceAt (s := s) (i := k) h.pc 4) code h.saved
  exact ⟨v,frag,rdy,⟨hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,frame⟩


private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ length p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



set_option maxHeartbeats 1800000
private theorem closeWide (ha : admitted e m a) (h : Ready e p k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+4 ≤ length p)
    (wide : isRVC (half p k) = false) (dec : Dec32 p u k wideRet) :
    Runs e m a u s [quiet e k] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireWide u s h.agree h.board even
  have step := step32 h.agree h.board h.code k evenK lim h.pc wideRet wide dec rt
  let final : Final := ⟨v,cpuStep s wideRet⟩
  have obs : (⟨s.pc,s.reg 2,accesses s wideRet,none⟩ : Event) = quiet e k := by
    rw [h.pc,h.sp];rfl
  refine ⟨final,?_,⟨?_,?_⟩,sys,ok⟩
  · rw [← obs]
    exact .last rfl step rfl ag
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,h.unchanged 1 (by decide)]
  · intro r hr
    apply h.unchanged
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩





private theorem window {b p len : Nat} (ram : RAMWindow (addr p) len)
    (l : p ≤ b) (lim : b+8 ≤ p+len) : RAMWindow (addr b) 8 := by
  have h := ram.offset (show b-p+8 ≤ len by omega)
  rw [← BitVec.ofNat_add,show p+(b-p) = b by omega] at h
  exact h

private theorem finish (ha : admitted e m a) (h : Ready e p k u s) (ok : Post m a 0 s.mem)
    (even : k%2 = 0) (lim : k+8 ≤ length p) (wide : isRVC (half p k) = false)
    (wide' : isRVC (half p (k+4)) = false) (zero : Dec32 p u k (addi 10 0 0))
    (ret : ∀ v, ScalarBoard v → Dec32 p v (k+4) wideRet) :
    Runs e m a u s [quiet e k,quiet e (k+4)] := by
  obtain ⟨v,t,hv⟩ := setReg h even (by omega) _ wide zero
    (retireAddi _ _ h.agree h.board _ _ _) rfl 10 0 (by decide) rfl
    (ev := quiet e k) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact t.pre (closeWide ha hv (by rw [putSelf _ _ _ _ (by decide)];exact ok)
    (by omega) lim wide' (ret v hv.board))


def rb (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,1⟩],none⟩
def wb (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨true,addr p,1⟩],none⟩

private theorem retireByte {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base src : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 8
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 1)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem a v } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨hexec, hboard', hram'⟩ :=
    execute_STORE1_RAM next s base src imm boardNext regsNext ramNext win
  let written := putByte next a.toNat v
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [putByte_regs]; exact lookup_setNextPC m _)]
  · exact hboard'.of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨(regsNext.setPC pc).pc, (regsNext.setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

  · apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    apply (SystemRegistersAgree.setPC written pc r hr).trans
    exact congrArg (fun regs => regs.get? r) (putByte_regs next a.toNat v)



private structure Moving (e : Env) (m : Memory) (a : Args)
    (n left : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a.preset 52 u s
  source : s.reg 10 = addr (cursor a n)
  ptr : s.reg 14 = addr (a.path+n)
  counter : s.reg 5 = addr left
  name : s.reg 12 = addr (leaf a)
  cutoff : s.reg 7 = addr (a.len+1)
  done : Progress m a s.mem n


def prepareLog (e : Env) (a : Args) (n : Nat) (l : List Event) :=
  quiet e 52 :: (if n = a.size then quiet e 68 :: quiet e 72 :: l
  else rb e 56 (cursor a n) :: quiet e 60 :: quiet e 64 :: l)

private theorem prepare (he : Entry m a) (ha : admitted e m a)
    {n left : Nat} (h : Moving e m a n left u s) (hi : n < count a) (le : n+left = count a) :
    ∃ w t, Ready e a.preset 76 w t ∧ t.reg 10 = addr (cursor a (n+1)) ∧
      t.reg 14 = addr (a.path+n) ∧ t.reg 5 = addr left ∧ t.reg 12 = addr (leaf a) ∧
      t.reg 7 = addr (a.len+1) ∧ Progress m a t.mem n ∧ t.reg 28 = (item m a n).zeroExtend 64 ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (prepareLog e a n l) := by
  have H := h.ready
  let next := if n = a.size then 68 else 56
  have cpu : cpuStep s (br 5 7 16 .BEQ) = {s with pc := pcAt e next} := by
    change (if decide (s.reg 5 = s.reg 7) then
      {s with pc := s.pc + (16 : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    have taken : s.pc + (16 : BitVec 13).signExtend 64 = pcAt e 68 := by
      rw [H.pc,pcAt,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,h.counter,h.cutoff,separator he le (by omega),next,taken]
    split
    · rfl
    · exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) H.pc 4)
  obtain ⟨v,f0,V⟩ := branch H (by decide) (by unfold length;decide) (br 5 7 16 .BEQ)
    (by cases a.preset <;> decide) (decode52 _ _ H.board)
    (NodeStreamList.retireBeq _ _ H.agree H.board 5 7 16 (by decide)
      (H.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  let b := {s with pc := pcAt e next}
  have B : Ready e a.preset next v b := V
  unfold next at B
  by_cases eq : n = a.size
  · rw [ite_eq_left eq] at B
    obtain ⟨w,f1,W⟩ := setReg (s := b) B (by decide) (by unfold length;decide) (addi 28 0 47)
      (by cases a.preset <;> decide) (decode68 _ _ B.board) (retireAddi _ _ B.agree B.board _ _ _)
      rfl 28 (addr 47) (by decide) rfl (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩)
    let c := cpuPut (cpuAdvance b 4) 28 (addr 47)
    obtain ⟨z,f2,Z⟩ := setReg (s := c) W (by decide) (by unfold length;decide) (addi 10 12 0)
      (by cases a.preset <;> decide) (decode72 _ _ W.board) (retireAddi _ _ W.agree W.board _ _ _)
      rfl 10 (addr (leaf a)) (by decide) (by
        change cpuPut _ 10 (c.reg 12 + 0#64) = _
        rw [show c.reg 12 = b.reg 12 from putOther _ _ _ _ _ (by decide),BitVec.add_zero,
          show b.reg 12 = addr (leaf a) from h.name])
      (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨W.pc,W.sp,rfl,rfl⟩)
    let t := cpuPut (cpuAdvance c 4) 10 (addr (leaf a))
    refine ⟨z,t,Z,?_,?_,?_,?_,?_,h.done,?_,?_⟩
    · rw [eq,cursor_sep];exact putSelf _ _ _ _ (by decide)
    · simp (config := {decide := true}) only [t,c,putOther];exact h.ptr
    · simp (config := {decide := true}) only [t,c,putOther];exact h.counter
    · simp (config := {decide := true}) only [t,c,putOther];exact h.name
    · simp (config := {decide := true}) only [t,c,putOther];exact h.cutoff
    · simp (config := {decide := true}) only [t,c,putOther,putSelf,item,ite_eq_left eq]
    · intro l rest;rw [prepareLog,ite_eq_left eq];exact f0.pre (f1.pre (f2.pre rest))
  · rw [ite_eq_right eq] at B
    have source : b.reg 10 = addr (cursor a n) := h.source
    let p := addr (cursor a n)
    have loc : b.reg 10 + (0 : BitVec 12).signExtend 64 = p := by
      rw [source];exact BitVec.add_zero _
    have perm : e.canRead p 1 = true :=
      ha.2.1.readPerm _ (permissionAt he hi eq)
    have win : RAMWindow (b.reg 10 + (0 : BitVec 12).signExtend 64) 1 :=
      loc.symm ▸ ha.1.readableRAM _ perm
    have allowed : canReadSpan e.canRead (b.reg 10 + (0 : BitVec 12).signExtend 64) 1 = true := by
      rw [loc];simp [canReadSpan,perm]
    have run := execute_LOAD1_RAM (setNextPC v (cpuAdvance b 4).pc) b 10 28 0 true
      (B.board.of_system (SystemRegistersAgree.setNextPC v _)) (B.agree.regs.next _)
      (B.agree.ram.of_mem_eq rfl) win allowed
    obtain ⟨v1,rt,bd,ag,sys⟩ := AppSpace.retireGpr B.agree B.board 4 octet 28 _ run
    have rd : Retired e.canRead v b 4 octet := ⟨v1,rt,bd,ag,sys⟩
    let t := cpuPut (cpuAdvance b 4) 28 ((b.mem p).zeroExtend 64)
    obtain ⟨v,f1,V⟩ := setReg B (by decide) (by unfold length;decide) octet
      (by cases a.preset <;> decide) (decode56 _ _ B.board) rd rfl 28
      ((b.mem p).zeroExtend 64) (by decide) (by
        change cpuPut _ 28 ((b.mem (b.reg 10 + (0 : BitVec 12).signExtend 64)).zeroExtend 64) = _
        rw [loc])
      (ev := rb e 56 (cursor a n)) (Event.mk.injEq .. |>.mpr
        ⟨B.pc,B.sp,congrArg (fun x => [DataAccess.mk false x 1]) loc,rfl⟩)

    obtain ⟨w,f2,W⟩ := setReg (s := t) V (by decide) (by unfold length;decide) (addi 10 10 1)
      (by cases a.preset <;> decide) (decode60 _ _ V.board) (retireAddi _ _ V.agree V.board _ _ _)
      rfl 10 (addr (cursor a (n+1))) (by decide) (by
        change cpuPut _ 10 (t.reg 10 + (1 : BitVec 12).signExtend 64) = _
        rw [show t.reg 10 = b.reg 10 from putOther _ _ _ _ _ (by decide),source,
          show (1 : BitVec 12).signExtend 64 = addr 1 from rfl,← BitVec.ofNat_add,← cursor_step eq])
      (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨V.pc,V.sp,rfl,rfl⟩)
    let c := cpuPut (cpuAdvance t 4) 10 (addr (cursor a (n+1)))
    have jump : cpuStep c (br 0 0 12 .BEQ) = {c with pc := pcAt e 76} := by
      change {c with pc := c.pc + (12 : BitVec 13).signExtend 64} = _
      rw [W.pc,pcAt,BitVec.add_assoc];rfl
    obtain ⟨z,f3,Z⟩ := branch W (by decide) (by unfold length;decide) (br 0 0 12 .BEQ)
      (by cases a.preset <;> decide) (decode64 _ _ W.board)
      (NodeStreamList.retireBeq _ _ W.agree W.board 0 0 12 (by decide)
        (W.even (by decide) (by unfold length;decide))) rfl 76 jump rfl
    refine ⟨z,{c with pc := pcAt e 76},Z,putSelf t 4 10 (addr (cursor a (n+1))) (by decide),?_,?_,?_,?_,h.done,?_,?_⟩
    · change c.reg 14 = _;simp (config := {decide := true}) only [c,t,putOther];exact h.ptr
    · change c.reg 5 = _;simp (config := {decide := true}) only [c,t,putOther];exact h.counter
    · change c.reg 12 = _;simp (config := {decide := true}) only [c,t,putOther];exact h.name
    · change c.reg 7 = _;simp (config := {decide := true}) only [c,t,putOther];exact h.cutoff
    · change c.reg 28 = _
      simp (config := {decide := true}) only [c,t,putOther,putSelf]
      exact congrArg (fun v : BitVec 8 => v.zeroExtend 64) (readByte he h.done hi eq)
    · intro l rest;rw [prepareLog,ite_eq_right eq];exact f0.pre (f1.pre (f2.pre (f3.pre rest)))


private theorem copyByte (he : Entry m a) (ha : admitted e m a)
    {n left : Nat} (h : Moving e m a n left u s) (hi : n < count a) (le : n+left = count a) :
    ∃ w t, Ready e a.preset 80 w t ∧ t.reg 10 = addr (cursor a (n+1)) ∧
      t.reg 14 = addr (a.path+n) ∧ t.reg 5 = addr left ∧ t.reg 12 = addr (leaf a) ∧
      t.reg 7 = addr (a.len+1) ∧ Progress m a t.mem (n+1) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (prepareLog e a n (wb e 76 (dst a+n) :: l)) := by
  have b := bounds he
  obtain ⟨v,t,V,src,out,cnt,name,cut,done0,value,prep⟩ := prepare he ha h hi le
  have ptr : t.reg 14 + (8 : BitVec 12).signExtend 64 = addr (dst a+n) := by
    rw [out,show (8 : BitVec 12).signExtend 64 = addr 8 by decide,← BitVec.ofNat_add,
      show a.path+n+8 = dst a+n by unfold dst;omega]
  have ram : RAMWindow (t.reg 14 + (8 : BitVec 12).signExtend 64) 1 := by
    rw [ptr,show dst a+n = a.path+(8+n) by unfold dst;omega,show addr (a.path+(8+n)) = addr a.path+addr (8+n) from BitVec.ofNat_add ..]
    exact ha.2.2.2.2.2.2.offset (k := 8+n) (by unfold total at b;omega)
  obtain ⟨w,rw',bw,aw,sys'⟩ := retireByte v t V.agree V.board 14 28 8 ram
  have st : Retired e.canRead v t 4 emitByte := ⟨w,rw',bw,aw,sys'⟩
  let post := writeMem1 t.mem (addr (dst a+n)) (item m a n)
  let c := {cpuAdvance t 4 with mem := post}
  have cpu : cpuStep t emitByte = c := by
    change {cpuAdvance t 4 with mem := writeMem1 t.mem (t.reg 14 + (8 : BitVec 12).signExtend 64) ((t.reg 28).setWidth 8)} = _
    rw [ptr,value]
    simp [c,post]
  have frame : ∀ q, q ≠ addr (dst a+n) → post q = t.mem q :=
    fun q hn => by simp [post,writeMem1,hn,Ne.symm hn]
  have done : Progress m a post (n+1) :=
    advance he done0 hi (by simp [post,writeMem1]) frame
  have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) hi)
  have code : Placed a.preset e.canRead e.base post := by
    refine ⟨V.code.window,V.code.aligned,?_,V.code.mapped⟩
    intro j hj
    have im : image e (e.base + addr j) := by
      have hw := V.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun eq => ha.2.1.dataApart _ (eq.symm ▸ hw) im)).trans (V.code.loaded j hj)
  obtain ⟨z,f2,Z⟩ := exec32 (s := t) V (by decide) (by unfold length;decide) emitByte
    (by cases a.preset <;> decide) (decode76 _ _ V.board) st rfl cpu
    (ev := wb e 76 (dst a+n)) (Event.mk.injEq .. |>.mpr
      ⟨V.pc,V.sp,congrArg (fun x => [DataAccess.mk true x 1]) ptr,rfl⟩) (j := 80)
    (advanceAt (s := t) V.pc 4) code V.saved

  exact ⟨z,c,Z,src,out,cnt,name,cut,done,fun _ rest => prep _ (f2.pre rest)⟩

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 92,quiet e 96]
  | n,left+1 => prepareLog e a n (wb e 76 (dst a+n) ::
    quiet e 80 :: quiet e 84 :: quiet e 88 :: loopLog e a (n+1) left)

private theorem bump (he : Entry m a) (ha : admitted e m a)
    {n left : Nat} (H : Ready e a.preset 80 u s)
    (source : s.reg 10 = addr (cursor a (n+1))) (ptr : s.reg 14 = addr (a.path+n))
    (counter : s.reg 5 = addr (left+1))
    (name : s.reg 12 = addr (leaf a)) (cut : s.reg 7 = addr (a.len+1)) (hc : Progress m a s.mem (n+1))
    (le : n+(left+1) = count a)
    (ih : ∀ i, left = i+1 → ∀ {v t}, Moving e m a (n+1) (i+1) v t →
      Runs e m a v t (loopLog e a (n+1) (i+1))) :
    Runs e m a u s (quiet e 80 :: quiet e 84 :: quiet e 88 :: loopLog e a (n+1) left) := by
  obtain ⟨u2,f1,H2⟩ := setReg (s := s) H (by decide) (by unfold length;decide) (addi 14 14 1)
    (by cases a.preset <;> decide) (decode80 _ _ H.board)
    (retireAddi _ _ H.agree H.board _ _ _) rfl 14 (addr (a.path+(n+1))) (by decide) (by
      change cpuPut _ 14 (s.reg 14 + (1 : BitVec 12).signExtend 64) = _
      rw [ptr,
        show (1 : BitVec 12).signExtend 64 = addr 1 from rfl,← BitVec.ofNat_add]
      simp only [Nat.add_assoc])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩)
  let s2 := cpuPut (cpuAdvance s 4) 14 (addr (a.path+(n+1)))
  let s3 := cpuPut (cpuAdvance s2 4) 5 (addr left)
  obtain ⟨u3,f2,H3⟩ := setReg (s := s2) H2 (by decide) (by unfold length;decide) (addi 5 5 (4095))
    (by cases a.preset <;> decide) (decode84 _ _ H2.board)
    (retireAddi _ _ H2.agree H2.board _ _ _) rfl 5 (addr left) (by decide) (by
      change cpuPut (cpuAdvance s2 4) 5 (s2.reg 5 + ((4095) : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [s2,putOther,counter]
      have hh : addr (left+1) + (4095 : BitVec 12).signExtend 64 = addr left := by
        unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
      rw [hh])
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)

  have cnt : s3.reg 5 = addr left := putSelf _ _ _ _ (by decide)
  have nz : s3.reg 5 ≠ s3.reg 0 ↔ left ≠ 0 := by
    rw [cnt]
    change addr left ≠ 0 ↔ _
    constructor
    · intro hh eq;apply hh;rw [eq];rfl
    · intro hh eq
      have hnat := congrArg BitVec.toNat eq
      change left % 2^64 = 0 at hnat
      have := bounds he
      omega
  have taken : s3.pc + (8156 : BitVec 13).signExtend 64 = pcAt e (52) := by
    rw [H3.pc,pcAt,BitVec.add_assoc]
    unfold pcAt
    apply congrArg (fun x => e.base+x)
    decide
  let next := if left ≠ 0 then 52 else 92
  have cpu : cpuStep s3 (br 5 0 8156 .BNE) = {s3 with pc := pcAt e next} := by
    change (if decide (s3.reg 5 ≠ s3.reg 0) then {s3 with pc := s3.pc + (8156 : BitVec 13).signExtend 64}
      else cpuAdvance s3 4) = _
    simp only [decide_eq_true_eq,nz,taken,next]
    split
    · rfl
    · exact congrArg (fun pc => {s3 with pc := pc}) (advanceAt (s := s3) H3.pc 4)
  obtain ⟨v,f3,H4⟩ := branch (s := s3) H3 (by decide) (by unfold length;decide) (br 5 0 8156 .BNE)
    (by cases a.preset <;> decide) (decode88 _ _ H3.board)
    (retireBne _ _ H3.agree H3.board 5 0 8156 (by cases a.preset <;> decide)
      (H3.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  apply f1.pre
  apply f2.pre
  apply f3.pre
  let t := {s3 with pc := pcAt e next}
  have ht : Ready e a.preset next v t := H4


  cases left with
  | zero =>
    rw [show n+1 = count a by omega] at hc
    change Ready e a.preset 92 v t at ht
    exact finish ha ht (after he hc) (by decide) (by unfold length;decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode92 _ _ ht.board) (decode96 _)
  | succ j =>
    apply ih j rfl

    refine ⟨ht,?_,?_,cnt,?_,?_,hc⟩
    · change s3.reg 10 = _
      simp (config := {decide := true}) only [s3,s2,putSelf,putOther,source]
    · change s3.reg 14 = _
      simp (config := {decide := true}) only [s3,s2,putSelf,putOther,source]

    · change s3.reg 12 = _
      simp (config := {decide := true}) only [s3,s2,putOther,name]
    · change s3.reg 7 = _
      simp (config := {decide := true}) only [s3,s2,putOther,cut]

private theorem loop (he : Entry m a) (ha : admitted e m a) {n left : Nat}
    (h0 : Moving e m a n (left+1) u s) (le : n+(left+1) = count a) :
    Runs e m a u s (loopLog e a n (left+1)) := by
  induction left generalizing s u n with
  | _ =>
    rw [loopLog]
    have hi : n < count a := by omega

    obtain ⟨v,t,ready,src,ptr,cnt,name,cut,hc,pre⟩ := copyByte he ha h0 hi le
    apply pre
    apply bump he ha ready src ptr cnt name cut hc le
    first
    | exact fun _ h => (Nat.succ_ne_zero _ h.symm).elim
    | rename_i i ih
      intro j eq b c hc
      cases eq
      exact ih hc (by omega)





def tooLong (e : Env) (a : Args) :=
  [quiet e 100,quiet e 104,writeLog e 108 a.path,quiet e 112,quiet e 116]

def tailLog (e : Env) (a : Args) :=
  if 4096-a.size ≤ a.len then tooLong e a else
  quiet e 24 :: quiet e 28 :: writeLog e 32 a.path :: readLog e 36 a.slice ::
    quiet e 40 :: readLog e 44 a.more :: quiet e 48 :: loopLog e a 0 (count a)

def footprint (e : Env) (_m : Memory) (a : Args) :=
  readLog e 0 (a.slice+8) :: quiet e 4 :: quiet e 8 ::
  (if 4096 ≤ a.size then tooLong e a else
    quiet e 12 :: readLog e 16 (a.more+8) :: quiet e 20 :: tailLog e a)

private theorem overflow (he : Entry m a) (ha : admitted e m a) (big : 4096 < width a)
    (H : Ready e a.preset 100 u s) (mem : s.mem = m) (out : s.reg 14 = addr a.path) :
    Runs e m a u s (tooLong e a) := by
  have b := bounds he
  have hh := longPath big
  obtain ⟨v,f0,V⟩ := setReg (s := s) H (by decide) (by unfold length;decide) limit
    (by cases a.preset <;> decide) (decode100 _ _ H.board) (retireLimit _ _ H.agree H.board)
    rfl 6 (addr 4096) (by decide) rfl (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩)
  let t := cpuPut (cpuAdvance s 4) 6 (addr 4096)
  obtain ⟨w,f1,W⟩ := setReg (s := t) V (by decide) (by unfold length;decide) (addi 6 6 1)
    (by cases a.preset <;> decide) (decode104 _ _ V.board) (retireAddi _ _ V.agree V.board _ _ _)
    rfl 6 (addr 4097) (by decide) (by
      change cpuPut _ 6 (t.reg 6 + 1#64) = _
      rw [show t.reg 6 = addr 4096 from putSelf _ _ _ _ (by decide)];rfl)
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨V.pc,V.sp,rfl,rfl⟩)
  let c := cpuPut (cpuAdvance t 4) 6 (addr 4097)
  obtain ⟨z,f2,Z,wr⟩ := write (s := c) ha W (by decide) (by unfold length;decide)
    6 14 0 a.path (total a) (by simp (config := {decide := true}) only [c,t,putOther,out];exact BitVec.add_zero _)
    (by rw [hh.2];exact putSelf _ _ _ _ (by decide))
    (by unfold Fits;omega) he.pathAligned (window ha.2.2.2.2.2.2 (by omega) (by omega))
    (by omega) (fun _ h => .inl h) (by cases a.preset <;> decide) (decode108 _ _ W.board)
  have w0 : Write m a.path (total a) (store64Mem c.mem (addr a.path) (addr (total a))) := by rw [← mem];exact wr
  apply f0.pre;apply f1.pre;apply f2.pre
  exact finish ha Z (after he (by rw [hh.1];exact start w0)) (by decide) (by unfold length;decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode112 _ _ Z.board) (decode116 _)

private theorem dispatch (he : Entry m a) (ha : admitted e m a) (small : width a ≤ 4096)
    (H32 : Ready e a.preset 32 u s) (mem : s.mem = m)
    (bytes : s.reg 10 = addr a.bytes) (slice : s.reg 11 = addr a.slice)
    (name : s.reg 12 = addr a.name) (more : s.reg 13 = addr a.more)
    (linePtr : s.reg 14 = addr a.path) (len : s.reg 5 = addr (width a)) (cut : s.reg 7 = addr (a.len+1)) :
    Runs e m a u s (writeLog e 32 a.path :: readLog e 36 a.slice :: quiet e 40 ::
      readLog e 44 a.more :: quiet e 48 :: loopLog e a 0 (count a)) := by
  have b := bounds he
  obtain ⟨hc,ht,pos⟩ := shortPath small
  obtain ⟨u36,f32,H36,w⟩ := write (s := s) ha H32 (by decide) (by unfold length;decide)
    5 14 0 a.path (total a) (by rw [linePtr];exact BitVec.add_zero _) (by rw [ht];exact len)
    (by unfold Fits;omega) he.pathAligned (window ha.2.2.2.2.2.2 (by omega) (by omega))
    (by omega) (fun _ h => .inl h)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board)
  let buf := store64Mem s.mem (addr a.path) (addr (total a))
  let s36 := {cpuAdvance s 4 with mem := buf}
  have w0 : Write m a.path (total a) buf := by rw [← mem];exact w
  have done := start w0
  have src0 : s36.reg 10 = addr a.bytes := bytes
  have name0 : s36.reg 12 = addr a.name := name
  have ptr0 : s36.reg 14 = addr a.path := linePtr
  have more0 : s36.reg 13 = addr a.more := more
  have cap0 : s36.reg 5 = addr (count a) := by rw [hc];exact len
  have cut0 : s36.reg 7 = addr (a.len+1) := cut
  obtain ⟨u40,f36,H40⟩ := read (s := s36) ha H36 (by decide) (by unfold length;decide)
    11 a.slice 16 0 a.offset (offset_after he done)
    he.sliceFit he.sliceAligned ha.2.2.2.1 (fun _ hq => .inl hq) 28 (by decide) 0
    (by change s.reg 11 + 0#64 = _;rw [slice,BitVec.add_zero];rfl) (by decide)
    (by cases a.preset <;> decide) (decode36 _ _ H36.board)
  let s40 := cpuPut (cpuAdvance s36 4) 28 (addr a.offset)
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold length;decide) (alu 10 10 28 .ADD)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board) (retireAdd _ _ H40.agree H40.board _ _ _)
    rfl 10 (addr (src a)) (by decide) (by
      change cpuPut _ 10 (s40.reg 10 + s40.reg 28) = _
      simp (config := {decide := true}) only [s40,putOther,putSelf,src0,← BitVec.ofNat_add];rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 10 (addr (src a))
  obtain ⟨u48,f44,H48⟩ := read (s := s44) ha H44 (by decide) (by unfold length;decide)
    13 a.more 16 0 a.bias (bias_after he done)
    he.moreFit he.moreAligned ha.2.2.2.2.2.1 (fun _ hq => .inr (.inl hq)) 28 (by decide) 0
    (by simp (config := {decide := true}) only [s44,s40,putOther,more0];exact BitVec.add_zero _) (by decide)
    (by cases a.preset <;> decide) (decode44 _ _ H44.board)
  let s48 := cpuPut (cpuAdvance s44 4) 28 (addr a.bias)
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold length;decide) (alu 12 12 28 .ADD)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board) (retireAdd _ _ H48.agree H48.board _ _ _)
    rfl 12 (addr (leaf a)) (by decide) (by
      change cpuPut _ 12 (s48.reg 12 + s48.reg 28) = _
      simp (config := {decide := true}) only [s48,s44,s40,putOther,putSelf,name0,← BitVec.ofNat_add];rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 12 (addr (leaf a))
  have moving : Moving e m a 0 (count a) u52 s52 := by
    refine ⟨H52,?_,?_,?_,?_,?_,done⟩
    all_goals simp (config := {decide := true}) only [s52,s48,s44,s40,putSelf,putOther,ptr0,cap0,cut0,cursor_start,Nat.add_zero]
  apply f32.pre;apply f36.pre;apply f40.pre;apply f44.pre;apply f48.pre
  obtain ⟨i,eq⟩ : ∃ i, count a = i+1 := ⟨count a-1,by omega⟩
  rw [eq] at moving ⊢
  exact loop he ha moving (by omega)

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e a.preset 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.bytes := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.slice := h.argRegs 1 (by simp [argsList])

  have arg2 : s0.reg 12 = addr a.name := h.argRegs 2 (by simp [argsList])
  have arg3 : s0.reg 13 = addr a.more := h.argRegs 3 (by simp [argsList])
  have arg4 : s0.reg 14 = addr a.path := h.argRegs 4 (by simp [argsList])
  have b := bounds he
  have al := he.sliceAligned
  obtain ⟨u4,f0,H4⟩ := read ha H0 (by decide) (by unfold length;decide)
    11 a.slice 16 8 a.size (by rw [mem];exact he.sizeEq) he.sliceFit (by omega)
    ha.2.2.2.1 (fun _ hq => .inl hq) 5 (by decide) 8
    (by rw [arg1];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide)
    (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr a.size)
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold length;decide) limit
    (by cases a.preset <;> decide) (decode4 _ _ H4.board) (retireLimit _ _ H4.agree H4.board)
    rfl 6 (addr 4096) (by decide) rfl
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 6 (addr 4096)
  have value8 : s8.reg 5 = addr a.size := by simp (config := {decide := true}) only [s8,s4,putOther,putSelf,arg0,arg1,arg2,arg3,arg4]
  have stop8 : s8.reg 6 = addr 4096 := by simp (config := {decide := true}) only [s8,s4,putOther,putSelf,arg0,arg1,arg2,arg3,arg4]
  let next8 := if 4096 ≤ a.size then 100 else 12
  have cpu8 : cpuStep s8 (br 5 6 92 .BGEU) = {s8 with pc := pcAt e next8} := by
    change (if decide ((s8.reg 6).toNat ≤ (s8.reg 5).toNat) then
      {s8 with pc := s8.pc + (92 : BitVec 13).signExtend 64} else cpuAdvance s8 4) = _
    have taken : s8.pc + (92 : BitVec 13).signExtend 64 = pcAt e 100 := by
      rw [H8.pc,pcAt,BitVec.add_assoc];rfl
    simp only [value8,stop8,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.size < 2^64),
      Nat.mod_eq_of_lt (by omega : 4096 < 2^64),decide_eq_true_eq,next8,taken]
    split
    · rfl
    · exact congrArg (fun pc => {s8 with pc := pc}) (advanceAt (s := s8) H8.pc 4)
  obtain ⟨u12,f8,J12⟩ := branch (s := s8) H8 (by decide) (by unfold length;decide) (br 5 6 92 .BGEU)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board)
    (retireBgeu _ _ H8.agree H8.board 5 6 92 (by decide)
      (H8.even (by decide) (by unfold length;decide))) rfl next8 cpu8 rfl
  let s12 := {s8 with pc := pcAt e next8}
  have regs12 (r : Reg) : s12.reg r = s8.reg r := rfl
  have H12 : Ready e a.preset next8 u12 s12 := J12
  have out12 : s12.reg 14 = addr a.path := by change s8.reg 14 = _;simp (config := {decide := true}) only [s8,s4,putOther,putSelf,arg0,arg1,arg2,arg3,arg4]

  have run : Runs e m a m0 s0 (footprint e m a) := by
    unfold footprint
    apply f0.pre;apply f4.pre;apply f8.pre
    unfold next8 at H12
    split
    next big =>
      rw [ite_eq_left big] at H12
      exact overflow he ha (by unfold width;omega) H12 mem out12
    next small =>
      rw [ite_eq_right small] at H12
      obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold length;decide) (alu 6 6 5 .SUB)
        (by cases a.preset <;> decide) (decode12 _ _ H12.board) (retireSub _ _ H12.agree H12.board _ _ _)
        rfl 6 (addr (4096-a.size)) (by decide) (by
          change cpuPut _ 6 (s8.reg 6 - s8.reg 5) = _
          have add : addr (4096-a.size) + addr a.size = addr 4096 := by
            rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
          rw [stop8,value8,← add,BitVec.add_sub_cancel])
        (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
      let s16 := cpuPut (cpuAdvance s12 4) 6 (addr (4096-a.size))
      obtain ⟨u20,f16,H20⟩ := read ha H16 (by decide) (by unfold length;decide)
        13 a.more 16 8 a.len (by change u64At s0.mem _ = _;rw [mem];exact he.lenEq)
        he.moreFit (by have := he.moreAligned;omega) ha.2.2.2.2.2.1 (fun _ hq => .inr (.inl hq)) 7 (by decide) 8
        (by rw [show s16.reg 13 = addr a.more by simp (config := {decide := true}) only [s16,s8,s4,regs12,putOther,putSelf,arg0,arg1,arg2,arg3,arg4]];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide)
        (by cases a.preset <;> decide) (decode16 _ _ H16.board)
      let s20 := cpuPut (cpuAdvance s16 4) 7 (addr a.len)
      have value20 : s20.reg 7 = addr a.len := by simp (config := {decide := true}) only [s20,s16,s8,s4,regs12,putOther,putSelf,arg0,arg1,arg2,arg3,arg4]
      have stop20 : s20.reg 6 = addr (4096-a.size) := by simp (config := {decide := true}) only [s20,s16,s8,s4,regs12,putOther,putSelf,arg0,arg1,arg2,arg3,arg4]
      let next20 := if (4096-a.size) ≤ a.len then 100 else 24
      have cpu20 : cpuStep s20 (br 7 6 80 .BGEU) = {s20 with pc := pcAt e next20} := by
        change (if decide ((s20.reg 6).toNat ≤ (s20.reg 7).toNat) then
          {s20 with pc := s20.pc + (80 : BitVec 13).signExtend 64} else cpuAdvance s20 4) = _
        have taken : s20.pc + (80 : BitVec 13).signExtend 64 = pcAt e 100 := by
          rw [H20.pc,pcAt,BitVec.add_assoc];rfl
        simp only [value20,stop20,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.len < 2^64),
          Nat.mod_eq_of_lt (by omega : (4096-a.size) < 2^64),decide_eq_true_eq,next20,taken]
        split
        · rfl
        · exact congrArg (fun pc => {s20 with pc := pc}) (advanceAt (s := s20) H20.pc 4)
      obtain ⟨u24,f20,J24⟩ := branch (s := s20) H20 (by decide) (by unfold length;decide) (br 7 6 80 .BGEU)
        (by cases a.preset <;> decide) (decode20 _ _ H20.board)
        (retireBgeu _ _ H20.agree H20.board 7 6 80 (by decide)
          (H20.even (by decide) (by unfold length;decide))) rfl next20 cpu20 rfl
      let s24 := {s20 with pc := pcAt e next20}
      have regs24 (r : Reg) : s24.reg r = s20.reg r := rfl
      have H24 : Ready e a.preset next20 u24 s24 := J24
      have out24 : s24.reg 14 = addr a.path := by change s20.reg 14 = _;simp (config := {decide := true}) only [s20,s16,s8,s4,regs12,putOther,putSelf,arg0,arg1,arg2,arg3,arg4]

      apply f12.pre;apply f16.pre;apply f20.pre
      unfold next20 at H24
      unfold tailLog
      split
      next big =>
        rw [ite_eq_left big] at H24
        exact overflow he ha (by unfold width;omega) H24 mem out24
      next ok =>
        rw [ite_eq_right ok] at H24
        obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold length;decide) (addi 7 7 1)
          (by cases a.preset <;> decide) (decode24 _ _ H24.board) (retireAddi _ _ H24.agree H24.board _ _ _)
          rfl 7 (addr (a.len+1)) (by decide) (by
            change cpuPut _ 7 (s20.reg 7 + 1#64) = _
            rw [value20,show 1#64 = addr 1 from rfl,← BitVec.ofNat_add])
          (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
        let s28 := cpuPut (cpuAdvance s24 4) 7 (addr (a.len+1))
        have orig : s24.reg 5 = addr a.size := by simp (config := {decide := true}) only [s20,s16,s8,s4,regs12,regs24,putOther,putSelf,arg0,arg1,arg2,arg3,arg4]
        obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold length;decide) (alu 5 5 7 .ADD)
          (by cases a.preset <;> decide) (decode28 _ _ H28.board) (retireAdd _ _ H28.agree H28.board _ _ _)
          rfl 5 (addr (width a)) (by decide) (by
            change cpuPut _ 5 (s28.reg 5 + s28.reg 7) = _
            simp (config := {decide := true}) only [s28,putOther,putSelf,orig,← BitVec.ofNat_add];rfl)
          (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
        let s32 := cpuPut (cpuAdvance s28 4) 5 (addr (width a))
        apply f24.pre;apply f28.pre
        apply dispatch (s := s32) he ha (by unfold width;omega) H32 mem
        all_goals simp (config := {decide := true}) only [s32,s28,s20,s16,s8,s4,regs12,regs24,putOther,putSelf,arg0,arg1,arg2,arg3,arg4]
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.AppPath
