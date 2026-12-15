import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.NodeOutConsume.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeOutConsume

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeOutConsume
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 15 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 15 ∧ r ≠ 17 ∧ r ≠ 16 ∧ r ≠ 12 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 15 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ length p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst  = 28 ∨ dst = 15 ∨ dst = 17 ∨ dst  = 16 ∨ dst = 12 ∨ dst = 30 ∨ dst = 31)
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
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd  = 28 ∨ rd = 15 ∨ rd = 17 ∨ rd  = 16 ∨ rd = 12 ∨ rd = 30 ∨ rd = 31)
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
  ready : Ready e a.preset 64 u s
  source : s.reg 10 = addr (src a+n)
  ptr : s.reg 12 = addr (lenPtr a+n)
  counter : s.reg 5 = addr left
  done : Progress m a s.mem n

private theorem copyByte (he : Entry m a) (ha : admitted e m a)
    {n left : Nat} (h : Moving e m a n left u s) (hi : n < count a) :
    ∃ w t, Ready e a.preset 72 w t ∧ t.reg 10 = addr (src a+n) ∧
      t.reg 12 = addr (lenPtr a+n) ∧ t.reg 5 = addr left ∧ Progress m a t.mem (n+1) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (rb e 64 (src a+n) :: wb e 68 (dst a+n) :: l) := by
  have H := h.ready
  have b := bounds he
  let p := addr (src a+n)
  have loc : s.reg 10 + (0 : BitVec 12).signExtend 64 = p := by
    rw [h.source];exact BitVec.add_zero _
  have perm : e.canRead p 1 = true :=
    ha.2.1.readPerm _ (sourceReadable he hi)
  have win : RAMWindow (s.reg 10 + (0 : BitVec 12).signExtend 64) 1 :=
    loc.symm ▸ ha.1.readableRAM _ perm
  have allowed : canReadSpan e.canRead (s.reg 10 + (0 : BitVec 12).signExtend 64) 1 = true := by
    rw [loc];simp [canReadSpan,perm]
  have run := execute_LOAD1_RAM (setNextPC u (cpuAdvance s 4).pc) s 10 28 0 true
    (H.board.of_system (SystemRegistersAgree.setNextPC u _)) (H.agree.regs.next _)
    (H.agree.ram.of_mem_eq rfl) win allowed
  obtain ⟨v,rt,bd,ag,sys⟩ := AppSpace.retireGpr H.agree H.board 4 octet 28 _ run
  have rd : Retired e.canRead u s 4 octet := ⟨v,rt,bd,ag,sys⟩
  let t := cpuPut (cpuAdvance s 4) 28 ((s.mem p).zeroExtend 64)
  obtain ⟨v,f1,V⟩ := setReg H (by decide) (by unfold length;decide) octet
    (by cases a.preset <;> decide) (decode64 _ _ H.board) rd rfl 28
    ((s.mem p).zeroExtend 64) (by decide) (by
      change cpuPut _ 28 ((s.mem (s.reg 10 + (0 : BitVec 12).signExtend 64)).zeroExtend 64) = _
      rw [loc])
    (ev := rb e 64 (src a+n)) (Event.mk.injEq .. |>.mpr
      ⟨H.pc,H.sp,congrArg (fun x => [DataAccess.mk false x 1]) loc,rfl⟩)
  have ptr : t.reg 12 + (8 : BitVec 12).signExtend 64 = addr (dst a+n) := by
    rw [show t.reg 12 = s.reg 12 from putOther _ _ _ _ _ (by decide),h.ptr,
      show (8 : BitVec 12).signExtend 64 = addr 8 by decide,← BitVec.ofNat_add,
      show lenPtr a+n+8 = dst a+n by unfold dst;omega]
  have ram : RAMWindow (t.reg 12 + (8 : BitVec 12).signExtend 64) 1 := by
    rw [ptr,show dst a+n = a.list+(24+n) by unfold dst lenPtr;omega,show addr (a.list+(24+n)) = addr a.list+addr (24+n) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset (k := 24+n) (by unfold count at *;omega)
  obtain ⟨w,rw',bw,aw,sys'⟩ := retireByte v t V.agree V.board 12 28 8 ram
  have st : Retired e.canRead v t 4 emitByte := ⟨w,rw',bw,aw,sys'⟩
  let post := writeMem1 s.mem (addr (dst a+n)) (s.mem p)
  let c := {cpuAdvance t 4 with mem := post}
  have value : t.reg 28 = (s.mem p).zeroExtend 64 := putSelf _ _ _ _ (by decide)
  have cpu : cpuStep t emitByte = c := by
    change {cpuAdvance t 4 with mem := writeMem1 t.mem (t.reg 12 + (8 : BitVec 12).signExtend 64) ((t.reg 28).setWidth 8)} = _
    rw [ptr,value]
    simp [c,post,t,cpuPut,cpuAdvance]
  have frame : ∀ q, q ≠ addr (dst a+n) → post q = s.mem q :=
    fun q hn => by simp [post,writeMem1,hn,Ne.symm hn]
  have done : Progress m a post (n+1) :=
    advance he h.done hi (by simp [post,writeMem1,p]) frame
  have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) hi)
  have code : Placed a.preset e.canRead e.base post := by
    refine ⟨H.code.window,H.code.aligned,?_,H.code.mapped⟩
    intro j hj
    have im : image e (e.base + addr j) := by
      have hw := H.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun eq => ha.2.1.dataApart _ (eq.symm ▸ hw) im)).trans (H.code.loaded j hj)
  obtain ⟨z,f2,Z⟩ := exec32 (s := t) V (by decide) (by unfold length;decide) emitByte
    (by cases a.preset <;> decide) (decode68 _ _ V.board) st rfl cpu
    (ev := wb e 68 (dst a+n)) (Event.mk.injEq .. |>.mpr
      ⟨V.pc,V.sp,congrArg (fun x => [DataAccess.mk true x 1]) ptr,rfl⟩) (j := 72)
    (advanceAt (s := t) V.pc 4) code V.saved
  refine ⟨z,c,Z,?_,?_,?_,done,fun _ rest => f1.pre (f2.pre rest)⟩
  · exact (putOther s 4 28 _ ((s.mem p).zeroExtend 64) (by decide : (10 : Reg) ≠ 28)).trans h.source
  · exact (putOther s 4 28 _ ((s.mem p).zeroExtend 64) (by decide : (12 : Reg) ≠ 28)).trans h.ptr
  · exact (putOther s 4 28 _ ((s.mem p).zeroExtend 64) (by decide : (5 : Reg) ≠ 28)).trans h.counter

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 88,quiet e 92]
  | n,left+1 => rb e 64 (src a+n) :: wb e 68 (dst a+n) ::
    quiet e 72 :: quiet e 76 :: quiet e 80 :: quiet e 84 :: loopLog e a (n+1) left

private theorem bump (he : Entry m a) (ha : admitted e m a)
    {n left : Nat} (H : Ready e a.preset 72 u s)
    (source : s.reg 10 = addr (src a+n)) (ptr : s.reg 12 = addr (lenPtr a+n))
    (counter : s.reg 5 = addr (left+1)) (hc : Progress m a s.mem (n+1))
    (le : n+(left+1) = count a)
    (ih : ∀ i, left = i+1 → ∀ {v t}, Moving e m a (n+1) (i+1) v t →
      Runs e m a v t (loopLog e a (n+1) (i+1))) :
    Runs e m a u s (quiet e 72 :: quiet e 76 :: quiet e 80 :: quiet e 84 :: loopLog e a (n+1) left) := by
  obtain ⟨u1,f0,H1⟩ := setReg (s := s) H (by decide) (by unfold length;decide) (addi 10 10 1)
    (by cases a.preset <;> decide) (decode72 _ _ H.board)
    (retireAddi _ _ H.agree H.board _ _ _) rfl 10 (addr (src a+(n+1))) (by decide) (by
      change cpuPut _ 10 (s.reg 10 + (1 : BitVec 12).signExtend 64) = _
      rw [source,show (1 : BitVec 12).signExtend 64 = addr 1 from rfl,← BitVec.ofNat_add,Nat.add_assoc])
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩)
  let s1 := cpuPut (cpuAdvance s 4) 10 (addr (src a+(n+1)))
  obtain ⟨u2,f1,H2⟩ := setReg (s := s1) H1 (by decide) (by unfold length;decide) (addi 12 12 1)
    (by cases a.preset <;> decide) (decode76 _ _ H1.board)
    (retireAddi _ _ H1.agree H1.board _ _ _) rfl 12 (addr (lenPtr a+(n+1))) (by decide) (by
      change cpuPut _ 12 (s1.reg 12 + (1 : BitVec 12).signExtend 64) = _
      rw [show s1.reg 12 = s.reg 12 by exact putOther _ _ _ _ _ (by decide),ptr,
        show (1 : BitVec 12).signExtend 64 = addr 1 from rfl,← BitVec.ofNat_add]
      simp only [Nat.add_assoc])
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  let s2 := cpuPut (cpuAdvance s1 4) 12 (addr (lenPtr a+(n+1)))
  let s3 := cpuPut (cpuAdvance s2 4) 5 (addr left)
  obtain ⟨u3,f2,H3⟩ := setReg (s := s2) H2 (by decide) (by unfold length;decide) (addi 5 5 (4095))
    (by cases a.preset <;> decide) (decode80 _ _ H2.board)
    (retireAddi _ _ H2.agree H2.board _ _ _) rfl 5 (addr left) (by decide) (by
      change cpuPut (cpuAdvance s2 4) 5 (s2.reg 5 + ((4095) : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [s2,s1,putOther,counter]
      have hh : addr (left+1) + (4095 : BitVec 12).signExtend 64 = addr left := by
        unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
      rw [hh])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)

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
  have taken : s3.pc + (8172 : BitVec 13).signExtend 64 = pcAt e (64) := by
    rw [H3.pc,pcAt,BitVec.add_assoc]
    unfold pcAt
    apply congrArg (fun x => e.base+x)
    decide
  let next := if left ≠ 0 then 64 else 88
  have cpu : cpuStep s3 (br 5 0 8172 .BNE) = {s3 with pc := pcAt e next} := by
    change (if decide (s3.reg 5 ≠ s3.reg 0) then {s3 with pc := s3.pc + (8172 : BitVec 13).signExtend 64}
      else cpuAdvance s3 4) = _
    simp only [decide_eq_true_eq,nz,taken,next]
    split
    · rfl
    · exact congrArg (fun pc => {s3 with pc := pc}) (advanceAt (s := s3) H3.pc 4)
  obtain ⟨v,f3,H4⟩ := branch (s := s3) H3 (by decide) (by unfold length;decide) (br 5 0 8172 .BNE)
    (by cases a.preset <;> decide) (decode84 _ _ H3.board)
    (retireBne _ _ H3.agree H3.board 5 0 8172 (by cases a.preset <;> decide)
      (H3.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  apply f0.pre
  apply f1.pre
  apply f2.pre
  apply f3.pre
  let t := {s3 with pc := pcAt e next}
  have ht : Ready e a.preset next v t := H4


  cases left with
  | zero =>
    rw [show n+1 = count a by omega] at hc
    change Ready e a.preset 88 v t at ht
    exact finish ha ht (after he hc) (by decide) (by unfold length;decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode88 _ _ ht.board) (decode92 _)
  | succ j =>
    apply ih j rfl

    refine ⟨ht,?_,?_,cnt,hc⟩
    · change s3.reg 10 = _
      simp (config := {decide := true}) only [s3,s2,s1,putSelf,putOther]
    · change s3.reg 12 = _
      simp (config := {decide := true}) only [s3,s2,putSelf,putOther]

private theorem loop (he : Entry m a) (ha : admitted e m a) {n left : Nat}
    (h0 : Moving e m a n (left+1) u s) (le : n+(left+1) = count a) :
    Runs e m a u s (loopLog e a n (left+1)) := by
  induction left generalizing s u n with
  | _ =>
    rw [loopLog]
    have hi : n < count a := by omega

    obtain ⟨v,t,ready,src,ptr,cnt,hc,pre⟩ := copyByte he ha h0 hi
    apply pre
    apply bump he ha ready src ptr cnt hc le
    first
    | exact fun _ h => (Nat.succ_ne_zero _ h.symm).elim
    | rename_i i ih
      intro j eq b c hc
      cases eq
      exact ih hc (by omega)




def tailLog (e : Env) (a : Args) :=
  quiet e 48 :: (if count a = 0 then [quiet e 88,quiet e 92]
  else quiet e 52 :: quiet e 56 :: quiet e 60 :: loopLog e a 0 (count a))

def compactLog (e : Env) (a : Args) :=
  quiet e 40 :: writeLog e 44 (lenPtr a) :: tailLog e a

private theorem dispatch (he : Entry m a) (ha : admitted e m a)
    (H24 : Ready e a.preset 48 u s) (done : Progress m a s.mem 0)
    (base : s.reg 10 = addr a.list) (drop : s.reg 6 = addr (cut a)) (cap : s.reg 5 = addr (count a)) :
    Runs e m a u s (tailLog e a) := by
  have b := bounds he
  let next := if count a = 0 then 88 else 52
  have cpu : cpuStep s (br 5 0 40 .BEQ) = {s with pc := pcAt e next} := by
    change (if decide (s.reg 5 = s.reg 0) then
      {s with pc := s.pc + (40 : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    have taken : s.pc + (40 : BitVec 13).signExtend 64 = pcAt e 88 := by
      rw [H24.pc,pcAt,BitVec.add_assoc];rfl
    have eq : s.reg 5 = s.reg 0 ↔ count a = 0 := by
      rw [cap];change addr (count a) = 0 ↔ _
      constructor
      · intro hh
        have ht := congrArg BitVec.toNat hh
        change count a % 2^64 = 0 at ht
        omega
      · intro hh;rw [hh];rfl
    simp only [decide_eq_true_eq,eq,next,taken]
    split
    · rfl
    · exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) H24.pc 4)
  obtain ⟨u28,f24,H⟩ := branch H24 (by decide) (by unfold length;decide) (br 5 0 40 .BEQ)
    (by cases a.preset <;> decide) (decode48 _ _ H24.board)
    (NodeStreamList.retireBeq _ _ H24.agree H24.board 5 0 40 (by decide)
      (H24.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  unfold tailLog
  apply f24.pre
  let s28 := {s with pc := pcAt e next}
  have H28 : Ready e a.preset next u28 s28 := H
  unfold next at H28
  split
  next stop =>
    rw [ite_eq_left stop] at H28
    have post : Post m a 0 s28.mem := by
      change Post m a 0 s.mem
      apply after he;rw [stop];exact done
    exact finish ha H28 post (by decide) (by unfold length;decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode88 _ _ H28.board) (decode92 _)

  next nz =>
    rw [ite_eq_right nz] at H28
    obtain ⟨v1,f1,H1⟩ := setReg (s := s28) H28 (by decide) (by unfold length;decide) (addi 12 10 16)
      (by cases a.preset <;> decide) (decode52 _ _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _)
      rfl 12 (addr (lenPtr a)) (by decide) (by
        change cpuPut _ 12 (s.reg 10 + (16 : BitVec 12).signExtend 64) = _
        rw [base,show (16 : BitVec 12).signExtend 64 = addr 16 from rfl,← BitVec.ofNat_add];rfl)
      (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
    let t1 := cpuPut (cpuAdvance s28 4) 12 (addr (lenPtr a))
    obtain ⟨v2,f2,H2⟩ := setReg (s := t1) H1 (by decide) (by unfold length;decide) (addi 10 10 24)
      (by cases a.preset <;> decide) (decode56 _ _ H1.board) (retireAddi _ _ H1.agree H1.board _ _ _)
      rfl 10 (addr (dst a)) (by decide) (by
        change cpuPut _ 10 (t1.reg 10 + (24 : BitVec 12).signExtend 64) = _
        rw [show t1.reg 10 = s.reg 10 from putOther _ _ _ _ _ (by decide),base,
          show (24 : BitVec 12).signExtend 64 = addr 24 from rfl,← BitVec.ofNat_add];rfl)
      (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
    let t2 := cpuPut (cpuAdvance t1 4) 10 (addr (dst a))
    obtain ⟨v3,f3,H3⟩ := setReg (s := t2) H2 (by decide) (by unfold length;decide) (alu 10 10 6 .ADD)
      (by cases a.preset <;> decide) (decode60 _ _ H2.board) (retireAdd _ _ H2.agree H2.board _ _ _)
      rfl 10 (addr (src a)) (by decide) (by
        change cpuPut _ 10 (t2.reg 10 + t2.reg 6) = _
        have eq : s28.reg 6 = addr (cut a) := drop
        simp (config := {decide := true}) only [t2,t1,putOther,putSelf,eq,← BitVec.ofNat_add];rfl)
      (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
    let t3 := cpuPut (cpuAdvance t2 4) 10 (addr (src a))
    have moving : Moving e m a 0 (count a) v3 t3 := by
      refine ⟨H3,putSelf _ _ _ _ (by decide),?_,?_,done⟩
      · simp (config := {decide := true}) only [t3,t2,t1,putOther,putSelf,Nat.add_zero]
      · have eq : s28.reg 5 = addr (count a) := cap
        simp (config := {decide := true}) only [t3,t2,t1,putOther,eq]
    apply f1.pre
    apply f2.pre
    apply f3.pre
    obtain ⟨i,eq⟩ : ∃ i, count a = i+1 := ⟨count a-1,by omega⟩
    rw [eq] at moving ⊢
    exact loop he ha moving (by omega)

private theorem compact (he : Entry m a) (ha : admitted e m a)
    (H : Ready e a.preset 40 u s) (mem : s.mem = m)
    (base : s.reg 10 = addr a.list) (drop : s.reg 6 = addr (cut a)) (size : s.reg 5 = addr a.size) :
    Runs e m a u s (compactLog e a) := by
  have b := bounds he
  have al := he.listAligned
  obtain ⟨v1,f1,H1⟩ := setReg (s := s) H (by decide) (by unfold length;decide) (alu 5 5 6 .SUB)
    (by cases a.preset <;> decide) (decode40 _ _ H.board) (retireSub _ _ H.agree H.board _ _ _)
    rfl 5 (addr (count a)) (by decide) (by
      change cpuPut _ 5 (s.reg 5 - s.reg 6) = _
      rw [size,drop,show addr a.size - addr (cut a) = addr (count a) by
        rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,count,Nat.sub_add_cancel (stop he)]])
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩)
  let t := cpuPut (cpuAdvance s 4) 5 (addr (count a))
  have ptr : t.reg 10 = addr a.list := (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5)).trans base
  obtain ⟨v2,f2,H2,w⟩ := write (s := t) ha H1 (by decide) (by unfold length;decide)
    5 10 16 (lenPtr a) (count a) (by rw [ptr];exact (BitVec.ofNat_add ..).symm)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by unfold lenPtr;omega)
    (window ha.2.2.1 (by unfold lenPtr;omega) (by unfold lenPtr;omega)) (by omega)
    (fun _ h => .inl h) (by cases a.preset <;> decide) (decode44 _ _ H1.board)
  let buf := store64Mem t.mem (addr (lenPtr a)) (addr (count a))
  have w0 : Write m (lenPtr a) (count a) buf := by rw [← mem];exact w
  apply f1.pre
  apply f2.pre
  exact dispatch he ha H2 (start w0) ptr ((putOther s 4 5 6 (addr (count a)) (by decide)).trans drop)
    (putSelf s 4 5 (addr (count a)) (by decide))


def scanLog (e : Env) (a : Args) : Nat → Nat → List Event
  | i,0 => quiet e 12 :: (if a.requested ≤ i then compactLog e a
    else quiet e 16 :: compactLog e a)
  | i,n+1 => quiet e 12 :: quiet e 16 :: quiet e 20 :: readLog e 24 (dst a+a.offset i) ::
      quiet e 28 :: quiet e 32 :: quiet e 36 :: scanLog e a (i+1) n

private structure Scanning (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (i k : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a.preset k u s
  mem : s.mem = m
  base : s.reg 10 = addr a.list
  size : s.reg 5 = addr a.size
  pos : s.reg 6 = addr (a.offset i)
  left : s.reg 7 = addr (a.requested - i)

private theorem advanceEvent (he : Entry m a) (ha : admitted e m a) {i : Nat}
    (h : Scanning e m a i 20 u s) (hi : i < a.events) (hr : i < a.requested) :
    ∃ v t, Scanning e m a (i+1) 12 v t ∧ ∀ l, Runs e m a v t l → Runs e m a u s
      (quiet e 20 :: readLog e 24 (dst a+a.offset i) :: quiet e 28 :: quiet e 32 :: quiet e 36 :: l) := by
  have H := h.ready
  obtain ⟨u1,f1,H1⟩ := setReg (s := s) H (by decide) (by unfold length;decide) (alu 28 10 6 .ADD)
    (by cases a.preset <;> decide) (decode20 _ _ H.board) (retireAdd _ _ H.agree H.board _ _ _)
    rfl 28 (addr (a.list+a.offset i)) (by decide) (by
      change cpuPut _ 28 (s.reg 10 + s.reg 6) = _
      rw [h.base,h.pos,← BitVec.ofNat_add])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩)
  let s1 := cpuPut (cpuAdvance s 4) 28 (addr (a.list+a.offset i))
  let n := u64At m (dst a+a.offset i)
  obtain ⟨lim,alignment,eq⟩ := scan he hi
  have al := he.listAligned
  have ptr : s1.reg 28 + (24 : BitVec 12).signExtend 64 = addr (a.list+(24+a.offset i)) := by
    rw [show s1.reg 28 = _ from putSelf s 4 28 (addr (a.list+a.offset i)) (by decide),
      show (24 : BitVec 12).signExtend 64 = addr 24 from rfl,← BitVec.ofNat_add]
    congr 1;omega
  have loc : a.list+(24+a.offset i) = dst a+a.offset i := by unfold dst lenPtr;omega
  obtain ⟨u2,f2,H2⟩ := read (s := s1) ha H1 (by decide) (by unfold length;decide)
    28 a.list (24+a.size) (24+a.offset i) n (by change u64At s.mem _ = _;rw [loc,h.mem])
    he.listFit (by omega) ha.2.2.1 (fun _ hq => .inr hq) 28 (by omega) 24 ptr (by decide)
    (by cases a.preset <;> decide) (decode24 _ _ H1.board)
  rw [loc] at f2
  let s2 := cpuPut (cpuAdvance s1 4) 28 (addr n)
  obtain ⟨u3,f3,H3⟩ := setReg (s := s2) H2 (by decide) (by unfold length;decide) (alu 6 6 28 .ADD)
    (by cases a.preset <;> decide) (decode28 _ _ H2.board) (retireAdd _ _ H2.agree H2.board _ _ _)
    rfl 6 (addr (a.offset (i+1))) (by decide) (by
      change cpuPut _ 6 (s2.reg 6 + s2.reg 28) = _
      simp (config := {decide := true}) only [s2,s1,putOther,putSelf,h.pos,n,← BitVec.ofNat_add,eq])
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  let s3 := cpuPut (cpuAdvance s2 4) 6 (addr (a.offset (i+1)))
  obtain ⟨u4,f4,H4⟩ := setReg (s := s3) H3 (by decide) (by unfold length;decide) (addi 7 7 4095)
    (by cases a.preset <;> decide) (decode32 _ _ H3.board) (retireAddi _ _ H3.agree H3.board _ _ _)
    rfl 7 (addr (a.requested - (i+1))) (by decide) (by
      change cpuPut _ 7 (s3.reg 7 + (4095 : BitVec 12).signExtend 64) = _
      have dec : addr (a.requested - i) + (4095 : BitVec 12).signExtend 64 = addr (a.requested - (i+1)) := by
        rw [show a.requested - i = a.requested - (i+1)+1 by omega,
          show addr (a.requested - (i+1)+1) = addr (a.requested - (i+1)) + addr 1 from BitVec.ofNat_add ..,BitVec.add_assoc,
          show addr 1 + (4095 : BitVec 12).signExtend 64 = 0#64 by decide,BitVec.add_zero]
      simp (config := {decide := true}) only [s3,s2,s1,putOther,h.left,dec])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s3 4) 7 (addr (a.requested - (i+1)))
  have cpu : cpuStep s4 (br 0 0 8168 .BEQ) = {s4 with pc := pcAt e 12} := by
    change (if decide (s4.reg 0 = s4.reg 0) then {s4 with pc := s4.pc + (8168 : BitVec 13).signExtend 64}
      else cpuAdvance s4 4) = _
    have pc : s4.pc + (8168 : BitVec 13).signExtend 64 = pcAt e 12 := by
      rw [H4.pc,pcAt,BitVec.add_assoc];rfl
    rw [ite_eq_left (by simp),pc]
  obtain ⟨v,f5,H5⟩ := branch (s := s4) H4 (by decide) (by unfold length;decide) (br 0 0 8168 .BEQ)
    (by cases a.preset <;> decide) (decode36 _ _ H4.board)
    (NodeStreamList.retireBeq _ _ H4.agree H4.board 0 0 8168 (by decide)
      (H4.even (by decide) (by unfold length;decide))) rfl 12 cpu rfl
  refine ⟨v,_,⟨H5,h.mem,?_,?_,?_,?_⟩,fun _ rest => f1.pre (f2.pre (f3.pre (f4.pre (f5.pre rest))))⟩
  · change s4.reg 10 = _
    simp (config := {decide := true}) only [s4,s3,s2,s1,putOther,h.base]
  · change s4.reg 5 = _
    simp (config := {decide := true}) only [s4,s3,s2,s1,putOther,h.size]
  · change s4.reg 6 = _
    simp (config := {decide := true}) only [s4,s3,putOther,putSelf]
  · exact putSelf s3 4 7 (addr (a.requested - (i+1))) (by decide)


private theorem scanRun (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (h : Scanning e m a i 12 u s) (le : i+n = steps a) :
    Runs e m a u s (scanLog e a i n) := by
  suffices step : ∀ n i u s, Scanning e m a i 12 u s → i+n = steps a →
      (∀ j, n = j+1 → ∀ v t, Scanning e m a (i+1) 12 v t → Runs e m a v t (scanLog e a (i+1) j)) →
      Runs e m a u s (scanLog e a i n) by
    induction n generalizing i u s with
    | zero => exact step _ _ _ _ h le (by intros;omega)
    | succ j ih =>
      apply step _ _ _ _ h le
      intro k hk v t hv
      rw [show k = j by omega]
      exact ih _ hv (by omega)
  intro n i u s h le ih
  have H := h.ready
  let next := if a.requested ≤ i then 40 else 16
  have cpu : cpuStep s (br 7 0 28 .BEQ) = {s with pc := pcAt e next} := by
    change (if decide (s.reg 7 = s.reg 0) then {s with pc := s.pc + (28 : BitVec 13).signExtend 64}
      else cpuAdvance s 4) = _
    have pc : s.pc + (28 : BitVec 13).signExtend 64 = pcAt e 40 := by
      rw [H.pc,pcAt,BitVec.add_assoc];rfl
    have eq : s.reg 7 = s.reg 0 ↔ a.requested ≤ i := by rw [h.left];exact remaining he i
    simp only [decide_eq_true_eq,eq,next,pc]
    split
    · rfl
    · exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) H.pc 4)
  obtain ⟨v,f1,H1⟩ := branch H (by decide) (by unfold length;decide) (br 7 0 28 .BEQ)
    (by cases a.preset <;> decide) (decode12 _ _ H.board)
    (NodeStreamList.retireBeq _ _ H.agree H.board 7 0 28 (by decide)
      (H.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  by_cases hz : a.requested ≤ i
  · have eq : n = 0 := by unfold steps at le;omega
    subst n
    rw [scanLog,ite_eq_left hz]
    apply f1.pre
    have hpc : next = 40 := ite_eq_left hz
    have pos : s.reg 6 = addr (cut a) := by rw [h.pos,show i = steps a by omega];rfl
    rw [hpc] at H1 ⊢
    exact compact he ha H1 h.mem h.base pos h.size
  have hpc : next = 16 := ite_eq_right hz
  let t := {s with pc := pcAt e next}
  have K : Ready e a.preset 16 v t := by change Ready e a.preset _ v t at H1;exact hpc ▸ H1
  let dest := if i = a.events then 40 else 20
  have cpu2 : cpuStep t (br 6 5 24 .BEQ) = {t with pc := pcAt e dest} := by
    change (if decide (t.reg 6 = t.reg 5) then {t with pc := t.pc + (24 : BitVec 13).signExtend 64}
      else cpuAdvance t 4) = _
    have pc : t.pc + (24 : BitVec 13).signExtend 64 = pcAt e 40 := by
      rw [K.pc,pcAt,BitVec.add_assoc];rfl
    have eq : t.reg 6 = t.reg 5 ↔ i = a.events := by
      change s.reg 6 = s.reg 5 ↔ _
      rw [h.pos,h.size];exact boundary he (by omega)
    simp only [decide_eq_true_eq,eq,dest,pc]
    split
    · rfl
    · exact congrArg (fun pc => {t with pc := pc}) (advanceAt (s := t) K.pc 4)
  obtain ⟨w,f2,H2⟩ := branch K (by decide) (by unfold length;decide) (br 6 5 24 .BEQ)
    (by cases a.preset <;> decide) (decode16 _ _ K.board)
    (NodeStreamList.retireBeq _ _ K.agree K.board 6 5 24 (by decide)
      (K.even (by decide) (by unfold length;decide))) rfl dest cpu2 rfl
  cases n with
  | zero =>
    rw [scanLog,ite_eq_right hz]
    apply f1.pre
    apply f2.pre
    have fin : dest = 40 := ite_eq_left (by unfold steps at le;omega)
    have pos : s.reg 6 = addr (cut a) := by rw [h.pos,show i = steps a by omega];rfl
    rw [fin] at H2 ⊢
    exact compact he ha H2 h.mem h.base pos h.size
  | succ j =>
    rw [scanLog]
    apply f1.pre
    apply f2.pre
    have hi := beforeLast le
    have fin : dest = 20 := ite_eq_right (Nat.ne_of_lt hi.2)
    rw [fin] at H2 ⊢
    obtain ⟨v',t',hv,go⟩ := advanceEvent (s := {t with pc := pcAt e 20}) (u := w) he ha
      ⟨H2,h.mem,h.base,h.size,h.pos,h.left⟩ hi.2 hi.1
    exact go _ (ih j rfl v' t' hv)

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.amount :: readLog e 4 (lenPtr a) :: quiet e 8 :: scanLog e a 0 (steps a)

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
  have arg0 : s0.reg 10 = addr a.list := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.amount := h.argRegs 1 (by simp [argsList])

  have al := he.listAligned
  obtain ⟨u4,f0,H4⟩ := read ha H0 (by decide) (by unfold length;decide)
    11 a.amount 8 0 a.requested (by rw [mem];exact he.amountEq) he.amountFit he.amountAligned
    ha.2.2.2 (fun _ hq => .inl hq) 7 (by decide) 0
    (by rw [arg1];exact BitVec.add_zero _) (by decide)
    (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 7 (addr a.requested)
  obtain ⟨u8,f4,H8⟩ := read (s := s4) ha H4 (by decide) (by unfold length;decide)
    10 a.list (24+a.size) 16 a.size (by change u64At s0.mem _ = _;rw [mem];exact he.sizeEq)
    he.listFit (by omega) ha.2.2.1 (fun _ hq => .inr hq) 5 (by omega) 16 (by
      rw [show s4.reg 10 = s0.reg 10 from putOther _ _ _ _ _ (by decide),arg0]
      exact (BitVec.ofNat_add ..).symm) (by decide)
    (by cases a.preset <;> decide) (decode4 _ _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 5 (addr a.size)
  have run : Runs e m a m0 s0 (footprint e m a) := by
    unfold footprint
    apply f0.pre
    apply f4.pre
    obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold length;decide) (addi 6 0 0)
      (by cases a.preset <;> decide) (decode8 _ _ H8.board) (retireAddi _ _ H8.agree H8.board _ _ _)
      rfl 6 0 (by decide) rfl (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
    let s12 := cpuPut (cpuAdvance s8 4) 6 0
    apply f8.pre
    apply scanRun (s := s12) he ha (steps a) 0 _ (Nat.zero_add _)
    refine ⟨H12,mem,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s12,s8,s4,putOther,arg0]
    · simp (config := {decide := true}) only [s12,s8,putOther,putSelf]
    · rw [first he];exact putSelf _ _ _ _ (by decide)
    · simp (config := {decide := true}) only [s12,s8,s4,putOther,putSelf,Nat.sub_zero]
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.NodeOutConsume
