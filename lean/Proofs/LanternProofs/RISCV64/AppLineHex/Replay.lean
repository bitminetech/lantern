import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.AppLineHex.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.AppLineHex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineHex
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 29 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 17 ∧ r ≠ 16 ∧ r ≠ 12 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 29 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ length p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 17 ∨ dst  = 16 ∨ dst = 12 ∨ dst = 30 ∨ dst = 31)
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
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 17 ∨ rd  = 16 ∨ rd = 12 ∨ rd = 30 ∨ rd = 31)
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
  source : s.reg 10 = addr (src a+n/2)
  phase : s.reg 29 = Lantern.Reference.AppLineHex.shift n
  ptr : s.reg 12 = addr (a.line+a.used+n)
  counter : s.reg 5 = addr left
  done : Progress m a s.mem n

private theorem formatByte {n left : Nat} {p : Addr} (h : Moving e m a n left u s)
    (V : Ready e a.preset 56 v (cpuPut (cpuAdvance s 4) 28 ((s.mem p).zeroExtend 64))) :
    ∃ w b, Ready e a.preset 88 w b ∧ b.mem = s.mem ∧ (b.reg 28).setWidth 8 = digit (s.mem p) n ∧
      b.reg 10 = addr (src a+n/2) ∧ b.reg 12 = addr (a.line+a.used+n) ∧ b.reg 5 = addr left ∧
      b.reg 29 = Lantern.Reference.AppLineHex.shift n ∧ ∀ l, Runs e m a w b l → Runs e m a v
        (cpuPut (cpuAdvance s 4) 28 ((s.mem p).zeroExtend 64)) (quiet e 56 :: quiet e 60 :: quiet e 64 :: quiet e 68 :: quiet e 72 :: quiet e 76 :: quiet e 80 :: quiet e 84 :: l) := by
  let t := cpuPut (cpuAdvance s 4) 28 ((s.mem p).zeroExtend 64)
  let x := nibble (s.mem p) n
  let c0 := (x+6) >>> (4:Nat)
  let value := x + c0*39 + 48
  obtain ⟨u60,f56,H60⟩ := setReg (s := t) V (by decide) (by unfold length;decide) (alu 28 28 29 .SRL)
    (by cases a.preset <;> decide) (decode56 _ _ V.board)
    (retire56 _ _ V.agree V.board) rfl 28 ((s.mem p).zeroExtend 64 >>> (Lantern.Reference.AppLineHex.shift n).toNat) (by decide) (by
      change cpuPut (cpuAdvance t 4) 28 (t.reg 28 >>> ((t.reg 29).toNat % 64)) = _
      simp (config := {decide := true}) only [t,h.phase,putOther,putSelf]
      rw [show (Lantern.Reference.AppLineHex.shift n).toNat % 64 = (Lantern.Reference.AppLineHex.shift n).toNat by unfold Lantern.Reference.AppLineHex.shift;split <;> rfl])
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨V.pc,V.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance t 4) 28 ((s.mem p).zeroExtend 64 >>> (Lantern.Reference.AppLineHex.shift n).toNat)
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold length;decide) (.Make_instruction_I (.ITYPE (15,.Regidx 28,.Regidx 28,.ANDI)))
    (by cases a.preset <;> decide) (decode60 _ _ H60.board)
    (retire60 _ _ H60.agree H60.board) rfl 28 (x) (by decide) (by
      change cpuPut (cpuAdvance s60 4) 28 (s60.reg 28 &&& 15) = _
      simp (config := {decide := true}) only [s60,x,nibble,putOther,putSelf])
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 28 (x)
  obtain ⟨u68,f64,H68⟩ := setReg (s := s64) H64 (by decide) (by unfold length;decide) (addi 6 28 6)
    (by cases a.preset <;> decide) (decode64 _ _ H64.board)
    (retireAddi _ _ H64.agree H64.board _ _ _) rfl 6 (x+6) (by decide) (by
      change cpuPut (cpuAdvance s64 4) 6 (s64.reg 28 + 6) = _
      simp (config := {decide := true}) only [s64,putOther,putSelf])
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 6 (x+6)
  obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide) (by unfold length;decide) (lantern_store_size.shift 6 6 4 .SRLI)
    (by cases a.preset <;> decide) (decode68 _ _ H68.board)
    (retireSrl _ _ H68.agree H68.board _ _ _) rfl 6 (c0) (by decide) (by
      change cpuPut (cpuAdvance s68 4) 6 (s68.reg 6 >>> (4:Nat)) = _
      simp (config := {decide := true}) only [s68,c0,putOther,putSelf])
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 6 (c0)
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold length;decide) (addi 7 0 39)
    (by cases a.preset <;> decide) (decode72 _ _ H72.board)
    (retireAddi _ _ H72.agree H72.board _ _ _) rfl 7 (39) (by decide) (by
      change cpuPut (cpuAdvance s72 4) 7 (s72.reg 0 + 39) = _
      rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 7 (39)
  obtain ⟨u80,f76,H80⟩ := setReg (s := s76) H76 (by decide) (by unfold length;decide) (mulInst)
    (by cases a.preset <;> decide) (decode76 _ _ H76.board)
    (retire76 _ _ H76.agree H76.board) rfl 6 (c0*39) (by decide) (by
      change cpuPut (cpuAdvance s76 4) 6 (mult_to_bits_half .Signed .Signed (s76.reg 6) (s76.reg 7) .Low) = _
      simp (config := {decide := true}) only [s76,s72,lantern_initialize_beacon_state_from_eth1_size.mulLowExact,putOther,putSelf])
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 6 (c0*39)
  obtain ⟨u84,f80,H84⟩ := setReg (s := s80) H80 (by decide) (by unfold length;decide) (alu 28 28 6 .ADD)
    (by cases a.preset <;> decide) (decode80 _ _ H80.board)
    (retireAdd _ _ H80.agree H80.board _ _ _) rfl 28 (x+c0*39) (by decide) (by
      change cpuPut (cpuAdvance s80 4) 28 (s80.reg 28 + s80.reg 6) = _
      simp (config := {decide := true}) only [s80,s76,s72,s68,s64,putOther,putSelf])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 28 (x+c0*39)
  obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide) (by unfold length;decide) (addi 28 28 48)
    (by cases a.preset <;> decide) (decode84 _ _ H84.board)
    (retireAddi _ _ H84.agree H84.board _ _ _) rfl 28 (value) (by decide) (by
      change cpuPut (cpuAdvance s84 4) 28 (s84.reg 28 + 48) = _
      simp (config := {decide := true}) only [s84,value,putOther,putSelf])
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 28 (value)
  refine ⟨u88,s88,H88,rfl,?_,?_,?_,?_,?_,fun _ rest => (f56.pre (f60.pre (f64.pre (f68.pre (f72.pre (f76.pre (f80.pre (f84.pre rest))))))))⟩
  · rw [show s88.reg 28 = value from putSelf _ _ _ _ (by decide)]
    exact (digitEq (s.mem p) n).2
  · simp (config := {decide := true}) only [s88,s84,s80,s76,s72,s68,s64,s60,t,h.source,putOther,putSelf]
  · simp (config := {decide := true}) only [s88,s84,s80,s76,s72,s68,s64,s60,t,h.ptr,putOther,putSelf]
  · simp (config := {decide := true}) only [s88,s84,s80,s76,s72,s68,s64,s60,t,h.counter,putOther,putSelf]
  · simp (config := {decide := true}) only [s88,s84,s80,s76,s72,s68,s64,s60,t,h.phase,putOther,putSelf]

private theorem copyByte (he : Entry m a) (ha : admitted e m a)
    {n left : Nat} (h : Moving e m a n left u s) (hi : n < count a) :
    ∃ w t, Ready e a.preset 92 w t ∧ t.reg 10 = addr (src a+n/2) ∧
      t.reg 12 = addr (a.line+a.used+n) ∧ t.reg 5 = addr left ∧ t.reg 29 = Lantern.Reference.AppLineHex.shift n ∧ Progress m a t.mem (n+1) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (rb e 52 (src a+n/2) ::
      quiet e 56 :: quiet e 60 :: quiet e 64 :: quiet e 68 :: quiet e 72 :: quiet e 76 :: quiet e 80 :: quiet e 84 :: wb e 88 (dst a+n) :: l) := by
  have H := h.ready
  have b := bounds he
  let p := addr (src a+n/2)
  have loc : s.reg 10 + (0 : BitVec 12).signExtend 64 = p := by
    rw [h.source];exact BitVec.add_zero _
  have perm : e.canRead p 1 = true :=
    ha.2.1.readPerm _ (readAllowed he hi)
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
    (by cases a.preset <;> decide) (decode52 _ _ H.board) rd rfl 28
    ((s.mem p).zeroExtend 64) (by decide) (by
      change cpuPut _ 28 ((s.mem (s.reg 10 + (0 : BitVec 12).signExtend 64)).zeroExtend 64) = _
      rw [loc])
    (ev := rb e 52 (src a+n/2)) (Event.mk.injEq .. |>.mpr
      ⟨H.pc,H.sp,congrArg (fun x => [DataAccess.mk false x 1]) loc,rfl⟩)
  obtain ⟨u88,s88,H88,mem88,digitVal,src88,ptr88,cnt88,ph88,pre⟩ := formatByte (p := p) h V
  have ptr : s88.reg 12 + (8 : BitVec 12).signExtend 64 = addr (dst a+n) := by
    rw [ptr88,
      show (8 : BitVec 12).signExtend 64 = addr 8 by decide,← BitVec.ofNat_add,
      show a.line+a.used+n+8 = dst a+n by unfold dst;omega]
  have ram : RAMWindow (s88.reg 12 + (8 : BitVec 12).signExtend 64) 1 := by
    rw [ptr,show dst a+n = a.line+(8+a.used+n) by unfold dst;omega,show addr (a.line+(8+a.used+n)) = addr a.line+addr (8+a.used+n) from BitVec.ofNat_add ..]
    exact ha.2.2.2.2.offset (k := 8+a.used+n) (by unfold total at b;omega)

  obtain ⟨w,rw',bw,aw,sys'⟩ := retireByte u88 s88 H88.agree H88.board 12 28 8 ram
  have st : Retired e.canRead u88 s88 4 emitByte := ⟨w,rw',bw,aw,sys'⟩
  let post := writeMem1 s.mem (addr (dst a+n)) (digit (s.mem p) n)
  let c := {cpuAdvance s88 4 with mem := post}
  have cpu : cpuStep s88 emitByte = c := by
    change {cpuAdvance s88 4 with mem := writeMem1 s88.mem (s88.reg 12 + (8 : BitVec 12).signExtend 64) ((s88.reg 28).setWidth 8)} = _
    rw [ptr,digitVal,mem88]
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
  obtain ⟨z,f2,Z⟩ := exec32 (s := s88) H88 (by decide) (by unfold length;decide) emitByte
    (by cases a.preset <;> decide) (decode88 _ _ H88.board) st rfl cpu
    (ev := wb e 88 (dst a+n)) (Event.mk.injEq .. |>.mpr
      ⟨H88.pc,H88.sp,congrArg (fun x => [DataAccess.mk true x 1]) ptr,rfl⟩) (j := 92)
    (advanceAt (s := s88) H88.pc 4) code H88.saved
  exact ⟨z,c,Z,src88,ptr88,cnt88,ph88,done,fun _ rest => f1.pre (pre _ (f2.pre rest))⟩

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 116,quiet e 120]
  | n,left+1 => rb e 52 (src a+n/2) ::
    quiet e 56 :: quiet e 60 :: quiet e 64 :: quiet e 68 :: quiet e 72 :: quiet e 76 :: quiet e 80 :: quiet e 84 ::
    wb e 88 (dst a+n) ::
    quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: quiet e 108 :: quiet e 112 :: loopLog e a (n+1) left

private theorem bump (he : Entry m a) (ha : admitted e m a)
    {n left : Nat} (H : Ready e a.preset 92 u s)
    (source : s.reg 10 = addr (src a+n/2)) (phase : s.reg 29 = Lantern.Reference.AppLineHex.shift n) (ptr : s.reg 12 = addr (a.line+a.used+n))
    (counter : s.reg 5 = addr (left+1)) (hc : Progress m a s.mem (n+1))
    (le : n+(left+1) = count a)
    (ih : ∀ i, left = i+1 → ∀ {v t}, Moving e m a (n+1) (i+1) v t →
      Runs e m a v t (loopLog e a (n+1) (i+1))) :
    Runs e m a u s (quiet e 92 :: quiet e 96 :: quiet e 100 :: quiet e 104 :: quiet e 108 :: quiet e 112 :: loopLog e a (n+1) left) := by
  obtain ⟨u96,f92,H96⟩ := setReg (s := s) H (by decide) (by unfold length;decide) (.Make_instruction_I (.ITYPE (4,.Regidx 29,.Regidx 29,.XORI)))
    (by cases a.preset <;> decide) (decode92 _ _ H.board)
    (retire92 _ _ H.agree H.board) rfl 29 (Lantern.Reference.AppLineHex.shift (n+1)) (by decide) (by
      change cpuPut (cpuAdvance s 4) 29 (s.reg 29 ^^^ 4) = _
      rw [phase,toggle])
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s 4) 29 (Lantern.Reference.AppLineHex.shift (n+1))
  obtain ⟨u100,f96,H100⟩ := setReg (s := s96) H96 (by decide) (by unfold length;decide) (lantern_store_size.shift 6 29 2 .SRLI)
    (by cases a.preset <;> decide) (decode96 _ _ H96.board)
    (retireSrl _ _ H96.agree H96.board _ _ _) rfl 6 (Lantern.Reference.AppLineHex.shift (n+1) >>> (2:Nat)) (by decide) (by
      change cpuPut (cpuAdvance s96 4) 6 (s96.reg 29 >>> (2:Nat)) = _
      simp (config := {decide := true}) only [s96,putOther,putSelf])
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 6 (Lantern.Reference.AppLineHex.shift (n+1) >>> (2:Nat))
  obtain ⟨u1,f0,H1⟩ := setReg (s := s100) H100 (by decide) (by unfold length;decide) (alu 10 10 6 .ADD)
    (by cases a.preset <;> decide) (decode100 _ _ H100.board)
    (retireAdd _ _ H100.agree H100.board _ _ _) rfl 10 (addr (src a+(n+1)/2)) (by decide) (by
      change cpuPut (cpuAdvance s100 4) 10 (s100.reg 10 + s100.reg 6) = _
      simp (config := {decide := true}) only [s100,s96,source,cursor,putOther,putSelf])
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s1 := cpuPut (cpuAdvance s100 4) 10 (addr (src a+(n+1)/2))
  obtain ⟨u2,f1,H2⟩ := setReg (s := s1) H1 (by decide) (by unfold length;decide) (addi 12 12 1)
    (by cases a.preset <;> decide) (decode104 _ _ H1.board)
    (retireAddi _ _ H1.agree H1.board _ _ _) rfl 12 (addr (a.line+a.used+(n+1))) (by decide) (by
      change cpuPut _ 12 (s1.reg 12 + (1 : BitVec 12).signExtend 64) = _
      rw [show s1.reg 12 = s.reg 12 by simp (config := {decide := true}) only [s1,s100,s96,putOther,putSelf],ptr,
        show (1 : BitVec 12).signExtend 64 = addr 1 from rfl,← BitVec.ofNat_add]
      simp only [Nat.add_assoc])
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  let s2 := cpuPut (cpuAdvance s1 4) 12 (addr (a.line+a.used+(n+1)))
  let s3 := cpuPut (cpuAdvance s2 4) 5 (addr left)
  obtain ⟨u3,f2,H3⟩ := setReg (s := s2) H2 (by decide) (by unfold length;decide) (addi 5 5 (4095))
    (by cases a.preset <;> decide) (decode108 _ _ H2.board)
    (retireAddi _ _ H2.agree H2.board _ _ _) rfl 5 (addr left) (by decide) (by
      change cpuPut (cpuAdvance s2 4) 5 (s2.reg 5 + ((4095) : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [s2,s1,s100,s96,putOther,counter]
      have hh : addr (left+1) + (4095 : BitVec 12).signExtend 64 = addr left := by
        unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
      rw [hh])
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)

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
  have taken : s3.pc + (8132 : BitVec 13).signExtend 64 = pcAt e (52) := by
    rw [H3.pc,pcAt,BitVec.add_assoc]
    unfold pcAt
    apply congrArg (fun x => e.base+x)
    decide
  let next := if left ≠ 0 then 52 else 116
  have cpu : cpuStep s3 (br 5 0 8132 .BNE) = {s3 with pc := pcAt e next} := by
    change (if decide (s3.reg 5 ≠ s3.reg 0) then {s3 with pc := s3.pc + (8132 : BitVec 13).signExtend 64}
      else cpuAdvance s3 4) = _
    simp only [decide_eq_true_eq,nz,taken,next]
    split
    · rfl
    · exact congrArg (fun pc => {s3 with pc := pc}) (advanceAt (s := s3) H3.pc 4)
  obtain ⟨v,f3,H4⟩ := branch (s := s3) H3 (by decide) (by unfold length;decide) (br 5 0 8132 .BNE)
    (by cases a.preset <;> decide) (decode112 _ _ H3.board)
    (retireBne _ _ H3.agree H3.board 5 0 8132 (by cases a.preset <;> decide)
      (H3.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  apply f92.pre
  apply f96.pre
  apply f0.pre
  apply f1.pre
  apply f2.pre
  apply f3.pre
  let t := {s3 with pc := pcAt e next}
  have ht : Ready e a.preset next v t := H4


  cases left with
  | zero =>
    rw [show n+1 = count a by omega] at hc
    change Ready e a.preset 116 v t at ht
    exact finish ha ht (after he hc) (by decide) (by unfold length;decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode116 _ _ ht.board) (decode120 _)
  | succ j =>
    apply ih j rfl

    refine ⟨ht,?_,?_,?_,cnt,hc⟩
    · change s3.reg 10 = _
      simp (config := {decide := true}) only [s3,s2,s1,putSelf,putOther]
    · change s3.reg 29 = _
      simp (config := {decide := true}) only [s3,s2,s1,s100,s96,putOther,putSelf]
    · change s3.reg 12 = _
      simp (config := {decide := true}) only [s3,s2,putSelf,putOther]

private theorem loop (he : Entry m a) (ha : admitted e m a) {n left : Nat}
    (h0 : Moving e m a n (left+1) u s) (le : n+(left+1) = count a) :
    Runs e m a u s (loopLog e a n (left+1)) := by
  induction left generalizing s u n with
  | _ =>
    rw [loopLog]
    have hi : n < count a := by omega

    obtain ⟨v,t,ready,src,ptr,cnt,phase,hc,pre⟩ := copyByte he ha h0 hi
    apply pre
    apply bump he ha ready src phase ptr cnt hc le
    first
    | exact fun _ h => (Nat.succ_ne_zero _ h.symm).elim
    | rename_i i ih
      intro j eq b c hc
      cases eq
      exact ih hc (by omega)



def tailLog (e : Env) (a : Args) :=
  quiet e 24 :: if count a = 0 then [quiet e 116,quiet e 120] else
    readLog e 28 a.slice :: quiet e 32 :: quiet e 36 :: writeLog e 40 a.line ::
    quiet e 44 :: quiet e 48 :: loopLog e a 0 (count a)

def footprint (e : Env) (_m : Memory) (a : Args) :=
  readLog e 0 (a.slice+8) :: readLog e 4 a.line :: quiet e 8 :: quiet e 12 :: quiet e 16 ::
    if a.size ≤ 512-a.used then tailLog e a else quiet e 20 :: tailLog e a

private theorem dispatch (he : Entry m a) (ha : admitted e m a)
    (H24 : Ready e a.preset 24 u s) (mem : s.mem = m)
    (bytes : s.reg 10 = addr a.bytes) (slice : s.reg 11 = addr a.slice)
    (linePtr : s.reg 12 = addr a.line) (len : s.reg 7 = addr a.used) (cap : s.reg 5 = addr (count a)) :
    Runs e m a u s (tailLog e a) := by
  have b := bounds he
  let next := if count a = 0 then 116 else 28
  have cpu : cpuStep s (br 5 0 92 .BEQ) = {s with pc := pcAt e next} := by
    change (if decide (s.reg 5 = s.reg 0) then
      {s with pc := s.pc + (92 : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    have taken : s.pc + (92 : BitVec 13).signExtend 64 = pcAt e 116 := by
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
  obtain ⟨u28,f24,H⟩ := branch H24 (by decide) (by unfold length;decide) (br 5 0 92 .BEQ)
    (by cases a.preset <;> decide) (decode24 _ _ H24.board)
    (NodeStreamList.retireBeq _ _ H24.agree H24.board 5 0 92 (by decide)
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
      rw [mem];apply after he;rw [stop];exact empty he stop
    exact finish ha H28 post (by decide) (by unfold length;decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode116 _ _ H28.board) (decode120 _)
  next nz =>
    rw [ite_eq_right nz] at H28
    obtain ⟨u32,f28,H32⟩ := read (s := s28) ha H28 (by decide) (by unfold length;decide)
      11 a.slice 16 0 a.offset (by change u64At s.mem _ = _;rw [mem];exact he.offsetEq)
      he.sliceFit he.sliceAligned ha.2.2.2.1 (fun _ hq => .inl hq) 28 (by decide) 0
      (by change s.reg 11 + 0#64 = _;rw [slice,BitVec.add_zero];rfl) (by decide)
      (by cases a.preset <;> decide) (decode28 _ _ H28.board)
    let s32 := cpuPut (cpuAdvance s28 4) 28 (addr a.offset)
    obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold length;decide) (alu 10 10 28 .ADD)
      (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireAdd _ _ H32.agree H32.board _ _ _)
      rfl 10 (addr (src a)) (by decide) (by
        change cpuPut _ 10 (s32.reg 10 + s32.reg 28) = _
        have ptr : s28.reg 10 = addr a.bytes := bytes
        simp (config := {decide := true}) only [s32,putOther,putSelf,ptr,← BitVec.ofNat_add];rfl)
      (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
    let s36 := cpuPut (cpuAdvance s32 4) 10 (addr (src a))
    have len' : s28.reg 7 = addr a.used := len
    have cap' : s28.reg 5 = addr (count a) := cap
    have line' : s28.reg 12 = addr a.line := linePtr
    obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold length;decide) (alu 6 7 5 .ADD)
      (by cases a.preset <;> decide) (decode36 _ _ H36.board) (retireAdd _ _ H36.agree H36.board _ _ _)
      rfl 6 (addr (total a)) (by decide) (by
        change cpuPut _ 6 (s36.reg 7 + s36.reg 5) = _
        simp (config := {decide := true}) only [s36,s32,putOther,len',cap',← BitVec.ofNat_add];rfl)
      (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
    let s40 := cpuPut (cpuAdvance s36 4) 6 (addr (total a))
    have ptr : s40.reg 12 = addr a.line := by
      simp (config := {decide := true}) only [s40,s36,s32,putOther,line']
    obtain ⟨u44,f40,H44,w⟩ := write (s := s40) ha H40 (by decide) (by unfold length;decide)
      6 12 0 a.line (total a) (by rw [ptr];exact BitVec.add_zero _) (putSelf _ _ _ _ (by decide))
      (by unfold Fits;omega) he.lineAligned (window ha.2.2.2.2 (by omega) (by omega))
      (by omega) (fun _ h => .inl h)
      (by cases a.preset <;> decide) (decode40 _ _ H40.board)
    let buf := store64Mem s40.mem (addr a.line) (addr (total a))
    let s44 := {cpuAdvance s40 4 with mem := buf}
    have w0 : Write m a.line (total a) buf := by rw [← mem];exact w
    obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold length;decide) (alu 12 12 7 .ADD)
      (by cases a.preset <;> decide) (decode44 _ _ H44.board) (retireAdd _ _ H44.agree H44.board _ _ _)
      rfl 12 (addr (a.line+a.used)) (by decide) (by
        change cpuPut _ 12 (s40.reg 12 + s40.reg 7) = _
        rw [ptr]
        simp (config := {decide := true}) only [s40,s36,s32,putOther,len',← BitVec.ofNat_add])
      (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
    let s48 := cpuPut (cpuAdvance s44 4) 12 (addr (a.line+a.used))
    obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold length;decide) (addi 29 0 4)
      (by cases a.preset <;> decide) (decode48 _ _ H48.board)
      (retireAddi _ _ H48.agree H48.board _ _ _) rfl 29 (4) (by decide) (by
        change cpuPut (cpuAdvance s48 4) 29 (s48.reg 0 + 4) = _
        rfl)
      (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
    let s52 := cpuPut (cpuAdvance s48 4) 29 (4)
    have moving : Moving e m a 0 (count a) u52 s52 := by
      refine ⟨H52,?_,putSelf _ _ _ _ (by decide),?_,?_,start w0⟩
      · rw [show s52.reg 10 = s48.reg 10 from putOther _ _ _ _ _ (by decide),show s48.reg 10 = s44.reg 10 from putOther _ _ _ _ _ (by decide)]
        change s40.reg 10 = _
        simp (config := {decide := true}) only [s40,s36,putOther,putSelf,Nat.zero_div,Nat.add_zero]
      · simp (config := {decide := true}) only [s52,s48,putOther,putSelf,Nat.add_zero]
      · rw [show s52.reg 5 = s48.reg 5 from putOther _ _ _ _ _ (by decide),show s48.reg 5 = s44.reg 5 from putOther _ _ _ _ _ (by decide)]
        change s40.reg 5 = _
        simp (config := {decide := true}) only [s40,s36,s32,putOther,cap']
    apply f28.pre
    apply f32.pre
    apply f36.pre
    apply f40.pre
    apply f44.pre
    apply f48.pre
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

  have arg2 : s0.reg 12 = addr a.line := h.argRegs 2 (by simp [argsList])
  have b := bounds he
  have al := he.sliceAligned
  obtain ⟨u4,f0,H4⟩ := read ha H0 (by decide) (by unfold length;decide)
    11 a.slice 16 8 a.size (by rw [mem];exact he.sizeEq) he.sliceFit (by omega)
    ha.2.2.2.1 (fun _ hq => .inl hq) 5 (by decide) 8
    (by rw [arg1];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide)
    (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr a.size)
  obtain ⟨u8,f4,H8⟩ := read (s := s4) ha H4 (by decide) (by unfold length;decide)
    12 a.line 520 0 a.used (by change u64At s0.mem _ = _;rw [mem];exact he.usedEq)
    he.lineFit he.lineAligned ha.2.2.2.2 (fun _ hq => .inr (.inl hq)) 7 (by decide) 0 (by
      rw [show s4.reg 12 = s0.reg 12 from putOther _ _ _ _ _ (by decide),arg2]
      exact BitVec.add_zero _) (by decide)
    (by cases a.preset <;> decide) (decode4 _ _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 7 (addr a.used)
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold length;decide) (addi 6 0 512)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board) (retireAddi _ _ H8.agree H8.board _ _ _)
    rfl 6 (addr 512) (by decide) rfl
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 6 (addr 512)
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold length;decide) (alu 6 6 7 .SUB)
    (by cases a.preset <;> decide) (decode12 _ _ H12.board) (retireSub _ _ H12.agree H12.board _ _ _)
    rfl 6 (addr (512-a.used)) (by decide) (by
      change cpuPut _ 6 (s12.reg 6 - s12.reg 7) = _
      simp (config := {decide := true}) only [s12,s8,putOther,putSelf]
      have sub : addr 512 - addr a.used = addr (512-a.used) := by
        rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,Nat.sub_add_cancel he.room]
      rw [sub])
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 6 (addr (512-a.used))
  have cutoff : s16.reg 5 = addr a.size := by
    simp (config := {decide := true}) only [s16,s12,s8,s4,putOther,putSelf,arg0,arg1,arg2]
  have stop : s16.reg 6 = addr (512-a.used) := by
    simp (config := {decide := true}) only [s16,s12,s8,s4,putOther,putSelf,arg0,arg1,arg2]
  have db : s16.reg 10 = addr a.bytes := by
    simp (config := {decide := true}) only [s16,s12,s8,s4,putOther,putSelf,arg0,arg1,arg2]
  have slice : s16.reg 11 = addr a.slice := by
    simp (config := {decide := true}) only [s16,s12,s8,s4,putOther,putSelf,arg0,arg1,arg2]
  have linePtr : s16.reg 12 = addr a.line := by
    simp (config := {decide := true}) only [s16,s12,s8,s4,putOther,putSelf,arg0,arg1,arg2]
  have used : s16.reg 7 = addr a.used := by
    simp (config := {decide := true}) only [s16,s12,s8,s4,putOther,putSelf,arg0,arg1,arg2]
  let next := if a.size ≤ (512-a.used) then 24 else 20
  have cpu : cpuStep s16 (br 6 5 8 .BGEU) = {s16 with pc := pcAt e next} := by
    change (if decide ((s16.reg 5).toNat ≤ (s16.reg 6).toNat) then
      {s16 with pc := s16.pc + (8 : BitVec 13).signExtend 64} else cpuAdvance s16 4) = _
    have taken : s16.pc + (8 : BitVec 13).signExtend 64 = pcAt e 24 := by
      rw [H16.pc,pcAt,BitVec.add_assoc];rfl
    simp only [cutoff,stop,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.size < 2^64),
      Nat.mod_eq_of_lt (by omega : (512-a.used) < 2^64),decide_eq_true_eq,next,taken]
    split
    · rfl
    · exact congrArg (fun pc => {s16 with pc := pc}) (advanceAt (s := s16) H16.pc 4)
  obtain ⟨u20,f16,H⟩ := branch (s := s16) H16 (by decide) (by unfold length;decide) (br 6 5 8 .BGEU)
    (by cases a.preset <;> decide) (decode16 _ _ H16.board)
    (retireBgeu _ _ H16.agree H16.board 6 5 8 (by decide)
      (H16.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  have run : Runs e m a m0 s0 (footprint e m a) := by
    unfold footprint
    apply f0.pre
    apply f4.pre
    apply f8.pre
    apply f12.pre
    apply f16.pre
    let s20 := {s16 with pc := pcAt e next}
    have H20 : Ready e a.preset next u20 s20 := H
    unfold next at H20
    split
    next yes =>
      rw [ite_eq_left yes] at H20
      exact dispatch he ha H20 mem db slice linePtr used (by unfold count;rw [Nat.min_eq_left yes];exact cutoff)
    next no =>
      rw [ite_eq_right no] at H20
      obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by decide) (by unfold length;decide) (addi 5 6 0)
        (by cases a.preset <;> decide) (decode20 _ _ H20.board) (retireAddi _ _ H20.agree H20.board _ _ _)
        rfl 5 (addr (512-a.used)) (by decide) (by
          change cpuPut _ 5 (s16.reg 6 + 0#64) = _
          rw [stop,BitVec.add_zero])
        (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
      apply f20.pre
      exact dispatch he ha H24 mem
        ((putOther s20 4 5 10 (addr (512-a.used)) (by decide)).trans db)
        ((putOther s20 4 5 11 (addr (512-a.used)) (by decide)).trans slice)
        ((putOther s20 4 5 12 (addr (512-a.used)) (by decide)).trans linePtr)
        ((putOther s20 4 5 7 (addr (512-a.used)) (by decide)).trans used)
        (by unfold count;rw [Nat.min_eq_right (by omega)];exact putSelf _ _ _ _ (by decide))
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.AppLineHex
