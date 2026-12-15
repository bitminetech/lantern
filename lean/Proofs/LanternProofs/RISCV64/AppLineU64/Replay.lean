import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.AppLineU64.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.AppLineU64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineU64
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




def widthLog (e : Env) : Nat → List Event → List Event
  | 0,l => l
  | i+1,l => quiet e 16 :: quiet e 20 :: quiet e 24 :: widthLog e i l

private theorem widthLoop {i n v : Nat} (H16 : Ready e a.preset 16 u s)
    (hv : v < 2^64) (num : s.reg 5 = addr v) (ten : s.reg 6 = 10)
    (cnt : s.reg 28 = addr n) (eq : width v = i) :
    ∃ w t, Ready e a.preset 28 w t ∧ t.mem = s.mem ∧ t.reg 28 = addr (n + i) ∧
      (∀ j, j = 6 ∨ j = 7 ∨ j = 10 ∨ j = 11 → t.reg j = s.reg j) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (widthLog e i l) := by
  induction i generalizing n v u s with
  | zero => have := positive v;omega
  | succ i ih =>
    let s16 := s
    obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold length;decide) (addi 28 28 1)
      (by cases a.preset <;> decide) (decode16 _ _ H16.board)
      (retireAddi _ _ H16.agree H16.board _ _ _) rfl 28 (addr (n+1)) (by decide) (by
        change cpuPut (cpuAdvance s16 4) 28 (s16.reg 28 + addr 1) = _
        rw [cnt,← BitVec.ofNat_add])
      (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
    let s20 := cpuPut (cpuAdvance s16 4) 28 (addr (n+1))
    obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by decide) (by unfold length;decide) (quotient 5)
      (by cases a.preset <;> decide) (decode20 _ _ H20.board)
      (retireDiv _ _ H20.agree H20.board 5 (by simp (config := {decide := true}) only [s20,s16,ten,putOther,putSelf])) rfl 5 (addr (v/10)) (by decide) (by
        change cpuPut (cpuAdvance s20 4) 5 (addr ((s20.reg 5).toNat / (s20.reg 6).toNat)) = _
        simp (config := {decide := true}) only [s20,s16,num,ten,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv,putOther,putSelf] <;> rfl)
      (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
    let s24 := cpuPut (cpuAdvance s20 4) 5 (addr (v/10))
    have val : s24.reg 5 = addr (v/10) := putSelf _ _ _ _ (by decide)
    have ne : s24.reg 5 ≠ s24.reg 0 ↔ v/10 ≠ 0 := by
      rw [val]
      change addr (v/10) ≠ 0 ↔ _
      rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : v/10 < 2^64)];rfl
    let next := if v/10 ≠ 0 then 16 else 28
    have cpu : cpuStep s24 (br 5 0 8184 .BNE) = {s24 with pc := pcAt e next} := by
      change (if decide (s24.reg 5 ≠ s24.reg 0) then
        {s24 with pc := s24.pc + (8184 : BitVec 13).signExtend 64} else cpuAdvance s24 4) = _
      have taken : s24.pc + (8184 : BitVec 13).signExtend 64 = pcAt e 16 := by
        rw [H24.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
      simp only [decide_eq_true_eq,ne,taken,next]
      split
      · rfl
      · exact congrArg (fun pc => {s24 with pc := pc}) (advanceAt (s := s24) H24.pc 4)
    obtain ⟨w,f24,J⟩ := branch (s := s24) H24 (by decide) (by unfold length;decide) (br 5 0 8184 .BNE)
      (by cases a.preset <;> decide) (decode24 _ _ H24.board)
      (retireBne _ _ H24.agree H24.board 5 0 8184 (by decide)
        (H24.even (by decide) (by unfold length;decide))) rfl next cpu rfl
    let t := {s24 with pc := pcAt e next}
    have keep (j : Reg) (hj : j = 6 ∨ j = 7 ∨ j = 10 ∨ j = 11) : t.reg j = s.reg j := by
      change s24.reg j = _
      rcases hj with rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) only [s24,s20,s16,putOther]
    have ct : t.reg 28 = addr (n+1) := by
      change s24.reg 28 = _
      simp (config := {decide := true}) only [s24,s20,putSelf,putOther]
    rw [divide] at eq
    by_cases z : v/10 = 0
    · rw [ite_eq_left z] at eq
      have zero : i = 0 := by omega
      subst i
      have j : next = 28 := ite_eq_right (by simp [z])
      have J' : Ready e a.preset 28 w t := by rw [← j];exact J
      exact ⟨w,t,J',rfl,ct,keep,fun _ r => f16.pre (f20.pre (f24.pre r))⟩
    · rw [ite_eq_right z] at eq
      have j : next = 16 := ite_eq_left z
      have J' : Ready e a.preset 16 w t := by rw [← j];exact J
      obtain ⟨w',t',ht,mem,sz,rest,pre⟩ := ih J' (by omega : v/10 < 2^64) val
        ((keep 6 (by simp)).trans ten) ct (by omega)
      refine ⟨w',t',ht,mem,by rw [sz];congr 1;omega,fun j h => (rest j h).trans (keep j h),?_⟩
      exact fun l r => f16.pre (f20.pre (f24.pre (pre l r)))

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

def emitLog (e : Env) (a : Args) (n : Nat) (l : List Event) :=
  if count a < n+1 then l else
    quiet e 68 :: quiet e 72 :: quiet e 76 :: quiet e 80 :: wb e 84 (dst a+n) :: l

def loopLog (e : Env) (a : Args) : Nat → List Event
  | 0 => [quiet e 100,quiet e 104]
  | n+1 => quiet e 60 :: quiet e 64 :: emitLog e a n
      (quiet e 88 :: quiet e 92 :: quiet e 96 :: loopLog e a n)

private structure Row (e : Env) (m : Memory) (a : Args) (n v : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a.preset 60 u s
  num : s.reg 5 = addr v
  ten : s.reg 6 = 10
  ptr : s.reg 7 = addr (a.line+a.used)
  left : s.reg 28 = addr n
  size : s.reg 29 = addr (count a)
  done : Progress m a s.mem n

private theorem arithmetic {n v : Nat} {s68 : CPU} (H68 : Ready e a.preset 68 u s68)
    (quo : s68.reg 30 = addr (v/10)) (ten : s68.reg 6 = 10) (num : s68.reg 5 = addr v)
    (ptr : s68.reg 7 = addr (a.line+a.used)) (cnt : s68.reg 28 = addr (n+1)) :
    ∃ w t, Ready e a.preset 84 w t ∧ t.mem = s68.mem ∧
      t.reg 10 = addr (a.line+a.used+(n+1)) ∧ t.reg 31 = addr (v%10+48) ∧
      (∀ j, j = 30 ∨ j = 6 ∨ j = 7 ∨ j = 28 ∨ j = 29 → t.reg j = s68.reg j) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s68
        (quiet e 68 :: quiet e 72 :: quiet e 76 :: quiet e 80 :: l) := by
  obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide) (by unfold length;decide) (mulInst)
    (by cases a.preset <;> decide) (decode68 _ _ H68.board)
    (retireProduct _ _ H68.agree H68.board) rfl 31 (addr (v/10*10)) (by decide) (by
      change cpuPut (cpuAdvance s68 4) 31 (mult_to_bits_half .Signed .Signed (s68.reg 30) (s68.reg 6) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,quo,ten];unfold addr;rw [BitVec.ofNat_mul];rfl)
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 31 (addr (v/10*10))
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold length;decide) (alu 31 5 31 .SUB)
    (by cases a.preset <;> decide) (decode72 _ _ H72.board)
    (retireSub _ _ H72.agree H72.board _ _ _) rfl 31 (addr (v%10)) (by decide) (by
      change cpuPut (cpuAdvance s72 4) 31 (s72.reg 5 - s72.reg 31) = _
      simp (config := {decide := true}) only [s72,num,putOther,putSelf]
      have hv' : addr v - addr (v/10*10) = addr (v%10) := by
        rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,show v%10+v/10*10 = v by omega]
      rw [hv'])
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 31 (addr (v%10))
  obtain ⟨u80,f76,H80⟩ := setReg (s := s76) H76 (by decide) (by unfold length;decide) (addi 31 31 48)
    (by cases a.preset <;> decide) (decode76 _ _ H76.board)
    (retireAddi _ _ H76.agree H76.board _ _ _) rfl 31 (addr (v%10+48)) (by decide) (by
      change cpuPut (cpuAdvance s76 4) 31 (s76.reg 31 + addr 48) = _
      simp (config := {decide := true}) only [s76,← BitVec.ofNat_add,putOther,putSelf])
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 31 (addr (v%10+48))
  obtain ⟨u84,f80,H84⟩ := setReg (s := s80) H80 (by decide) (by unfold length;decide) (alu 10 7 28 .ADD)
    (by cases a.preset <;> decide) (decode80 _ _ H80.board)
    (retireAdd _ _ H80.agree H80.board _ _ _) rfl 10 (addr (a.line+a.used+(n+1))) (by decide) (by
      change cpuPut (cpuAdvance s80 4) 10 (s80.reg 7 + s80.reg 28) = _
      simp (config := {decide := true}) only [s80,s76,s72,ptr,cnt,← BitVec.ofNat_add,putOther,putSelf])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 10 (addr (a.line+a.used+(n+1)))

  refine ⟨u84,s84,H84,rfl,putSelf _ _ _ _ (by decide),?_,?_,fun _ r => f68.pre (f72.pre (f76.pre (f80.pre r)))⟩
  · simp (config := {decide := true}) only [s84,s80,putOther,putSelf]
  · intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) only [s84,s80,s76,s72,putOther]

private theorem digitCase (he : Entry m a) (ha : admitted e m a) {n v : Nat}
    (h : Row e m a (n+1) v u s) (pref : Prefix a (n+1) v) :
    ∃ w t, Ready e a.preset 88 w t ∧ t.reg 30 = addr (v/10) ∧ t.reg 6 = 10 ∧
      t.reg 7 = addr (a.line+a.used) ∧ t.reg 28 = addr (n+1) ∧ t.reg 29 = addr (count a) ∧
      Progress m a t.mem n ∧ ∀ l, Runs e m a w t l →
        Runs e m a u s (quiet e 60 :: quiet e 64 :: emitLog e a n l) := by
  let s60 := s
  have H60 := h.ready
  have hv := pref.bound
  have le := pref.le
  have b := bounds he
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold length;decide) (quotient 30)
    (by cases a.preset <;> decide) (decode60 _ _ H60.board)
    (retireDiv _ _ H60.agree H60.board 30 (by rw [h.ten];decide)) rfl 30 (addr (v/10)) (by decide) (by
      change cpuPut (cpuAdvance s60 4) 30 (addr ((s60.reg 5).toNat / (s60.reg 6).toNat)) = _
      rw [h.num,h.ten,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv];rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 30 (addr (v/10))

  have x : s64.reg 29 = addr (count a) := by simp (config := {decide := true}) only [s64,s60,putOther,h.size]
  have y : s64.reg 28 = addr (n+1) := by simp (config := {decide := true}) only [s64,s60,putOther,h.left]
  let next := if count a < n+1 then 88 else 68
  have taken : s64.pc + (24 : BitVec 13).signExtend 64 = pcAt e 88 := by
    rw [H64.pc,pcAt,BitVec.add_assoc];rfl
  have even : Sail.BitVec.access (s64.pc + (24 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [taken]
    apply access0_of_mod2
    rw [pcAt,pcNat H64.code (by unfold length;decide)]
    have := H64.code.aligned
    omega
  have cpu : cpuStep s64 (br 29 28 24 .BLTU) = {s64 with pc := pcAt e next} := by
    change (if decide ((s64.reg 29).toNat < (s64.reg 28).toNat) then
      {s64 with pc := s64.pc + (24 : BitVec 13).signExtend 64} else cpuAdvance s64 4) = _
    simp only [x,y,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : count a < 2^64),
      Nat.mod_eq_of_lt (by omega : n+1 < 2^64),decide_eq_true_eq,next,taken]
    split
    · rfl
    · exact congrArg (fun pc => {s64 with pc := pc}) (advanceAt (s := s64) H64.pc 4)
  obtain ⟨u68,f64,J⟩ := branch (s := s64) H64 (by decide) (by unfold length;decide) (br 29 28 24 .BLTU)
    (by cases a.preset <;> decide) (decode64 _ _ H64.board)
    (retireBltu _ _ H64.agree H64.board 29 28 24 even) rfl next cpu rfl
  let s68 := {s64 with pc := pcAt e next}
  have quo : s68.reg 30 = addr (v/10) := putSelf s 4 30 (addr (v/10)) (by decide)
  have ten : s68.reg 6 = 10 := (putOther s 4 30 6 (addr (v/10)) (by decide)).trans h.ten
  have ptr : s68.reg 7 = addr (a.line+a.used) := (putOther s 4 30 7 (addr (v/10)) (by decide)).trans h.ptr
  have num : s68.reg 5 = addr v := (putOther s 4 30 5 (addr (v/10)) (by decide)).trans h.num
  have cnt : s68.reg 28 = addr (n+1) := y
  have sz : s68.reg 29 = addr (count a) := x
  by_cases drop : count a < n+1
  · have Hz : Ready e a.preset 88 u68 s68 := by rw [show 88 = next by simp [next,drop]];exact J
    refine ⟨_,_,Hz,quo,ten,ptr,cnt,sz,skip h.done (by omega),?_⟩
    intro l hl
    rw [emitLog,ite_eq_left drop]
    exact f60.pre (f64.pre hl)
  have H68 : Ready e a.preset 68 u68 s68 := by rw [show 68 = next by simp [next,drop]];exact J
  obtain ⟨u84,s84,H84,m84,base,dig,keep,pre⟩ := arithmetic (m := m) H68 quo ten num ptr cnt
  have loc : s84.reg 10 + (7 : BitVec 12).signExtend 64 = addr (dst a+n) := by
    rw [base,
      show (7 : BitVec 12).signExtend 64 = addr 7 by decide,← BitVec.ofNat_add,
      show a.line+a.used+(n+1)+7 = dst a+n by unfold dst;omega]
  have ram : RAMWindow (s84.reg 10 + (7 : BitVec 12).signExtend 64) 1 := by
    rw [loc,show dst a+n = a.line+(8+a.used+n) by unfold dst;omega,
      show addr (a.line+(8+a.used+n)) = addr a.line+addr (8+a.used+n) from BitVec.ofNat_add ..]
    exact ha.2.2.2.offset (k := 8+a.used+n) (by unfold dst at b;omega)
  obtain ⟨w,rw',bw,aw,sys'⟩ := retireByte u84 s84 H84.agree H84.board 10 31 7 ram
  have st : Retired e.canRead u84 s84 4 emitByte := ⟨w,rw',bw,aw,sys'⟩
  let post := writeMem1 s.mem (addr (dst a+n)) (digit a.num n)
  let c := {cpuAdvance s84 4 with mem := post}
  have digitVal : (s84.reg 31).setWidth 8 = digit a.num n := by
    rw [dig,pref.last]
  have cpu' : cpuStep s84 emitByte = c := by
    change {cpuAdvance s84 4 with mem := writeMem1 s84.mem (s84.reg 10 + (7 : BitVec 12).signExtend 64) ((s84.reg 31).setWidth 8)} = _
    rw [loc,digitVal,m84]
    rfl
  have H := h.ready
  have frame : ∀ q, q ≠ addr (dst a+n) → post q = s.mem q :=
    fun q hn => by simp [post,writeMem1,hn,Ne.symm hn]
  have done : Progress m a post n :=
    advance he h.done (by omega) (by simp [post,writeMem1]) frame
  have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) (by omega))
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

  obtain ⟨z,f84,Z⟩ := exec32 (s := s84) H84 (by decide) (by unfold length;decide) emitByte
    (by cases a.preset <;> decide) (decode84 _ _ H84.board) st rfl cpu'
    (ev := wb e 84 (dst a+n)) (Event.mk.injEq .. |>.mpr
      ⟨H84.pc,H84.sp,congrArg (fun x => [DataAccess.mk true x 1]) loc,rfl⟩) (j := 88)
    (advanceAt (s := s84) H84.pc 4) code H84.saved
  refine ⟨z,c,Z,?_,?_,?_,?_,?_,done,?_⟩
  · change s84.reg 30 = _
    rw [keep _ (by simp)];exact quo
  · change s84.reg 6 = _
    rw [keep _ (by simp)];exact ten
  · change s84.reg 7 = _
    rw [keep _ (by simp)];exact ptr
  · change s84.reg 28 = _
    rw [keep _ (by simp)];exact cnt
  · change s84.reg 29 = _
    rw [keep _ (by simp)];exact sz
  intro l hl
  rw [emitLog,ite_eq_right drop]
  exact f60.pre (f64.pre (pre _ (f84.pre hl)))

private theorem loop (he : Entry m a) (ha : admitted e m a) {n v : Nat}
    (h : Row e m a n v u s) (pref : Prefix a n v) :
    Runs e m a u s (loopLog e a n) := by
  induction n generalizing u s v with
  | zero => have := positive v;have := pref.size;omega
  | succ n ih =>
    rw [loopLog]
    have := pref.le
    have := bounds he
    obtain ⟨u88,s88,H88,num,ten,ptr,cnt,sz,done,pre⟩ := digitCase he ha h pref
    apply pre
    obtain ⟨u92,f88,H92⟩ := setReg (s := s88) H88 (by decide) (by unfold length;decide) (addi 5 30 0)
      (by cases a.preset <;> decide) (decode88 _ _ H88.board)
      (retireAddi _ _ H88.agree H88.board _ _ _) rfl 5 (addr (v/10)) (by decide) (by
        change cpuPut (cpuAdvance s88 4) 5 (s88.reg 30 + 0#64) = _
        rw [num,BitVec.add_zero])
      (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
    let s92 := cpuPut (cpuAdvance s88 4) 5 (addr (v/10))
    obtain ⟨u96,f92,H96⟩ := setReg (s := s92) H92 (by decide) (by unfold length;decide) (addi 28 28 4095)
      (by cases a.preset <;> decide) (decode92 _ _ H92.board)
      (retireAddi _ _ H92.agree H92.board _ _ _) rfl 28 (addr n) (by decide) (by
        change cpuPut (cpuAdvance s92 4) 28 (s92.reg 28 + (4095 : BitVec 12).signExtend 64) = _
        simp (config := {decide := true}) only [s92,cnt,putOther,putSelf]
        have eq : addr (n+1) + (4095 : BitVec 12).signExtend 64 = addr n := by
          unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
        rw [eq])
      (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
    let s96 := cpuPut (cpuAdvance s92 4) 28 (addr n)
    have val : s96.reg 28 = addr n := putSelf _ _ _ _ (by decide)
    have ne : s96.reg 28 ≠ s96.reg 0 ↔ n ≠ 0 := by
      rw [val]
      change addr (n) ≠ 0 ↔ _
      rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)];rfl
    let next := if n ≠ 0 then 60 else 100
    have cpu : cpuStep s96 (br 28 0 8156 .BNE) = {s96 with pc := pcAt e next} := by
      change (if decide (s96.reg 28 ≠ s96.reg 0) then
        {s96 with pc := s96.pc + (8156 : BitVec 13).signExtend 64} else cpuAdvance s96 4) = _
      have taken : s96.pc + (8156 : BitVec 13).signExtend 64 = pcAt e 60 := by
        rw [H96.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
      simp only [decide_eq_true_eq,ne,taken,next]
      split
      · rfl
      · exact congrArg (fun pc => {s96 with pc := pc}) (advanceAt (s := s96) H96.pc 4)
    obtain ⟨w,f96,J⟩ := branch (s := s96) H96 (by decide) (by unfold length;decide) (br 28 0 8156 .BNE)
      (by cases a.preset <;> decide) (decode96 _ _ H96.board)
      (retireBne _ _ H96.agree H96.board 28 0 8156 (by decide)
        (H96.even (by decide) (by unfold length;decide))) rfl next cpu rfl
    let t := {s96 with pc := pcAt e next}
    apply f88.pre
    apply f92.pre
    apply f96.pre
    have ht : Ready e a.preset next w t := J
    by_cases z : n = 0
    · have j : next = 100 := ite_eq_right (by simp [z])
      rw [j] at ht
      rw [z] at done ⊢
      exact finish ha ht (after he done) (by decide) (by unfold length;decide)
        (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode100 _ _ ht.board) (decode104 _)
    · have j : next = 60 := ite_eq_left z
      rw [j] at ht
      apply ih _ (pref.next (by omega))
      refine ⟨ht,?_,?_,?_,val,?_,done⟩
      · change s96.reg 5 = _
        simp (config := {decide := true}) only [s96,s92,ten,ptr,sz,putOther,putSelf]
      · change s96.reg 6 = _
        simp (config := {decide := true}) only [s96,s92,ten,ptr,sz,putOther,putSelf]
      · change s96.reg 7 = _
        simp (config := {decide := true}) only [s96,s92,ten,ptr,sz,putOther,putSelf]
      · change s96.reg 29 = _
        simp (config := {decide := true}) only [s96,s92,ten,ptr,sz,putOther,putSelf]

def writeLogTail (e : Env) (a : Args) : List Event :=
  quiet e 48 :: writeLog e 52 a.line :: quiet e 56 :: loopLog e a (width a.num)

def tailLog (e : Env) (a : Args) : List Event :=
  readLog e 28 a.value :: quiet e 32 :: quiet e 36 :: quiet e 40 ::
  if 512-a.used ≤ width a.num then writeLogTail e a else quiet e 44 :: writeLogTail e a

def footprint (e : Env) (_m : Memory) (a : Args) :=
  readLog e 0 a.value :: readLog e 4 a.line :: quiet e 8 :: quiet e 12 ::
    widthLog e (width a.num) (tailLog e a)

private theorem publishSize (he : Entry m a) (ha : admitted e m a) {s48 : CPU}
    (H48 : Ready e a.preset 48 u s48) (mem : s48.mem = m)
    (num : s48.reg 5 = addr a.num) (ten : s48.reg 6 = 10) (len : s48.reg 7 = addr a.used)
    (line : s48.reg 11 = addr a.line) (cnt : s48.reg 28 = addr (width a.num))
    (sz : s48.reg 29 = addr (count a)) : Runs e m a u s48 (writeLogTail e a) := by
  have := bounds he
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold length;decide) (alu 30 7 29 .ADD)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board)
    (retireAdd _ _ H48.agree H48.board _ _ _) rfl 30 (addr (total a)) (by decide) (by
      change cpuPut (cpuAdvance s48 4) 30 (s48.reg 7 + s48.reg 29) = _
      rw [len,sz,← BitVec.ofNat_add];rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 30 (addr (total a))

  have out : s52.reg 11 + (0 : BitVec 12).signExtend 64 = addr a.line := by
    rw [show s52.reg 11 = s48.reg 11 from putOther _ _ _ _ _ (by decide),line]
    exact BitVec.add_zero _
  obtain ⟨u56,f52,H56,w0⟩ := write ha H52 (by decide) (by unfold length;decide)
    30 11 0 a.line (total a) out (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega)
    he.lineAligned (window ha.2.2.2 (Nat.le_refl _) (by omega)) (by omega) (fun _ h => .inl h)
    (by cases a.preset <;> decide) (decode52 _ _ H52.board)
  let buf := store64Mem s52.mem (addr a.line) (addr (total a))
  let s56 := {cpuAdvance s52 4 with mem := buf}
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide) (by unfold length;decide) (alu 7 11 7 .ADD)
    (by cases a.preset <;> decide) (decode56 _ _ H56.board)
    (retireAdd _ _ H56.agree H56.board _ _ _) rfl 7 (addr (a.line+a.used)) (by decide) (by
      change cpuPut (cpuAdvance s56 4) 7 (s56.reg 11 + s56.reg 7) = _
      change cpuPut _ 7 (s52.reg 11 + s52.reg 7) = _
      simp (config := {decide := true}) only [s52,line,len,← BitVec.ofNat_add,putOther,putSelf])
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 7 (addr (a.line+a.used))

  have row : Row e m a (width a.num) a.num u60 s60 := by
    have w : Write m a.line (total a) s60.mem := by rw [← mem];exact w0
    refine ⟨H60,?_,?_,putSelf _ _ _ _ (by decide),?_,?_,start w⟩
    · rw [show s60.reg 5 = s56.reg 5 from putOther _ _ _ _ _ (by decide)]
      change s52.reg 5 = _
      simp (config := {decide := true}) only [s52,num,putOther,putSelf]
    · rw [show s60.reg 6 = s56.reg 6 from putOther _ _ _ _ _ (by decide)]
      change s52.reg 6 = _
      simp (config := {decide := true}) only [s52,ten,putOther,putSelf]
    · rw [show s60.reg 28 = s56.reg 28 from putOther _ _ _ _ _ (by decide)]
      change s52.reg 28 = _
      simp (config := {decide := true}) only [s52,cnt,putOther,putSelf]
    · rw [show s60.reg 29 = s56.reg 29 from putOther _ _ _ _ _ (by decide)]
      change s52.reg 29 = _
      simp (config := {decide := true}) only [s52,sz,putOther,putSelf]
  exact f48.pre (f52.pre (f56.pre (loop he ha row (first he))))

private theorem setup (he : Entry m a) (ha : admitted e m a) {s28 : CPU}
    (H28 : Ready e a.preset 28 u s28) (mem : s28.mem = m) (src : s28.reg 10 = addr a.value)
    (ten : s28.reg 6 = 10) (len : s28.reg 7 = addr a.used)
    (line : s28.reg 11 = addr a.line) (cnt : s28.reg 28 = addr (width a.num)) :
    Runs e m a u s28 (tailLog e a) := by
  have b := bounds he
  obtain ⟨u32,f28,H32⟩ := read ha H28 (by decide) (by unfold length;decide)
    10 a.value 8 0 a.num (by change u64At s28.mem _ = _;rw [mem];exact he.numEq)
    he.valueFit he.valueAligned ha.2.2.1 (fun _ hq => .inl hq) 5 (by decide) 0
    (by rw [src];exact BitVec.add_zero _) (by decide)
    (by cases a.preset <;> decide) (decode28 _ _ H28.board)
  let s32 := cpuPut (cpuAdvance s28 4) 5 (addr a.num)
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold length;decide) (addi 29 0 512)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board)
    (retireAddi _ _ H32.agree H32.board _ _ _) rfl 29 (addr 512) (by decide) (by
      change cpuPut (cpuAdvance s32 4) 29 (s32.reg 0 + 512) = _
      rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 29 (addr 512)
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold length;decide) (alu 29 29 7 .SUB)
    (by cases a.preset <;> decide) (decode36 _ _ H36.board)
    (retireSub _ _ H36.agree H36.board _ _ _) rfl 29 (addr (512-a.used)) (by decide) (by
      change cpuPut (cpuAdvance s36 4) 29 (s36.reg 29 - s36.reg 7) = _
      simp (config := {decide := true}) only [s36,s32,len,putOther,putSelf]
      have sub : addr 512 - addr a.used = addr (512-a.used) := by
        rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,Nat.sub_add_cancel he.room]
      rw [sub])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 29 (addr (512-a.used))

  have x : s40.reg 29 = addr (512-a.used) := putSelf _ _ _ _ (by decide)
  have y : s40.reg 28 = addr (width a.num) := by simp (config := {decide := true}) only [s40,s36,s32,putOther,cnt]
  let next := if 512-a.used ≤ width a.num then 48 else 44
  have cpu : cpuStep s40 (br 28 29 8 .BGEU) = {s40 with pc := pcAt e next} := by
    change (if decide ((s40.reg 29).toNat ≤ (s40.reg 28).toNat) then
      {s40 with pc := s40.pc + (8 : BitVec 13).signExtend 64} else cpuAdvance s40 4) = _
    have taken : s40.pc + (8 : BitVec 13).signExtend 64 = pcAt e 48 := by
      rw [H40.pc,pcAt,BitVec.add_assoc];rfl
    simp only [x,y,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : width a.num < 2^64),
      Nat.mod_eq_of_lt (by omega : (512-a.used) < 2^64),decide_eq_true_eq,next,taken]
    split
    · rfl
    · exact congrArg (fun pc => {s40 with pc := pc}) (advanceAt (s := s40) H40.pc 4)
  obtain ⟨u44,f40,J⟩ := branch (s := s40) H40 (by decide) (by unfold length;decide) (br 28 29 8 .BGEU)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board)
    (retireBgeu _ _ H40.agree H40.board 28 29 8 (by decide)
      (H40.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  let s44 := {s40 with pc := pcAt e next}
  have num : s40.reg 5 = addr a.num := by simp (config := {decide := true}) only [s40,s36,s32,putOther,putSelf]
  have ten' : s40.reg 6 = 10 := by simp (config := {decide := true}) only [s40,s36,s32,putOther,ten]
  have len' : s40.reg 7 = addr a.used := by simp (config := {decide := true}) only [s40,s36,s32,putOther,len]
  have line' : s40.reg 11 = addr a.line := by simp (config := {decide := true}) only [s40,s36,s32,putOther,line]
  unfold tailLog
  apply f28.pre
  apply f32.pre
  apply f36.pre
  apply f40.pre
  split
  next small =>
    have H48 : Ready e a.preset 48 u44 s44 := by rw [show 48 = next by simp [next,small]];exact J
    exact publishSize he ha H48 mem num ten' len' line' y (by unfold count;rw [Nat.min_eq_right small];exact x)
  next large =>
    have H44 : Ready e a.preset 44 u44 s44 := by rw [show 44 = next by simp [next,large]];exact J
    obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold length;decide) (addi 29 28 0)
      (by cases a.preset <;> decide) (decode44 _ _ H44.board)
      (retireAddi _ _ H44.agree H44.board _ _ _) rfl 29 (addr (width a.num)) (by decide) (by
        change cpuPut (cpuAdvance s44 4) 29 (s44.reg 28 + 0#64) = _
        rw [show s44.reg 28 = _ from y,BitVec.add_zero])
      (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
    let s48 := cpuPut (cpuAdvance s44 4) 29 (addr (width a.num))
    apply f44.pre
    apply publishSize he ha H48 mem
    · rw [show s48.reg 5 = s44.reg 5 from putOther _ _ _ _ _ (by decide)];exact num
    · rw [show s48.reg 6 = s44.reg 6 from putOther _ _ _ _ _ (by decide)];exact ten'
    · rw [show s48.reg 7 = s44.reg 7 from putOther _ _ _ _ _ (by decide)];exact len'
    · rw [show s48.reg 11 = s44.reg 11 from putOther _ _ _ _ _ (by decide)];exact line'
    · rw [show s48.reg 28 = s44.reg 28 from putOther _ _ _ _ _ (by decide)];exact y
    · unfold count;rw [Nat.min_eq_left (by omega)];exact putSelf _ _ _ _ (by decide)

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
  have arg0 : s0.reg 10 = addr a.value := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.line := h.argRegs 1 (by simp [argsList])

  obtain ⟨u4,f0,H4⟩ := read ha H0 (by decide) (by unfold length;decide)
    10 a.value 8 0 a.num (by change u64At s0.mem _ = _;rw [mem];exact he.numEq)
    he.valueFit he.valueAligned ha.2.2.1 (fun _ hq => .inl hq) 5 (by decide) 0
    (by rw [arg0];exact BitVec.add_zero _) (by decide)
    (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr a.num)
  obtain ⟨u8,f4,H8⟩ := read ha H4 (by decide) (by unfold length;decide)
    11 a.line 520 0 a.used (by change u64At s4.mem _ = _;rw [← he.usedEq,← mem];rfl)
    he.lineFit he.lineAligned ha.2.2.2 (fun _ hq => .inr hq) 7 (by decide) 0
    (by rw [show s4.reg 11 = _ from (putOther s0 4 5 11 (addr a.num) (by decide)).trans arg1];exact BitVec.add_zero _) (by decide)
    (by cases a.preset <;> decide) (decode4 _ _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 7 (addr a.used)
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold length;decide) (addi 6 0 10)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board)
    (retireAddi _ _ H8.agree H8.board _ _ _) rfl 6 (10) (by decide) (by
      change cpuPut (cpuAdvance s8 4) 6 (s8.reg 0 + 10) = _
      rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 6 (10)
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold length;decide) (addi 28 0 0)
    (by cases a.preset <;> decide) (decode12 _ _ H12.board)
    (retireAddi _ _ H12.agree H12.board _ _ _) rfl 28 (addr 0) (by decide) (by
      change cpuPut (cpuAdvance s12 4) 28 (s12.reg 0 + 0) = _
      rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 28 (addr 0)

  obtain ⟨w,t,ht,mem',ct,keep,pre⟩ := widthLoop (m := m) (a := a) (n := 0) H16
    (bounds he).2.2.2.1
    (by simp (config := {decide := true}) only [s16,s12,s8,s4,putOther,putSelf])
    (by simp (config := {decide := true}) only [s16,s12,putOther,putSelf]) (putSelf _ _ _ _ (by decide)) rfl
  rw [Nat.zero_add] at ct
  have tRun : Runs e m a w t (tailLog e a) := by
    apply setup he ha ht (mem'.trans mem) _ _ _ _ ct
    all_goals rw [keep _ (by simp)]
    all_goals simp (config := {decide := true}) only [s16,s12,s8,s4,putOther,putSelf,arg0,arg1]
  have run : Runs e m a m0 s0 (footprint e m a) :=
    f0.pre (f4.pre (f8.pre (f12.pre (pre _ tRun))))
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.AppLineU64
