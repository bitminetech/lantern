import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.ProduceCopyBits.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.ProduceCopyBits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceCopyBits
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




private structure Row (e : Env) (m : Memory) (a : Args) (i k : Nat) (u : SailMachine) (s : CPU) : Prop where
  atPC : Ready e a.preset k u s
  src : s.reg 10 = addr (Lantern.Reference.ProduceCopyBits.src a)
  dest : s.reg 11 = addr a.bits
  ptr : s.reg 12 = addr a.cursor
  size : s.reg 5 = addr a.size
  pos : s.reg 6 = addr a.pos
  ix : s.reg 7 = addr i
  done : Progress m a s.mem i

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 16,quiet e 84,writeLog e 88 a.cursor,quiet e 92,quiet e 96]
  | i,n+1 => quiet e 16 :: quiet e 20 :: quiet e 24 :: rb e 28 (src a + i/8) ::
    quiet e 32 :: quiet e 36 :: quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 ::
    quiet e 60 :: rb e 64 (target a i) :: quiet e 68 :: wb e 72 (target a i) :: quiet e 76 :: quiet e 80 ::
    loopLog e a (i+1) n

def footprint (e : Env) (_ : Memory) (a : Args) :=
  readLog e 0 (a.aggregate+136) :: readLog e 4 a.cursor :: quiet e 8 :: quiet e 12 :: loopLog e a 0 a.size



private theorem storeCpu {s : CPU} {addr' : Addr} {v : BitVec 8}
    (loc : s.reg 30 + (0 : BitVec 12).signExtend 64 = addr')
    (val : (s.reg 28).setWidth 8 = v) :
    cpuStep s emitByte =
      {cpuAdvance s 4 with mem := writeMem1 s.mem addr' v} := by
  change {cpuAdvance s 4 with mem := writeMem1 s.mem (s.reg 30 + (0 : BitVec 12).signExtend 64) ((s.reg 28).setWidth 8)} = _
  rw [loc,val]

private theorem selectBit (he : Entry m a) (ha : admitted e m a) {i : Nat} {u20 : SailMachine} {s20 : CPU}
    (h : Row e m a i 20 u20 s20) (hi : i < a.size) :
    ∃ w t, Row e m a i 44 w t ∧
      t.reg 28 = ((t.mem (addr (src a + i/8))).zeroExtend 64 >>> (i%8) &&& 1) ∧
      ∀ l, Runs e m a w t l → Runs e m a u20 s20
        (quiet e 20 :: quiet e 24 :: rb e 28 (src a + i/8) ::
         quiet e 32 :: quiet e 36 :: quiet e 40 :: l) := by
  have H20 := h.atPC
  have b := bounds he
  have ix : i < 2^64 := by omega
  have endIx : a.pos + i < 2^64 := by omega
  let x := s20.mem (addr (src a + i/8))
  let y := s20.mem (addr (target a i))
  obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by decide) (by unfold length;decide) (lantern_store_size.shift 28 7 3 .SRLI)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board)
    (retireSrl _ _ H20.agree H20.board _ _ _) rfl 28 (addr (i/8)) (by decide) (by
      change cpuPut (cpuAdvance s20 4) 28 (s20.reg 7 >>> (3 : Nat)) = _
      rw [h.ix,octetIndex ix])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 28 (addr (i/8))
  obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold length;decide) (alu 28 10 28 .ADD)
    (by cases a.preset <;> decide) (decode24 _ _ H24.board)
    (retireAdd _ _ H24.agree H24.board _ _ _) rfl 28 (addr (src a + i/8)) (by decide) (by
      change cpuPut (cpuAdvance s24 4) 28 (s24.reg 10 + s24.reg 28) = _
      rw [show s24.reg 10 = addr (src a) by simp (config := {decide := true}) only [s24,h.src,h.dest,h.ptr,h.size,h.pos,h.ix,putOther,putSelf] <;> rfl,show s24.reg 28 = addr (i/8) by simp (config := {decide := true}) only [s24,h.src,h.dest,h.ptr,h.size,h.pos,h.ix,putOther,putSelf] <;> rfl,← BitVec.ofNat_add])
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 28 (addr (src a + i/8))
  have loc28 : s28.reg 28 + (0 : BitVec 12).signExtend 64 = addr (src a + i/8) := by
    rw [show s28.reg 28 = addr (src a + i/8) by simp (config := {decide := true}) only [s28,s24,h.src,h.dest,h.ptr,h.size,h.pos,h.ix,putOther,putSelf] <;> rfl];exact BitVec.add_zero _
  have perm28 : e.canRead (addr (src a + i/8)) 1 = true :=
    ha.2.1.readPerm _ (.inl (sourceIn he hi))
  have win28 : RAMWindow (s28.reg 28 + (0 : BitVec 12).signExtend 64) 1 :=
    loc28.symm ▸ ha.1.readableRAM _ perm28
  have allowed28 : canReadSpan e.canRead (s28.reg 28 + (0 : BitVec 12).signExtend 64) 1 = true := by
    rw [loc28];simp [canReadSpan,perm28]
  have run28 := execute_LOAD1_RAM (setNextPC u28 (cpuAdvance s28 4).pc) s28 28 28 0 true
    (H28.board.of_system (SystemRegistersAgree.setNextPC u28 _)) (H28.agree.regs.next _)
    (H28.agree.ram.of_mem_eq rfl) win28 allowed28
  obtain ⟨v28,rt28,bd28,ag28,sys28⟩ := AppSpace.retireGpr H28.agree H28.board 4 (octet 28 28) 28 _ run28
  have rd28 : Retired e.canRead u28 s28 4 (octet 28 28) := ⟨v28,rt28,bd28,ag28,sys28⟩
  let s32 := cpuPut (cpuAdvance s28 4) 28 ((s28.mem (addr (src a + i/8))).zeroExtend 64)
  obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold length;decide) (octet 28 28)
    (by cases a.preset <;> decide) (decode28 _ _ H28.board) rd28 rfl 28
    ((s28.mem (addr (src a + i/8))).zeroExtend 64) (by decide) (by
      change cpuPut _ 28 ((s28.mem (s28.reg 28 + (0 : BitVec 12).signExtend 64)).zeroExtend 64) = _
      rw [loc28])
    (ev := rb e 28 (src a + i/8)) (Event.mk.injEq .. |>.mpr
      ⟨H28.pc,H28.sp,congrArg (fun x => [DataAccess.mk false x 1]) loc28,rfl⟩)
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold length;decide) (mask 29 7 7)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board)
    (retire32 _ _ H32.agree H32.board) rfl 29 (addr (i%8)) (by decide) (by
      change cpuPut (cpuAdvance s32 4) 29 (s32.reg 7 &&& 7) = _
      rw [show s32.reg 7 = addr i by simp (config := {decide := true}) only [s32,s28,s24,h.src,h.dest,h.ptr,h.size,h.pos,h.ix,putOther,putSelf] <;> rfl,bitIndex ix])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 29 (addr (i%8))
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold length;decide) (alu 28 28 29 .SRL)
    (by cases a.preset <;> decide) (decode36 _ _ H36.board)
    (retire36 _ _ H36.agree H36.board) rfl 28 (x.zeroExtend 64 >>> (i%8)) (by decide) (by
      change cpuPut (cpuAdvance s36 4) 28 (s36.reg 28 >>> ((s36.reg 29).toNat % 64)) = _
      rw [show s36.reg 28 = x.zeroExtend 64 by simp (config := {decide := true}) only [s36,s32,s28,s24,h.src,h.dest,h.ptr,h.size,h.pos,h.ix,putOther,putSelf] <;> rfl,show s36.reg 29 = addr (i%8) by simp (config := {decide := true}) only [s36,s32,s28,s24,h.src,h.dest,h.ptr,h.size,h.pos,h.ix,putOther,putSelf] <;> rfl,indexNat])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 28 (x.zeroExtend 64 >>> (i%8))
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold length;decide) (mask 28 28 1)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board)
    (retire40 _ _ H40.agree H40.board) rfl 28 ((x.zeroExtend 64 >>> (i%8)) &&& 1) (by decide) (by
      change cpuPut (cpuAdvance s40 4) 28 (s40.reg 28 &&& 1) = _
      rw [show s40.reg 28 = x.zeroExtend 64 >>> (i%8) by simp (config := {decide := true}) only [s40,s36,s32,s28,s24,h.src,h.dest,h.ptr,h.size,h.pos,h.ix,putOther,putSelf] <;> rfl])
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 28 ((x.zeroExtend 64 >>> (i%8)) &&& 1)
  refine ⟨u44,s44,⟨H44,?_,?_,?_,?_,?_,?_,h.done⟩,?_,fun _ r => (f20.pre (f24.pre (f28.pre (f32.pre (f36.pre (f40.pre r))))))⟩
  all_goals simp (config := {decide := true}) only [s44,s40,s36,s32,s28,s24,putOther,putSelf,h.src,h.dest,h.ptr,h.size,h.pos,h.ix] <;> rfl

private theorem calculate (he : Entry m a) (ha : admitted e m a) {i : Nat} {u20 : SailMachine} {s20 : CPU}
    (h : Row e m a i 20 u20 s20) (hi : i < a.size) :
    ∃ w t, Row e m a i 72 w t ∧ t.reg 30 = addr (target a i) ∧
      (t.reg 28).setWidth 8 = combine (t.mem (addr (src a + i/8))) (t.mem (addr (target a i))) a.pos i ∧
      ∀ l, Runs e m a w t l → Runs e m a u20 s20
      (quiet e 20 :: quiet e 24 :: rb e 28 (src a + i/8) ::
      quiet e 32 :: quiet e 36 :: quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 ::
      quiet e 60 :: rb e 64 (target a i) :: quiet e 68 :: l) := by
  obtain ⟨u44,s44,h44,left,pre⟩ := selectBit he ha h hi
  have H44 := h44.atPC
  have b := bounds he
  have endIx : a.pos + i < 2^64 := by omega
  let x := s44.mem (addr (src a + i/8))
  let y := s44.mem (addr (target a i))
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold length;decide) (alu 29 6 7 .ADD)
    (by cases a.preset <;> decide) (decode44 _ _ H44.board)
    (retireAdd _ _ H44.agree H44.board _ _ _) rfl 29 (addr (a.pos + i)) (by decide) (by
      change cpuPut (cpuAdvance s44 4) 29 (s44.reg 6 + s44.reg 7) = _
      rw [show s44.reg 6 = addr a.pos by simp (config := {decide := true}) only [h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix,left,putOther,putSelf] <;> rfl,show s44.reg 7 = addr i by simp (config := {decide := true}) only [h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix,left,putOther,putSelf] <;> rfl,← BitVec.ofNat_add])
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 29 (addr (a.pos + i))
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold length;decide) (lantern_store_size.shift 30 29 3 .SRLI)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board)
    (retireSrl _ _ H48.agree H48.board _ _ _) rfl 30 (addr ((a.pos + i)/8)) (by decide) (by
      change cpuPut (cpuAdvance s48 4) 30 (s48.reg 29 >>> (3:Nat)) = _
      rw [show s48.reg 29 = addr (a.pos + i) by simp (config := {decide := true}) only [s48,h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix,left,putOther,putSelf] <;> rfl,octetIndex endIx])
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 30 (addr ((a.pos + i)/8))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold length;decide) (alu 30 11 30 .ADD)
    (by cases a.preset <;> decide) (decode52 _ _ H52.board)
    (retireAdd _ _ H52.agree H52.board _ _ _) rfl 30 (addr (target a i)) (by decide) (by
      change cpuPut (cpuAdvance s52 4) 30 (s52.reg 11 + s52.reg 30) = _
      rw [show s52.reg 11 = addr a.bits by simp (config := {decide := true}) only [s52,s48,h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix,left,putOther,putSelf] <;> rfl,show s52.reg 30 = addr ((a.pos + i)/8) by simp (config := {decide := true}) only [s52,s48,h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix,left,putOther,putSelf] <;> rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 30 (addr (target a i))
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide) (by unfold length;decide) (mask 29 29 7)
    (by cases a.preset <;> decide) (decode56 _ _ H56.board)
    (retire56 _ _ H56.agree H56.board) rfl 29 (addr ((a.pos + i)%8)) (by decide) (by
      change cpuPut (cpuAdvance s56 4) 29 (s56.reg 29 &&& 7) = _
      rw [show s56.reg 29 = addr (a.pos + i) by simp (config := {decide := true}) only [s56,s52,s48,h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix,left,putOther,putSelf] <;> rfl,bitIndex endIx])
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 29 (addr ((a.pos + i)%8))
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold length;decide) (alu 28 28 29 .SLL)
    (by cases a.preset <;> decide) (decode60 _ _ H60.board)
    (retire60 _ _ H60.agree H60.board) rfl 28 (placedBit x a.pos i) (by decide) (by
      change cpuPut (cpuAdvance s60 4) 28 (s60.reg 28 <<< ((s60.reg 29).toNat % 64)) = _
      rw [show s60.reg 28 = (x.zeroExtend 64 >>> (i%8)) &&& 1 by simp (config := {decide := true}) only [s60,s56,s52,s48,h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix,left,putOther,putSelf] <;> rfl,show s60.reg 29 = addr ((a.pos + i)%8) by simp (config := {decide := true}) only [s60,s56,s52,s48,h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix,left,putOther,putSelf] <;> rfl,indexNat];rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 28 (placedBit x a.pos i)
  have loc64 : s64.reg 30 + (0 : BitVec 12).signExtend 64 = addr (target a i) := by
    rw [show s64.reg 30 = addr (target a i) by simp (config := {decide := true}) only [s64,s60,s56,s52,s48,h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix,left,putOther,putSelf] <;> rfl];exact BitVec.add_zero _
  have perm64 : e.canRead (addr (target a i)) 1 = true :=
    ha.2.1.readPerm _ (.inr (.inl (targetIn he hi)))
  have win64 : RAMWindow (s64.reg 30 + (0 : BitVec 12).signExtend 64) 1 :=
    loc64.symm ▸ ha.1.readableRAM _ perm64
  have allowed64 : canReadSpan e.canRead (s64.reg 30 + (0 : BitVec 12).signExtend 64) 1 = true := by
    rw [loc64];simp [canReadSpan,perm64]
  have run64 := execute_LOAD1_RAM (setNextPC u64 (cpuAdvance s64 4).pc) s64 30 29 0 true
    (H64.board.of_system (SystemRegistersAgree.setNextPC u64 _)) (H64.agree.regs.next _)
    (H64.agree.ram.of_mem_eq rfl) win64 allowed64
  obtain ⟨v64,rt64,bd64,ag64,sys64⟩ := AppSpace.retireGpr H64.agree H64.board 4 (octet 29 30) 29 _ run64
  have rd64 : Retired e.canRead u64 s64 4 (octet 29 30) := ⟨v64,rt64,bd64,ag64,sys64⟩
  let s68 := cpuPut (cpuAdvance s64 4) 29 ((s64.mem (addr (target a i))).zeroExtend 64)
  obtain ⟨u68,f64,H68⟩ := setReg (s := s64) H64 (by decide) (by unfold length;decide) (octet 29 30)
    (by cases a.preset <;> decide) (decode64 _ _ H64.board) rd64 rfl 29
    ((s64.mem (addr (target a i))).zeroExtend 64) (by decide) (by
      change cpuPut _ 29 ((s64.mem (s64.reg 30 + (0 : BitVec 12).signExtend 64)).zeroExtend 64) = _
      rw [loc64])
    (ev := rb e 64 (target a i)) (Event.mk.injEq .. |>.mpr
      ⟨H64.pc,H64.sp,congrArg (fun x => [DataAccess.mk false x 1]) loc64,rfl⟩)
  obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide) (by unfold length;decide) (alu 28 28 29 .OR)
    (by cases a.preset <;> decide) (decode68 _ _ H68.board)
    (retire68 _ _ H68.agree H68.board) rfl 28 (placedBit x a.pos i ||| y.zeroExtend 64) (by decide) (by
      change cpuPut (cpuAdvance s68 4) 28 (s68.reg 28 ||| s68.reg 29) = _
      rw [show s68.reg 28 = placedBit x a.pos i by simp (config := {decide := true}) only [s68,s64,s60,s56,s52,s48,h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix,left,putOther,putSelf] <;> rfl,show s68.reg 29 = y.zeroExtend 64 by simp (config := {decide := true}) only [s68,s64,s60,s56,s52,s48,h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix,left,putOther,putSelf] <;> rfl])
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 28 (placedBit x a.pos i ||| y.zeroExtend 64)
  have dig : s72.reg 28 = placedBit x a.pos i ||| y.zeroExtend 64 := putSelf _ _ _ _ (by decide)
  refine ⟨u72,s72,⟨H72,?_,?_,?_,?_,?_,?_,h44.done⟩,?_,?_,fun _ r => pre _ (f44.pre (f48.pre (f52.pre (f56.pre (f60.pre (f64.pre (f68.pre r)))))))⟩
  all_goals first
    | (simp (config := {decide := true}) only [s72,s68,s64,s60,s56,s52,s48,putSelf,putOther,h44.src,h44.dest,h44.ptr,h44.size,h44.pos,h44.ix];done)
    | (rw [dig,joined];rfl)

private theorem body (he : Entry m a) (ha : admitted e m a) {i : Nat} {u20 : SailMachine} {s20 : CPU}
    (h : Row e m a i 20 u20 s20) (hi : i < a.size) :
    ∃ w t, Row e m a (i+1) 16 w t ∧ ∀ l, Runs e m a w t l → Runs e m a u20 s20
      (quiet e 20 :: quiet e 24 :: rb e 28 (src a + i/8) ::
      quiet e 32 :: quiet e 36 :: quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 ::
      quiet e 60 :: rb e 64 (target a i) :: quiet e 68 :: wb e 72 (target a i) :: quiet e 76 :: quiet e 80 :: l) := by
  obtain ⟨u72,s72,h72,r30,digit,pre⟩ := calculate he ha h hi
  have H72 := h72.atPC
  have b := bounds he
  let x := s72.mem (addr (src a + i/8))
  let y := s72.mem (addr (target a i))
  have perm64 : e.canRead (addr (target a i)) 1 = true :=
    ha.2.1.readPerm _ (.inr (.inl (targetIn he hi)))
  have loc : s72.reg 30 + (0 : BitVec 12).signExtend 64 = addr (target a i) := by
    rw [r30];exact BitVec.add_zero _
  have ram : RAMWindow (s72.reg 30 + (0 : BitVec 12).signExtend 64) 1 :=
    loc.symm ▸ ha.1.readableRAM _ perm64
  obtain ⟨w,rw',bw,aw,sys'⟩ := retireByte u72 s72 H72.agree H72.board 30 28 0 ram
  have st : Retired e.canRead u72 s72 4 emitByte := ⟨w,rw',bw,aw,sys'⟩
  let post := writeMem1 s72.mem (addr (target a i)) (combine x y a.pos i)
  let s76 := {cpuAdvance s72 4 with mem := post}
  have cpu : cpuStep s72 emitByte = s76 :=
    storeCpu loc digit
  have frame : ∀ q, q ≠ addr (target a i) → post q = s72.mem q :=
    fun q hn => by simp [post,writeMem1,hn,Ne.symm hn]
  have done : Progress m a post (i+1) :=
    advance he h72.done hi (by simp [post,writeMem1,x,y]) frame
  have hw : Writable a (addr (target a i)) := .inr (targetIn he hi)
  have H := H72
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
  obtain ⟨u76,f72,H76⟩ := exec32 (s := s72) H72 (by decide) (by unfold length;decide) emitByte
    (by cases a.preset <;> decide) (decode72 _ _ H72.board) st rfl cpu
    (ev := wb e 72 (target a i)) (Event.mk.injEq .. |>.mpr
      ⟨H72.pc,H72.sp,congrArg (fun x => [DataAccess.mk true x 1]) loc,rfl⟩) (j := 76)
    (advanceAt (s := s72) H72.pc 4) code H72.saved
  obtain ⟨u80,f76,H80⟩ := setReg (s := s76) H76 (by decide) (by unfold length;decide) (addi 7 7 1)
    (by cases a.preset <;> decide) (decode76 _ _ H76.board)
    (retireAddi _ _ H76.agree H76.board _ _ _) rfl 7 (addr (i+1)) (by decide) (by
      change cpuPut (cpuAdvance s76 4) 7 (s76.reg 7 + (1:BitVec 64)) = _
      rw [show s76.reg 7 = s72.reg 7 from rfl,h72.ix];unfold addr;rw [BitVec.ofNat_add];rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 7 (addr (i+1))
  have ne : s80.reg 7 ≠ s80.reg 0 ↔ (i+1) ≠ 0 := by
    rw [show s80.reg 7 = addr (i+1) from putSelf _ _ _ _ (by decide)]
    change addr ((i+1)) ≠ 0 ↔ _
    rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i+1 < 2^64)];rfl
  let next := if (i+1) ≠ 0 then 16 else 84
  have cpu : cpuStep s80 (br 7 0 8128 .BNE) = {s80 with pc := pcAt e next} := by
    change (if decide (s80.reg 7 ≠ s80.reg 0) then
      {s80 with pc := s80.pc + (8128 : BitVec 13).signExtend 64} else cpuAdvance s80 4) = _
    have taken : s80.pc + (8128 : BitVec 13).signExtend 64 = pcAt e 16 := by
      rw [H80.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
    simp only [decide_eq_true_eq,ne,taken,next]
    split
    · rfl
    · exact congrArg (fun pc => {s80 with pc := pc}) (advanceAt (s := s80) H80.pc 4)
  obtain ⟨w,f80,J⟩ := branch (s := s80) H80 (by decide) (by unfold length;decide) (br 7 0 8128 .BNE)
    (by cases a.preset <;> decide) (decode80 _ _ H80.board)
    (retireBne _ _ H80.agree H80.board 7 0 8128 (by decide)
      (H80.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  let t := {s80 with pc := pcAt e next}
  have hn : next = 16 := by simp [next]
  rw [hn] at J f80
  refine ⟨_,_,⟨J,?_,?_,?_,?_,?_,?_,done⟩,fun l r => pre _ (f72.pre (f76.pre (f80.pre r)))⟩
  · exact (putOther s76 4 7 10 (addr (i+1)) (by decide)).trans h72.src
  · exact (putOther s76 4 7 11 (addr (i+1)) (by decide)).trans h72.dest
  · exact (putOther s76 4 7 12 (addr (i+1)) (by decide)).trans h72.ptr
  · exact (putOther s76 4 7 5 (addr (i+1)) (by decide)).trans h72.size
  · exact (putOther s76 4 7 6 (addr (i+1)) (by decide)).trans h72.pos
  · exact putSelf s76 4 7 (addr (i+1)) (by decide)

private theorem exitRun (he : Entry m a) (ha : admitted e m a) {u84 : SailMachine} {s84 : CPU}
    (h : Row e m a a.size 84 u84 s84) :
    Runs e m a u84 s84 [quiet e 84,writeLog e 88 a.cursor,quiet e 92,quiet e 96] := by
  have H84 := h.atPC
  have := bounds he
  obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide) (by unfold length;decide) (alu 6 6 5 .ADD)
    (by cases a.preset <;> decide) (decode84 _ _ H84.board)
    (retireAdd _ _ H84.agree H84.board _ _ _) rfl 6 (addr (total a)) (by decide) (by
      change cpuPut (cpuAdvance s84 4) 6 (s84.reg 6 + s84.reg 5) = _
      rw [h.pos,h.size,← BitVec.ofNat_add];rfl)
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 6 (addr (total a))

  have ptr : s88.reg 12 + (0 : BitVec 12).signExtend 64 = addr a.cursor := by
    rw [show s88.reg 12 = s84.reg 12 from putOther _ _ _ _ _ (by decide),h.ptr]
    exact BitVec.add_zero _
  obtain ⟨u92,f88,H92,w⟩ := write ha H88 (by decide) (by unfold length;decide)
    6 12 0 a.cursor (total a) ptr (putSelf _ _ _ _ (by decide)) he.cursorFit
    he.cursorAligned ha.2.2.2.2 (by omega) (fun _ hp => .inl hp)
    (by cases a.preset <;> decide) (decode88 _ _ H88.board)
  apply f84.pre
  apply f88.pre
  exact finish ha H92 (after he h.done w) (by decide) (by unfold length;decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode92 _ _ H92.board)
    (fun _ hb => decode96 _ _ hb)

private theorem loop (he : Entry m a) (ha : admitted e m a) (n i : Nat)
    {u16 : SailMachine} {s16 : CPU} (h : Row e m a i 16 u16 s16) (eq : i+n = a.size) :
    Runs e m a u16 s16 (loopLog e a i n) := by
  induction n generalizing i u16 s16 <;> (
    have H16 := h.atPC
    have b := bounds he
    have cutoff := h.size
    have stop := h.ix
    let next := if a.size ≤ i then 84 else 20
    have cpu : cpuStep s16 (br 7 5 68 .BGEU) = {s16 with pc := pcAt e next} := by
      change (if decide ((s16.reg 5).toNat ≤ (s16.reg 7).toNat) then
        {s16 with pc := s16.pc + (68 : BitVec 13).signExtend 64} else cpuAdvance s16 4) = _
      have taken : s16.pc + (68 : BitVec 13).signExtend 64 = pcAt e 84 := by
        rw [H16.pc,pcAt,BitVec.add_assoc];rfl
      simp only [cutoff,stop,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.size < 2^64),
        Nat.mod_eq_of_lt (by omega : i < 2^64),decide_eq_true_eq,next,taken]
      split
      · rfl
      · exact congrArg (fun pc => {s16 with pc := pc}) (advanceAt (s := s16) H16.pc 4)
    obtain ⟨u20,f16,H⟩ := branch (s := s16) H16 (by decide) (by unfold length;decide) (br 7 5 68 .BGEU)
      (by cases a.preset <;> decide) (decode16 _ _ H16.board)
      (retireBgeu _ _ H16.agree H16.board 7 5 68 (by decide)
        (H16.even (by decide) (by unfold length;decide))) rfl next cpu rfl
    let t := {s16 with pc := pcAt e next}
    have row : Row e m a i next u20 t :=
      ⟨H,h.src,h.dest,h.ptr,h.size,h.pos,h.ix,h.done⟩
    rw [loopLog]
    apply f16.pre
    first
    | (simp only [Nat.add_zero] at eq
       subst i
       rw [show next = 84 by simp [next]] at row
       exact exitRun he ha row)
    | (have hi : i < a.size := by omega
       rw [show next = 20 by unfold next;split <;> omega] at row
       obtain ⟨w,t',ht,pre⟩ := body he ha row hi
       rename_i n ih
       exact pre _ (ih (i+1) ht (by omega))))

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
  have arg0 : s0.reg 10 = addr a.aggregate := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.bits := h.argRegs 1 (by simp [argsList])

  have arg2 : s0.reg 12 = addr a.cursor := h.argRegs 2 (by simp [argsList])
  have b := bounds he
  have al := he.aggAligned
  obtain ⟨u4,f0,H4⟩ := read ha H0 (by decide) (by unfold length;decide)
    10 a.aggregate 504 136 a.size (by rw [mem,he.sizeEq]) he.aggFit (by omega) ha.2.2.1
    (fun _ hp => .inl hp) 5 (by decide) 136
    (by rw [arg0,show (136 : BitVec 12).signExtend 64 = addr 136 by decide,← BitVec.ofNat_add]) (by decide)
    (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr a.size)
  obtain ⟨u8,f4,H8⟩ := read ha H4 (by decide) (by unfold length;decide)
    12 a.cursor 8 0 a.pos (by rw [← he.posEq,← mem];rfl)
    he.cursorFit he.cursorAligned ha.2.2.2.2 (fun _ hp => .inr (.inr hp)) 6 (by decide) 0
    (by rw [show s4.reg 12 = _ from (putOther s0 4 5 12 (addr a.size) (by decide)).trans arg2];exact BitVec.add_zero _) (by decide)
    (by cases a.preset <;> decide) (decode4 _ _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 6 (addr a.pos)
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold length;decide) (addi 10 10 152)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board)
    (retireAddi _ _ H8.agree H8.board _ _ _) rfl 10 (addr (src a)) (by decide) (by
      change cpuPut (cpuAdvance s8 4) 10 (s8.reg 10 + addr 152) = _
      simp (config := {decide := true}) only [s8,s4,arg0,← BitVec.ofNat_add,putOther,putSelf];rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 10 (addr (src a))
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold length;decide) (addi 7 0 0)
    (by cases a.preset <;> decide) (decode12 _ _ H12.board)
    (retireAddi _ _ H12.agree H12.board _ _ _) rfl 7 (addr 0) (by decide) (by
      change cpuPut (cpuAdvance s12 4) 7 (s12.reg 0 + 0) = _
      rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 7 (addr 0)
  have row : Row e m a 0 16 u16 s16 := by
    refine ⟨H16,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | (rw [← mem]; exact start)
      | (simp (config := {decide := true}) only [s16,s12,s8,s4,putOther,putSelf,arg1,arg2])
  have run : Runs e m a m0 s0 (footprint e m a) :=
    f0.pre (f4.pre (f8.pre (f12.pre (loop he ha a.size 0 row (Nat.zero_add _)))))
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.ProduceCopyBits
