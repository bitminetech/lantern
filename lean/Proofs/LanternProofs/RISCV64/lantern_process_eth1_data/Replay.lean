import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_process_eth1_data.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_process_eth1_data

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessEth1Data
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses retireBne retireBltu mulOp mulhuOp retireSll retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off)) :
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p + off)))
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
  obtain ⟨v, rt, bv, av, sys⟩ := NodeForkLimit.retire_load_8 u s ag bd 4 base rd imm win hal hr
  have val : read64Mem s.mem (s.reg base + imm.signExtend 64) = addr (u64At s.mem (p + off)) := by
    rw [ptr, read64Mem_eq_ofNat_u64At s.mem _ fit]
  refine ⟨v, rt, bv, ?_, sys, ?_, ?_⟩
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
  saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → r ≠ 30 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Preset}

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e p i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide)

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 12 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17 ∧ r ≠ 6 ∧ r ≠ 11 ∧ r ≠ 30) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ lengthOf p) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → r ≠ 30 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 12 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17 ∨ dst = 6 ∨ dst = 11 ∨ dst = 30)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e p (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31 hnew6 hnew11 hn30
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31 hnew6 hnew11 hn30)

private theorem read (ha : admitted e m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf a.preset)
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 12 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17 ∨ rd = 6 ∨ rd = 11 ∨ rd = 30)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.preset (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf a.preset)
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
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
    (evenK : k%2 = 0) (lim : k+4 ≤ lengthOf p)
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

private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl

private theorem keep (s : CPU) (b : Lantern.Reference.Memory) (r : Reg) :
    ({cpuAdvance s 4 with mem := b} : CPU).reg r = s.reg r := rfl

private theorem stateRAM (ha : admitted e m a) {x : Nat} (h : a.state ≤ x) (hi : x+8 ≤ a.state+a.extent) :
    RAMWindow (addr x) 8 := by
  rw [show addr x = addr a.state + addr (x-a.state) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h]]
  exact ha.2.2.1.offset (by omega)

private theorem finish (ha : admitted e m a) (h : Ready e p k u s) {status : Nat} (small : status < 2^64) (ok : Post m a status s.mem)
    (even : k%2 = 0) (lim : k+8 ≤ lengthOf p) (wide : isRVC (half p k) = false)
    (wide' : isRVC (half p (k+4)) = false) {imm : BitVec 12} (val : imm.signExtend 64 = addr status) (zero : Dec32 p u k (addi 10 0 imm))
    (ret : ∀ v, ScalarBoard v → Dec32 p v (k+4) wideRet) :
    Runs e m a u s [quiet e k,quiet e (k+4)] := by
  obtain ⟨v,t,hv⟩ := setReg h even (by omega) _ wide zero
    (retireAddi _ _ h.agree h.board _ _ _) rfl 10 (addr status) (by decide) (by change cpuPut _ 10 ((0 : Addr) + imm.signExtend 64) = _;rw [val];exact congrArg (cpuPut (cpuAdvance s 4) 10) (BitVec.zero_add _))
    (ev := quiet e k) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact t.pre (closeWide ha hv (by rw [putSelf _ _ _ _ (by decide)];rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];exact ok)
    (by omega) lim wide' (ret v hv.board))
private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]
def outLog (e : Env) (a : Args) := writeLog e 368 (a.out) :: quiet e 372 :: quiet e 376 :: []
def adoptLog (e : Env) (a : Args) := readLog e 296 (src a+8*0) :: writeLog e 300 (selected a+8*0) :: readLog e 304 (src a+8*1) :: writeLog e 308 (selected a+8*1) :: readLog e 312 (src a+8*2) :: writeLog e 316 (selected a+8*2) :: readLog e 320 (src a+8*3) :: writeLog e 324 (selected a+8*3) :: readLog e 328 (src a+8*4) :: writeLog e 332 (selected a+8*4) :: readLog e 336 (src a+8*5) :: writeLog e 340 (selected a+8*5) :: readLog e 344 (src a+8*6) :: writeLog e 348 (selected a+8*6) :: readLog e 352 (src a+8*7) :: writeLog e 356 (selected a+8*7) :: readLog e 360 (src a+8*8) :: writeLog e 364 (selected a+8*8) :: outLog e a
def selectLog (e : Env) (a : Args) := quiet e 288 :: quiet e 292 ::
  (if wins a then adoptLog e a else outLog e a)
def appendLog (e : Env) (a : Args) := readLog e 216 (src a+8*0) :: writeLog e 220 (dst a+8*0) :: readLog e 224 (src a+8*1) :: writeLog e 228 (dst a+8*1) :: readLog e 232 (src a+8*2) :: writeLog e 236 (dst a+8*2) :: readLog e 240 (src a+8*3) :: writeLog e 244 (dst a+8*3) :: readLog e 248 (src a+8*4) :: writeLog e 252 (dst a+8*4) :: readLog e 256 (src a+8*5) :: writeLog e 260 (dst a+8*5) :: readLog e 264 (src a+8*6) :: writeLog e 268 (dst a+8*6) :: readLog e 272 (src a+8*7) :: writeLog e 276 (dst a+8*7) :: readLog e 280 (src a+8*8) :: writeLog e 284 (dst a+8*8) :: selectLog e a
def commitLog (e : Env) (a : Args) := quiet e 208 :: writeLog e 212 (base a+8) :: appendLog e a
def bumpLog (e : Env) (rest : List Event) := quiet e 196 :: quiet e 200 :: quiet e 204 :: rest
def compareLog (e : Env) (a : Args) (i j : Nat) (rest : List Event) : Nat → List Event
  | 0 => quiet e 192 :: bumpLog e rest
  | n+1 => readLog e (84+12*j) (row a i+8*j) :: readLog e (88+12*j) (src a+8*j) ::
      quiet e (92+12*j) ::
      (if ProcessEth1Data.word (previous a i) j = ProcessEth1Data.word a.vote j then compareLog e a i (j+1) rest n else bumpLog e rest)
def scanLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => commitLog e a
  | n+1 => compareLog e a i 0 (scanLog e a (i+1) n) 9
def beginLog (e : Env) (a : Args) := quiet e 68 :: quiet e 72 :: quiet e 76 :: quiet e 80 :: scanLog e a 0 a.count
def roomLog (e : Env) (a : Args) := quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 ::
  (if 72 ≤ room a then beginLog e a else [quiet e 60,quiet e 64])
def boundLog (e : Env) (a : Args) := quiet e 12 :: quiet e 16 :: readLog e 20 (base a) :: readLog e 24 (base a+8) :: readLog e 28 (base a+24) :: quiet e 32 :: quiet e 36 ::
  (if a.count < bound a then roomLog e a else [quiet e 60,quiet e 64])
def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) := readLog e 0 (a.scratch) :: quiet e 4 :: quiet e 8 ::
  (if 1048576 ≤ a.work then boundLog e a else [quiet e 60,quiet e 64])

private theorem output (ha : admitted e m a) (he : Entry m a)
    (s368 : CPU) (H368 : Ready e a.preset 368 u s368)
    (x14 : s368.reg 14 = addr (a.out))
    {k : Nat} (ok : sufficient a) (h : Filled m a k s368.mem) (n : 9 ≤ k) (w : wins a → 18 ≤ k) :
    Runs e m a u s368 (outLog e a) := by
  obtain ⟨u372,f368,H372,w368⟩ := write (s := s368) ha H368 (by decide) (by unfold lengthOf;decide)
    0 14 0 a.out 0 (by change s368.reg 14 + 0 = _;rw [x14];exact BitVec.add_zero _) rfl
    he.outFit he.outAligned ha.2.2.2.2.2 (by decide)
    (fun _ hq => allowOut ok hq) (by cases a.preset <;> decide) (decode368 _ _ H368.board)
  have rest := finish ha H372 (status := 0) (by decide) ((h.output he ok w368).finish he ok n w w368.holds) (by decide) (by unfold lengthOf;decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (imm := 0) rfl (decode372 _ _ H372.board) (decode376 _)
  exact f368.pre (rest)

private theorem adopt (ha : admitted e m a) (he : Entry m a)
    (s296 : CPU) (H296 : Ready e a.preset 296 u s296)
    (x11 : s296.reg 11 = addr (a.body))
    (x14 : s296.reg 14 = addr (a.out))
    (x28 : s296.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096))
    (ok : sufficient a) (win : wins a) (p0 : Filled m a 9 s296.mem) :
    Runs e m a u s296 (adoptLog e a) := by
  have hb := he.bounds
  have st := he.stateAligned
  have al := he.aligned
  have ba := he.bodyAligned
  have oa := he.outAligned
  have baseAlign : base a % 8 = 0 := by
    unfold base
    have : field a.preset%8 = 0 := by cases a.preset <;> decide
    omega
  have hp : src a % 8 = 0 := by unfold src;omega
  have hd : dst a % 8 = 0 := by unfold dst row;omega
  have hd2 := he.space ok
  obtain ⟨u300,f296,H300⟩ := read (s := s296) ha H296 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 104 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 104 (by
      have bd : s296.reg 11 = addr a.body := x11
      rw [bd];change addr a.body + addr 104 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode296 _ _ H296.board)
  have val296 : u64At s296.mem (a.body+104) = ProcessEth1Data.word a.vote 0 := by
    rw [← p0.source he (i := 0) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val296] at f296 H300
  let s300 := cpuPut (cpuAdvance s296 4) 16 (addr (ProcessEth1Data.word a.vote 0))
  obtain ⟨u304,f300,H304,w300⟩ := write (s := s300) ha H300 (by decide) (by unfold lengthOf;decide)
    16 28 (lower (field a.preset-72)) (selected a+8*0) (ProcessEth1Data.word a.vote 0) (by
      have p : s300.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s300, regPC, keep, putOther, putSelf, x28] <;> rfl
      rw [p,show ((lower (field a.preset-72)) : BitVec 12).signExtend 64 = addr 200 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val296];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 0) (by decide) h)
    (by cases a.preset <;> decide) (decode300 _ _ H300.board)
  let s304 := {cpuAdvance s300 4 with mem := store64Mem s300.mem (addr (selected a+8*0)) (addr (ProcessEth1Data.word a.vote 0))}
  have p1 : Filled m a 10 s304.mem := p0.adopt he ok win (i := 0) (by decide) w300
  obtain ⟨u308,f304,H308⟩ := read (s := s304) ha H304 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 112 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 112 (by
      have bd : s304.reg 11 = addr a.body := by simp (config := {decide := true}) only [s304, s300, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 112 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode304 _ _ H304.board)
  have val304 : u64At s304.mem (a.body+112) = ProcessEth1Data.word a.vote 1 := by
    rw [← p1.source he (i := 1) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val304] at f304 H308
  let s308 := cpuPut (cpuAdvance s304 4) 16 (addr (ProcessEth1Data.word a.vote 1))
  obtain ⟨u312,f308,H312,w308⟩ := write (s := s308) ha H308 (by decide) (by unfold lengthOf;decide)
    16 28 (lower (field a.preset-64)) (selected a+8*1) (ProcessEth1Data.word a.vote 1) (by
      have p : s308.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s308, s304, s300, regPC, keep, putOther, putSelf, x28] <;> rfl
      rw [p,show ((lower (field a.preset-64)) : BitVec 12).signExtend 64 = addr 208 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val304];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 1) (by decide) h)
    (by cases a.preset <;> decide) (decode308 _ _ H308.board)
  let s312 := {cpuAdvance s308 4 with mem := store64Mem s308.mem (addr (selected a+8*1)) (addr (ProcessEth1Data.word a.vote 1))}
  have p2 : Filled m a 11 s312.mem := p1.adopt he ok win (i := 1) (by decide) w308
  obtain ⟨u316,f312,H316⟩ := read (s := s312) ha H312 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 120 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 120 (by
      have bd : s312.reg 11 = addr a.body := by simp (config := {decide := true}) only [s312, s308, s304, s300, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 120 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode312 _ _ H312.board)
  have val312 : u64At s312.mem (a.body+120) = ProcessEth1Data.word a.vote 2 := by
    rw [← p2.source he (i := 2) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val312] at f312 H316
  let s316 := cpuPut (cpuAdvance s312 4) 16 (addr (ProcessEth1Data.word a.vote 2))
  obtain ⟨u320,f316,H320,w316⟩ := write (s := s316) ha H316 (by decide) (by unfold lengthOf;decide)
    16 28 (lower (field a.preset-56)) (selected a+8*2) (ProcessEth1Data.word a.vote 2) (by
      have p : s316.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x28] <;> rfl
      rw [p,show ((lower (field a.preset-56)) : BitVec 12).signExtend 64 = addr 216 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val312];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 2) (by decide) h)
    (by cases a.preset <;> decide) (decode316 _ _ H316.board)
  let s320 := {cpuAdvance s316 4 with mem := store64Mem s316.mem (addr (selected a+8*2)) (addr (ProcessEth1Data.word a.vote 2))}
  have p3 : Filled m a 12 s320.mem := p2.adopt he ok win (i := 2) (by decide) w316
  obtain ⟨u324,f320,H324⟩ := read (s := s320) ha H320 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 128 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 128 (by
      have bd : s320.reg 11 = addr a.body := by simp (config := {decide := true}) only [s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 128 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode320 _ _ H320.board)
  have val320 : u64At s320.mem (a.body+128) = ProcessEth1Data.word a.vote 3 := by
    rw [← p3.source he (i := 3) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val320] at f320 H324
  let s324 := cpuPut (cpuAdvance s320 4) 16 (addr (ProcessEth1Data.word a.vote 3))
  obtain ⟨u328,f324,H328,w324⟩ := write (s := s324) ha H324 (by decide) (by unfold lengthOf;decide)
    16 28 (lower (field a.preset-48)) (selected a+8*3) (ProcessEth1Data.word a.vote 3) (by
      have p : s324.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x28] <;> rfl
      rw [p,show ((lower (field a.preset-48)) : BitVec 12).signExtend 64 = addr 224 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val320];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 3) (by decide) h)
    (by cases a.preset <;> decide) (decode324 _ _ H324.board)
  let s328 := {cpuAdvance s324 4 with mem := store64Mem s324.mem (addr (selected a+8*3)) (addr (ProcessEth1Data.word a.vote 3))}
  have p4 : Filled m a 13 s328.mem := p3.adopt he ok win (i := 3) (by decide) w324
  obtain ⟨u332,f328,H332⟩ := read (s := s328) ha H328 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 136 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 136 (by
      have bd : s328.reg 11 = addr a.body := by simp (config := {decide := true}) only [s328, s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 136 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode328 _ _ H328.board)
  have val328 : u64At s328.mem (a.body+136) = ProcessEth1Data.word a.vote 4 := by
    rw [← p4.source he (i := 4) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val328] at f328 H332
  let s332 := cpuPut (cpuAdvance s328 4) 16 (addr (ProcessEth1Data.word a.vote 4))
  obtain ⟨u336,f332,H336,w332⟩ := write (s := s332) ha H332 (by decide) (by unfold lengthOf;decide)
    16 28 (lower (field a.preset-40)) (selected a+8*4) (ProcessEth1Data.word a.vote 4) (by
      have p : s332.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s332, s328, s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x28] <;> rfl
      rw [p,show ((lower (field a.preset-40)) : BitVec 12).signExtend 64 = addr 232 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val328];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 4) (by decide) h)
    (by cases a.preset <;> decide) (decode332 _ _ H332.board)
  let s336 := {cpuAdvance s332 4 with mem := store64Mem s332.mem (addr (selected a+8*4)) (addr (ProcessEth1Data.word a.vote 4))}
  have p5 : Filled m a 14 s336.mem := p4.adopt he ok win (i := 4) (by decide) w332
  obtain ⟨u340,f336,H340⟩ := read (s := s336) ha H336 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 144 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 144 (by
      have bd : s336.reg 11 = addr a.body := by simp (config := {decide := true}) only [s336, s332, s328, s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 144 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode336 _ _ H336.board)
  have val336 : u64At s336.mem (a.body+144) = ProcessEth1Data.word a.vote 5 := by
    rw [← p5.source he (i := 5) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val336] at f336 H340
  let s340 := cpuPut (cpuAdvance s336 4) 16 (addr (ProcessEth1Data.word a.vote 5))
  obtain ⟨u344,f340,H344,w340⟩ := write (s := s340) ha H340 (by decide) (by unfold lengthOf;decide)
    16 28 (lower (field a.preset-32)) (selected a+8*5) (ProcessEth1Data.word a.vote 5) (by
      have p : s340.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s340, s336, s332, s328, s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x28] <;> rfl
      rw [p,show ((lower (field a.preset-32)) : BitVec 12).signExtend 64 = addr 240 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val336];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 5) (by decide) h)
    (by cases a.preset <;> decide) (decode340 _ _ H340.board)
  let s344 := {cpuAdvance s340 4 with mem := store64Mem s340.mem (addr (selected a+8*5)) (addr (ProcessEth1Data.word a.vote 5))}
  have p6 : Filled m a 15 s344.mem := p5.adopt he ok win (i := 5) (by decide) w340
  obtain ⟨u348,f344,H348⟩ := read (s := s344) ha H344 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 152 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 152 (by
      have bd : s344.reg 11 = addr a.body := by simp (config := {decide := true}) only [s344, s340, s336, s332, s328, s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 152 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode344 _ _ H344.board)
  have val344 : u64At s344.mem (a.body+152) = ProcessEth1Data.word a.vote 6 := by
    rw [← p6.source he (i := 6) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val344] at f344 H348
  let s348 := cpuPut (cpuAdvance s344 4) 16 (addr (ProcessEth1Data.word a.vote 6))
  obtain ⟨u352,f348,H352,w348⟩ := write (s := s348) ha H348 (by decide) (by unfold lengthOf;decide)
    16 28 (lower (field a.preset-24)) (selected a+8*6) (ProcessEth1Data.word a.vote 6) (by
      have p : s348.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s348, s344, s340, s336, s332, s328, s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x28] <;> rfl
      rw [p,show ((lower (field a.preset-24)) : BitVec 12).signExtend 64 = addr 248 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val344];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 6) (by decide) h)
    (by cases a.preset <;> decide) (decode348 _ _ H348.board)
  let s352 := {cpuAdvance s348 4 with mem := store64Mem s348.mem (addr (selected a+8*6)) (addr (ProcessEth1Data.word a.vote 6))}
  have p7 : Filled m a 16 s352.mem := p6.adopt he ok win (i := 6) (by decide) w348
  obtain ⟨u356,f352,H356⟩ := read (s := s352) ha H352 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 160 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 160 (by
      have bd : s352.reg 11 = addr a.body := by simp (config := {decide := true}) only [s352, s348, s344, s340, s336, s332, s328, s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 160 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode352 _ _ H352.board)
  have val352 : u64At s352.mem (a.body+160) = ProcessEth1Data.word a.vote 7 := by
    rw [← p7.source he (i := 7) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val352] at f352 H356
  let s356 := cpuPut (cpuAdvance s352 4) 16 (addr (ProcessEth1Data.word a.vote 7))
  obtain ⟨u360,f356,H360,w356⟩ := write (s := s356) ha H356 (by decide) (by unfold lengthOf;decide)
    16 28 (lower (field a.preset-16)) (selected a+8*7) (ProcessEth1Data.word a.vote 7) (by
      have p : s356.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s356, s352, s348, s344, s340, s336, s332, s328, s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x28] <;> rfl
      rw [p,show ((lower (field a.preset-16)) : BitVec 12).signExtend 64 = addr 256 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val352];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 7) (by decide) h)
    (by cases a.preset <;> decide) (decode356 _ _ H356.board)
  let s360 := {cpuAdvance s356 4 with mem := store64Mem s356.mem (addr (selected a+8*7)) (addr (ProcessEth1Data.word a.vote 7))}
  have p8 : Filled m a 17 s360.mem := p7.adopt he ok win (i := 7) (by decide) w356
  obtain ⟨u364,f360,H364⟩ := read (s := s360) ha H360 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 168 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 168 (by
      have bd : s360.reg 11 = addr a.body := by simp (config := {decide := true}) only [s360, s356, s352, s348, s344, s340, s336, s332, s328, s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 168 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode360 _ _ H360.board)
  have val360 : u64At s360.mem (a.body+168) = ProcessEth1Data.word a.vote 8 := by
    rw [← p8.source he (i := 8) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val360] at f360 H364
  let s364 := cpuPut (cpuAdvance s360 4) 16 (addr (ProcessEth1Data.word a.vote 8))
  obtain ⟨u368,f364,H368,w364⟩ := write (s := s364) ha H364 (by decide) (by unfold lengthOf;decide)
    16 28 (lower (field a.preset-8)) (selected a+8*8) (ProcessEth1Data.word a.vote 8) (by
      have p : s364.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s364, s360, s356, s352, s348, s344, s340, s336, s332, s328, s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x28] <;> rfl
      rw [p,show ((lower (field a.preset-8)) : BitVec 12).signExtend 64 = addr 264 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> unfold selected;cases a.preset <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val360];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowAdopt ok win (i := 8) (by decide) h)
    (by cases a.preset <;> decide) (decode364 _ _ H364.board)
  let s368 := {cpuAdvance s364 4 with mem := store64Mem s364.mem (addr (selected a+8*8)) (addr (ProcessEth1Data.word a.vote 8))}
  have p9 : Filled m a 18 s368.mem := p8.adopt he ok win (i := 8) (by decide) w364
  have rest := output ha he _ H368 (by simp (config := {decide := true}) only [s368, s364, s360, s356, s352, s348, s344, s340, s336, s332, s328, s324, s320, s316, s312, s308, s304, s300, regPC, keep, putOther, putSelf, x14] <;> rfl) ok p9 (by decide) (fun _ => by decide)
  exact f296.pre (f300.pre (f304.pre (f308.pre (f312.pre (f316.pre (f320.pre (f324.pre (f328.pre (f332.pre (f336.pre (f340.pre (f344.pre (f348.pre (f352.pre (f356.pre (f360.pre (f364.pre (rest))))))))))))))))))

private theorem selectVote (ha : admitted e m a) (he : Entry m a)
    (s288 : CPU) (H288 : Ready e a.preset 288 u s288)
    (x11 : s288.reg 11 = addr (a.body))
    (x14 : s288.reg 14 = addr (a.out))
    (x28 : s288.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096))
    (x29 : s288.reg 29 = addr (tally a a.count))
    (ok : sufficient a) (pref : Filled m a 9 s288.mem) :
    Runs e m a u s288 (selectLog e a) := by
  have hb := he.bounds
  have ht := tallyBound a a.count
  obtain ⟨u292,f288,H292⟩ := setReg (s := s288) H288 (by decide) (by unfold lengthOf;decide) (addi 17 0 (lower (period a.preset/2)))
    (by cases a.preset <;> decide) (decode288 _ _ H288.board) (retireAddi _ _ H288.agree H288.board _ _ _) rfl
    17 (addr (bound a/2)) (by decide) (by unfold bound;cases a.preset <;> rfl)
    (ev := quiet e 288) (Event.mk.injEq .. |>.mpr ⟨H288.pc,H288.sp,rfl,rfl⟩)
  let s292 := cpuPut (cpuAdvance s288 4) 17 (addr (bound a/2))
  have taken : s292.pc + (76#13).signExtend 64 = pcAt e 368 := by
    rw [show s292.pc = pcAt e 292 from H292.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s292 (br 17 29 76 .BGEU) = {s292 with pc := pcAt e (if ¬wins a then 368 else 296)} := by
    have lhs : s292.reg 17 = addr (bound a/2) := by simp (config := {decide := true}) only [s292, regPC, keep, putOther, putSelf] <;> rfl
    have rhs : s292.reg 29 = addr (tally a a.count) := by simp (config := {decide := true}) only [s292, regPC, keep, putOther, putSelf, x29] <;> rfl
    change (if decide ((s292.reg 29).toNat ≤ (s292.reg 17).toNat) then {s292 with pc := s292.pc + (76#13).signExtend 64} else cpuAdvance s292 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : tally a a.count < 2^64),Nat.mod_eq_of_lt (by omega : bound a/2 < 2^64),wins,Nat.not_lt]
    split
    · rfl
    · exact congrArg (fun p => {s292 with pc := p}) (advanceAt (s := s292) H292.pc 4)
  obtain ⟨u296,f292,H296⟩ := branch (s := s292) H292 (by decide) (by unfold lengthOf;decide) (br 17 29 76 .BGEU)
    (by cases a.preset <;> decide) (decode292 _ _ H292.board)
    (retireBgeu _ s292 H292.agree H292.board 17 29 76 (by decide) (H292.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if ¬wins a then 368 else 296) = pc292 at f292 H296
  let s296 := {s292 with pc := pc292}
  change Ready e a.preset (if ¬wins a then 368 else 296) u296 s296 at H296
  have rest : Runs e m a u296 s296 (if ¬wins a then outLog e a else adoptLog e a) := by
    by_cases win : wins a
    · rw [ite_eq_right (show ¬¬ wins a from fun h => h win)] at H296 ⊢
      exact adopt ha he _ H296 (by simp (config := {decide := true}) only [s296, s292, regPC, keep, putOther, putSelf, x11] <;> rfl) (by simp (config := {decide := true}) only [s296, s292, regPC, keep, putOther, putSelf, x14] <;> rfl) (by simp (config := {decide := true}) only [s296, s292, regPC, keep, putOther, putSelf, x28] <;> rfl) ok win pref
    · rw [ite_eq_left win] at H296 ⊢
      exact output ha he _ H296 (by simp (config := {decide := true}) only [s296, s292, regPC, keep, putOther, putSelf, x14] <;> rfl) ok pref (by decide) (fun w => (win w).elim)
  rw [ite_not] at rest
  exact f288.pre (f292.pre (rest))

private theorem append (ha : admitted e m a) (he : Entry m a)
    (s216 : CPU) (H216 : Ready e a.preset 216 u s216)
    (x11 : s216.reg 11 = addr (a.body))
    (x14 : s216.reg 14 = addr (a.out))
    (x28 : s216.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096))
    (x15 : s216.reg 15 = addr (dst a))
    (x29 : s216.reg 29 = addr (tally a a.count))
    (ok : sufficient a) (p0 : Filled m a 0 s216.mem) :
    Runs e m a u s216 (appendLog e a) := by
  have hb := he.bounds
  have st := he.stateAligned
  have al := he.aligned
  have ba := he.bodyAligned
  have oa := he.outAligned
  have baseAlign : base a % 8 = 0 := by
    unfold base
    have : field a.preset%8 = 0 := by cases a.preset <;> decide
    omega
  have hp : src a % 8 = 0 := by unfold src;omega
  have hd : dst a % 8 = 0 := by unfold dst row;omega
  have hd2 := he.space ok
  obtain ⟨u220,f216,H220⟩ := read (s := s216) ha H216 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 104 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 104 (by
      have bd : s216.reg 11 = addr a.body := x11
      rw [bd];change addr a.body + addr 104 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode216 _ _ H216.board)
  have val216 : u64At s216.mem (a.body+104) = ProcessEth1Data.word a.vote 0 := by
    rw [← p0.source he (i := 0) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val216] at f216 H220
  let s220 := cpuPut (cpuAdvance s216 4) 16 (addr (ProcessEth1Data.word a.vote 0))
  obtain ⟨u224,f220,H224,w220⟩ := write (s := s220) ha H220 (by decide) (by unfold lengthOf;decide)
    16 15 0 (dst a+8*0) (ProcessEth1Data.word a.vote 0) (by
      have p : s220.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s220, regPC, keep, putOther, putSelf, x15] <;> rfl
      rw [p,show (0 : BitVec 12).signExtend 64 = addr 0 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val216];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 0) (by decide) h)
    (by cases a.preset <;> decide) (decode220 _ _ H220.board)
  let s224 := {cpuAdvance s220 4 with mem := store64Mem s220.mem (addr (dst a+8*0)) (addr (ProcessEth1Data.word a.vote 0))}
  have p1 : Filled m a 1 s224.mem := p0.append he ok (i := 0) (by decide) w220
  obtain ⟨u228,f224,H228⟩ := read (s := s224) ha H224 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 112 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 112 (by
      have bd : s224.reg 11 = addr a.body := by simp (config := {decide := true}) only [s224, s220, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 112 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode224 _ _ H224.board)
  have val224 : u64At s224.mem (a.body+112) = ProcessEth1Data.word a.vote 1 := by
    rw [← p1.source he (i := 1) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val224] at f224 H228
  let s228 := cpuPut (cpuAdvance s224 4) 16 (addr (ProcessEth1Data.word a.vote 1))
  obtain ⟨u232,f228,H232,w228⟩ := write (s := s228) ha H228 (by decide) (by unfold lengthOf;decide)
    16 15 8 (dst a+8*1) (ProcessEth1Data.word a.vote 1) (by
      have p : s228.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s228, s224, s220, regPC, keep, putOther, putSelf, x15] <;> rfl
      rw [p,show (8 : BitVec 12).signExtend 64 = addr 8 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val224];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 1) (by decide) h)
    (by cases a.preset <;> decide) (decode228 _ _ H228.board)
  let s232 := {cpuAdvance s228 4 with mem := store64Mem s228.mem (addr (dst a+8*1)) (addr (ProcessEth1Data.word a.vote 1))}
  have p2 : Filled m a 2 s232.mem := p1.append he ok (i := 1) (by decide) w228
  obtain ⟨u236,f232,H236⟩ := read (s := s232) ha H232 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 120 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 120 (by
      have bd : s232.reg 11 = addr a.body := by simp (config := {decide := true}) only [s232, s228, s224, s220, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 120 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode232 _ _ H232.board)
  have val232 : u64At s232.mem (a.body+120) = ProcessEth1Data.word a.vote 2 := by
    rw [← p2.source he (i := 2) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val232] at f232 H236
  let s236 := cpuPut (cpuAdvance s232 4) 16 (addr (ProcessEth1Data.word a.vote 2))
  obtain ⟨u240,f236,H240,w236⟩ := write (s := s236) ha H236 (by decide) (by unfold lengthOf;decide)
    16 15 16 (dst a+8*2) (ProcessEth1Data.word a.vote 2) (by
      have p : s236.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x15] <;> rfl
      rw [p,show (16 : BitVec 12).signExtend 64 = addr 16 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val232];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 2) (by decide) h)
    (by cases a.preset <;> decide) (decode236 _ _ H236.board)
  let s240 := {cpuAdvance s236 4 with mem := store64Mem s236.mem (addr (dst a+8*2)) (addr (ProcessEth1Data.word a.vote 2))}
  have p3 : Filled m a 3 s240.mem := p2.append he ok (i := 2) (by decide) w236
  obtain ⟨u244,f240,H244⟩ := read (s := s240) ha H240 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 128 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 128 (by
      have bd : s240.reg 11 = addr a.body := by simp (config := {decide := true}) only [s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 128 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode240 _ _ H240.board)
  have val240 : u64At s240.mem (a.body+128) = ProcessEth1Data.word a.vote 3 := by
    rw [← p3.source he (i := 3) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val240] at f240 H244
  let s244 := cpuPut (cpuAdvance s240 4) 16 (addr (ProcessEth1Data.word a.vote 3))
  obtain ⟨u248,f244,H248,w244⟩ := write (s := s244) ha H244 (by decide) (by unfold lengthOf;decide)
    16 15 24 (dst a+8*3) (ProcessEth1Data.word a.vote 3) (by
      have p : s244.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x15] <;> rfl
      rw [p,show (24 : BitVec 12).signExtend 64 = addr 24 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val240];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 3) (by decide) h)
    (by cases a.preset <;> decide) (decode244 _ _ H244.board)
  let s248 := {cpuAdvance s244 4 with mem := store64Mem s244.mem (addr (dst a+8*3)) (addr (ProcessEth1Data.word a.vote 3))}
  have p4 : Filled m a 4 s248.mem := p3.append he ok (i := 3) (by decide) w244
  obtain ⟨u252,f248,H252⟩ := read (s := s248) ha H248 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 136 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 136 (by
      have bd : s248.reg 11 = addr a.body := by simp (config := {decide := true}) only [s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 136 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode248 _ _ H248.board)
  have val248 : u64At s248.mem (a.body+136) = ProcessEth1Data.word a.vote 4 := by
    rw [← p4.source he (i := 4) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val248] at f248 H252
  let s252 := cpuPut (cpuAdvance s248 4) 16 (addr (ProcessEth1Data.word a.vote 4))
  obtain ⟨u256,f252,H256,w252⟩ := write (s := s252) ha H252 (by decide) (by unfold lengthOf;decide)
    16 15 32 (dst a+8*4) (ProcessEth1Data.word a.vote 4) (by
      have p : s252.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x15] <;> rfl
      rw [p,show (32 : BitVec 12).signExtend 64 = addr 32 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val248];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 4) (by decide) h)
    (by cases a.preset <;> decide) (decode252 _ _ H252.board)
  let s256 := {cpuAdvance s252 4 with mem := store64Mem s252.mem (addr (dst a+8*4)) (addr (ProcessEth1Data.word a.vote 4))}
  have p5 : Filled m a 5 s256.mem := p4.append he ok (i := 4) (by decide) w252
  obtain ⟨u260,f256,H260⟩ := read (s := s256) ha H256 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 144 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 144 (by
      have bd : s256.reg 11 = addr a.body := by simp (config := {decide := true}) only [s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 144 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode256 _ _ H256.board)
  have val256 : u64At s256.mem (a.body+144) = ProcessEth1Data.word a.vote 5 := by
    rw [← p5.source he (i := 5) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val256] at f256 H260
  let s260 := cpuPut (cpuAdvance s256 4) 16 (addr (ProcessEth1Data.word a.vote 5))
  obtain ⟨u264,f260,H264,w260⟩ := write (s := s260) ha H260 (by decide) (by unfold lengthOf;decide)
    16 15 40 (dst a+8*5) (ProcessEth1Data.word a.vote 5) (by
      have p : s260.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s260, s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x15] <;> rfl
      rw [p,show (40 : BitVec 12).signExtend 64 = addr 40 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val256];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 5) (by decide) h)
    (by cases a.preset <;> decide) (decode260 _ _ H260.board)
  let s264 := {cpuAdvance s260 4 with mem := store64Mem s260.mem (addr (dst a+8*5)) (addr (ProcessEth1Data.word a.vote 5))}
  have p6 : Filled m a 6 s264.mem := p5.append he ok (i := 5) (by decide) w260
  obtain ⟨u268,f264,H268⟩ := read (s := s264) ha H264 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 152 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 152 (by
      have bd : s264.reg 11 = addr a.body := by simp (config := {decide := true}) only [s264, s260, s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 152 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode264 _ _ H264.board)
  have val264 : u64At s264.mem (a.body+152) = ProcessEth1Data.word a.vote 6 := by
    rw [← p6.source he (i := 6) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val264] at f264 H268
  let s268 := cpuPut (cpuAdvance s264 4) 16 (addr (ProcessEth1Data.word a.vote 6))
  obtain ⟨u272,f268,H272,w268⟩ := write (s := s268) ha H268 (by decide) (by unfold lengthOf;decide)
    16 15 48 (dst a+8*6) (ProcessEth1Data.word a.vote 6) (by
      have p : s268.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x15] <;> rfl
      rw [p,show (48 : BitVec 12).signExtend 64 = addr 48 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val264];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 6) (by decide) h)
    (by cases a.preset <;> decide) (decode268 _ _ H268.board)
  let s272 := {cpuAdvance s268 4 with mem := store64Mem s268.mem (addr (dst a+8*6)) (addr (ProcessEth1Data.word a.vote 6))}
  have p7 : Filled m a 7 s272.mem := p6.append he ok (i := 6) (by decide) w268
  obtain ⟨u276,f272,H276⟩ := read (s := s272) ha H272 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 160 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 160 (by
      have bd : s272.reg 11 = addr a.body := by simp (config := {decide := true}) only [s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 160 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode272 _ _ H272.board)
  have val272 : u64At s272.mem (a.body+160) = ProcessEth1Data.word a.vote 7 := by
    rw [← p7.source he (i := 7) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val272] at f272 H276
  let s276 := cpuPut (cpuAdvance s272 4) 16 (addr (ProcessEth1Data.word a.vote 7))
  obtain ⟨u280,f276,H280,w276⟩ := write (s := s276) ha H276 (by decide) (by unfold lengthOf;decide)
    16 15 56 (dst a+8*7) (ProcessEth1Data.word a.vote 7) (by
      have p : s276.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s276, s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x15] <;> rfl
      rw [p,show (56 : BitVec 12).signExtend 64 = addr 56 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val272];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 7) (by decide) h)
    (by cases a.preset <;> decide) (decode276 _ _ H276.board)
  let s280 := {cpuAdvance s276 4 with mem := store64Mem s276.mem (addr (dst a+8*7)) (addr (ProcessEth1Data.word a.vote 7))}
  have p8 : Filled m a 8 s280.mem := p7.append he ok (i := 7) (by decide) w276
  obtain ⟨u284,f280,H284⟩ := read (s := s280) ha H280 (by decide) (by unfold lengthOf;decide)
    11 a.body a.bodyBytes 168 he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
    16 (by have := he.hasVote;omega) 168 (by
      have bd : s280.reg 11 = addr a.body := by simp (config := {decide := true}) only [s280, s276, s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x11] <;> rfl
      rw [bd];change addr a.body + addr 168 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases a.preset <;> decide) (decode280 _ _ H280.board)
  have val280 : u64At s280.mem (a.body+168) = ProcessEth1Data.word a.vote 8 := by
    rw [← p8.source he (i := 8) (by decide)];unfold src;rw [Nat.add_assoc]
  rw [val280] at f280 H284
  let s284 := cpuPut (cpuAdvance s280 4) 16 (addr (ProcessEth1Data.word a.vote 8))
  obtain ⟨u288,f284,H288,w284⟩ := write (s := s284) ha H284 (by decide) (by unfold lengthOf;decide)
    16 15 64 (dst a+8*8) (ProcessEth1Data.word a.vote 8) (by
      have p : s284.reg 15 = addr (dst a) := by simp (config := {decide := true}) only [s284, s280, s276, s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x15] <;> rfl
      rw [p,show (64 : BitVec 12).signExtend 64 = addr 64 by cases a.preset <;> rfl,← BitVec.ofNat_add] <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by rw [← val280];exact ProcessEth1Data.u64At_lt ..) (fun _ h => allowVote ok (i := 8) (by decide) h)
    (by cases a.preset <;> decide) (decode284 _ _ H284.board)
  let s288 := {cpuAdvance s284 4 with mem := store64Mem s284.mem (addr (dst a+8*8)) (addr (ProcessEth1Data.word a.vote 8))}
  have p9 : Filled m a 9 s288.mem := p8.append he ok (i := 8) (by decide) w284
  have rest := selectVote ha he _ H288 (by simp (config := {decide := true}) only [s288, s284, s280, s276, s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x11] <;> rfl) (by simp (config := {decide := true}) only [s288, s284, s280, s276, s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x14] <;> rfl) (by simp (config := {decide := true}) only [s288, s284, s280, s276, s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x28] <;> rfl) (by simp (config := {decide := true}) only [s288, s284, s280, s276, s272, s268, s264, s260, s256, s252, s248, s244, s240, s236, s232, s228, s224, s220, regPC, keep, putOther, putSelf, x29] <;> rfl) ok p9
  exact f216.pre (f220.pre (f224.pre (f228.pre (f232.pre (f236.pre (f240.pre (f244.pre (f248.pre (f252.pre (f256.pre (f260.pre (f264.pre (f268.pre (f272.pre (f276.pre (f280.pre (f284.pre (rest))))))))))))))))))

private theorem commit (ha : admitted e m a) (he : Entry m a)
    (s208 : CPU) (H208 : Ready e a.preset 208 u s208)
    (x11 : s208.reg 11 = addr (a.body))
    (x14 : s208.reg 14 = addr (a.out))
    (x28 : s208.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096))
    (x15 : s208.reg 15 = addr (dst a))
    (x29 : s208.reg 29 = addr (tally a a.count))
    (x6 : s208.reg 6 = addr (a.count))
    (mem : s208.mem = m) (ok : sufficient a) :
    Runs e m a u s208 (commitLog e a) := by
  have hb := he.bounds
  have st := he.stateAligned
  have al := he.aligned
  have ba := he.bodyAligned
  have oa := he.outAligned
  have baseAlign : base a % 8 = 0 := by
    unfold base
    have : field a.preset%8 = 0 := by cases a.preset <;> decide
    omega
  have hp : src a % 8 = 0 := by unfold src;omega
  have hd : dst a % 8 = 0 := by unfold dst row;omega
  obtain ⟨u212,f208,H212⟩ := setReg (s := s208) H208 (by decide) (by unfold lengthOf;decide) (addi 6 6 1)
    (by cases a.preset <;> decide) (decode208 _ _ H208.board) (retireAddi _ _ H208.agree H208.board _ _ _) rfl
    6 (addr (a.count+1)) (by decide) (by change cpuPut _ 6 (s208.reg 6 + 1) = _;rw [x6];unfold addr;rw [BitVec.ofNat_add];rfl)
    (ev := quiet e 208) (Event.mk.injEq .. |>.mpr ⟨H208.pc,H208.sp,rfl,rfl⟩)
  let s212 := cpuPut (cpuAdvance s208 4) 6 (addr (a.count+1))
  obtain ⟨u216,f212,H216,w212⟩ := write (s := s212) ha H212 (by decide) (by unfold lengthOf;decide)
    6 28 (lower (field a.preset+8)) (base a+8) (a.count+1) (by
      have p : s212.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s212, regPC, keep, putOther, putSelf, x28] <;> rfl
      rw [p,show (lower (field a.preset+8)).signExtend 64 = addr 280 by cases a.preset <;> rfl,← BitVec.ofNat_add]
      unfold base;cases a.preset <;> rfl)
    (putSelf _ _ _ _ (by decide)) (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (by omega) (fun _ h => allowCount ok h)
    (by cases a.preset <;> decide) (decode212 _ _ H212.board)
  let s216 := {cpuAdvance s212 4 with mem := store64Mem s212.mem (addr (base a+8)) (addr (a.count+1))}
  change Write s208.mem _ _ _ at w212
  rw [mem] at w212
  have rest := append ha he s216 H216 (by simp (config := {decide := true}) only [s216, s212, regPC, keep, putOther, putSelf, x11] <;> rfl) (by simp (config := {decide := true}) only [s216, s212, regPC, keep, putOther, putSelf, x14] <;> rfl) (by simp (config := {decide := true}) only [s216, s212, regPC, keep, putOther, putSelf, x28] <;> rfl) (by simp (config := {decide := true}) only [s216, s212, regPC, keep, putOther, putSelf, x15] <;> rfl) (by simp (config := {decide := true}) only [s216, s212, regPC, keep, putOther, putSelf, x29] <;> rfl) ok (start ok w212)
  exact f208.pre (f212.pre (rest))
private structure Loop (m : Lantern.Reference.Memory) (a : Args) (i total rem : Nat) (s : CPU) : Prop where
  mem : s.mem = m
  body : s.reg 11 = addr a.body
  out : s.reg 14 = addr a.out
  high : s.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096)
  count : s.reg 6 = addr a.count
  pos : s.reg 15 = addr (row a i)
  tally : s.reg 29 = addr total
  left : s.reg 30 = addr rem

private theorem round84 (p : Preset) {j : Nat} (hj : j < 9)
    (u : SailMachine) (b : ScalarBoard u) :
    isRVC (half p (84+12*j)) = false ∧ Dec32 p u (84+12*j) (readAt 16 15 (BitVec.ofNat 12 (8*j))) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by cases p <;> decide,decode84 p u b⟩
  · exact ⟨by cases p <;> decide,decode96 p u b⟩
  · exact ⟨by cases p <;> decide,decode108 p u b⟩
  · exact ⟨by cases p <;> decide,decode120 p u b⟩
  · exact ⟨by cases p <;> decide,decode132 p u b⟩
  · exact ⟨by cases p <;> decide,decode144 p u b⟩
  · exact ⟨by cases p <;> decide,decode156 p u b⟩
  · exact ⟨by cases p <;> decide,decode168 p u b⟩
  · exact ⟨by cases p <;> decide,decode180 p u b⟩

private theorem round88 (p : Preset) {j : Nat} (hj : j < 9)
    (u : SailMachine) (b : ScalarBoard u) :
    isRVC (half p (84+12*j+4)) = false ∧ Dec32 p u (84+12*j+4) (readAt 17 11 (BitVec.ofNat 12 (104+8*j))) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by cases p <;> decide,decode88 p u b⟩
  · exact ⟨by cases p <;> decide,decode100 p u b⟩
  · exact ⟨by cases p <;> decide,decode112 p u b⟩
  · exact ⟨by cases p <;> decide,decode124 p u b⟩
  · exact ⟨by cases p <;> decide,decode136 p u b⟩
  · exact ⟨by cases p <;> decide,decode148 p u b⟩
  · exact ⟨by cases p <;> decide,decode160 p u b⟩
  · exact ⟨by cases p <;> decide,decode172 p u b⟩
  · exact ⟨by cases p <;> decide,decode184 p u b⟩

private theorem round92 (p : Preset) {j : Nat} (hj : j < 9)
    (u : SailMachine) (b : ScalarBoard u) :
    isRVC (half p (84+12*j+4+4)) = false ∧ Dec32 p u (84+12*j+4+4) (br 16 17 (BitVec.ofNat 13 (104-12*j)) .BNE) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by cases p <;> decide,decode92 p u b⟩
  · exact ⟨by cases p <;> decide,decode104 p u b⟩
  · exact ⟨by cases p <;> decide,decode116 p u b⟩
  · exact ⟨by cases p <;> decide,decode128 p u b⟩
  · exact ⟨by cases p <;> decide,decode140 p u b⟩
  · exact ⟨by cases p <;> decide,decode152 p u b⟩
  · exact ⟨by cases p <;> decide,decode164 p u b⟩
  · exact ⟨by cases p <;> decide,decode176 p u b⟩
  · exact ⟨by cases p <;> decide,decode188 p u b⟩

private theorem compareWords (ha : admitted e m a) (he : Entry m a) {i rem : Nat} (hi : i < a.count)
    (rest : List Event)
    (cont : ∀ v t, Ready e a.preset 196 v t → Loop m a i (tally a (i+1)) rem t →
        Runs e m a v t (bumpLog e rest))
    (n j : Nat) (size : j+n = 9) (u : SailMachine) (s : CPU) (h : Ready e a.preset (84+12*j) u s)
    (l : Loop m a i (tally a i) rem s)
    (agree : ∀ k, k < j → ProcessEth1Data.word (previous a i) k = ProcessEth1Data.word a.vote k) :
    Runs e m a u s (compareLog e a i j rest n) := by
  induction n generalizing j u s with
  | zero =>
    have eq : j = 9 := by omega
    subst j
    have hit : same a i := allWords.mpr agree
    have v : tally a (i+1) = tally a i+1 := by rw [tally,ite_eq_left hit]
    have H192 : Ready e a.preset 192 u s := h
    let s192 := s
    obtain ⟨u196,f192,H196⟩ := setReg (s := s192) H192 (by decide) (by unfold lengthOf;decide) (addi 29 29 1)
      (by cases a.preset <;> decide) (decode192 _ _ H192.board) (retireAddi _ _ H192.agree H192.board _ _ _) rfl
      29 (addr (tally a i+1)) (by decide) (by change cpuPut _ 29 (s.reg 29 + 1) = _;rw [l.tally];unfold addr;rw [BitVec.ofNat_add];rfl)
      (ev := quiet e 192) (Event.mk.injEq .. |>.mpr ⟨H192.pc,H192.sp,rfl,rfl⟩)
    let s196 := cpuPut (cpuAdvance s192 4) 29 (addr (tally a i+1))
    apply f192.pre
    apply cont _ _ H196
    rw [v]
    refine ⟨l.mem,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) only [s196,s192,regPC,putOther,putSelf,l.body,l.out,l.high,l.count,l.pos,l.tally,l.left]
  | succ n ih =>
    have hj : j < 9 := by omega
    have hb := he.bounds
    have hr := he.rowBounds hi
    have st := he.stateAligned
    have al := he.aligned
    have ba := he.bodyAligned
    have ra : row a i % 8 = 0 := by unfold row;omega
    have off1 : (BitVec.ofNat 12 (8*j)).signExtend 64 = addr (8*j) := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    have off2 : (BitVec.ofNat 12 (104+8*j)).signExtend 64 = addr (104+8*j) := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨wide1,dec1⟩ := round84 a.preset hj _ h.board
    obtain ⟨u1,f1,h1⟩ := read (s := s) ha h (by omega) (by unfold lengthOf;omega)
      15 (row a i+8*j) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
      (fun _ hq => .inl (by unfold Within at *;omega)) 16 (by decide) _
      (by rw [l.pos,off1,← BitVec.ofNat_add];rfl) (by decide) wide1 dec1
    rw [l.mem,Nat.add_zero (row a i+8*j),he.rowWord hi hj] at f1 h1
    let x := ProcessEth1Data.word (previous a i) j
    let y := ProcessEth1Data.word a.vote j
    let s1 := cpuPut (cpuAdvance s 4) 16 (addr x)
    obtain ⟨wide2,dec2⟩ := round88 a.preset hj _ h1.board
    obtain ⟨u2,f2,h2⟩ := read (s := s1) ha h1 (by omega) (by unfold lengthOf;omega)
      11 a.body a.bodyBytes (104+8*j) he.bodyFit (by omega) ha.2.2.2.1 (fun _ hq => .inr (.inl hq))
      17 (by have := he.hasVote;omega) _ (by
        have bd : s1.reg 11 = addr a.body := (putOther _ _ _ _ _ (by decide)).trans l.body
        rw [bd,off2,← BitVec.ofNat_add]) (by decide) wide2 dec2
    have mem1 : s1.mem = m := l.mem
    rw [mem1,show a.body+(104+8*j) = src a+8*j by unfold src;omega,he.voteWord hj] at f2 h2
    let s2 := cpuPut (cpuAdvance s1 4) 17 (addr y)
    have hx : x < 2^64 := by unfold x;rw [← he.rowWord hi hj];exact ProcessEth1Data.u64At_lt ..
    have hy : y < 2^64 := by unfold y;rw [← he.voteWord hj];exact ProcessEth1Data.u64At_lt ..
    obtain ⟨wide3,dec3⟩ := round92 a.preset hj _ h2.board
    let off := BitVec.ofNat 13 (104-12*j)
    have pos : off.signExtend 64 = addr (104-12*j) := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    have target : s2.pc + off.signExtend 64 = pcAt e 196 := by
      rw [show s2.pc = pcAt e (84+12*j+4+4) from h2.pc,pos,pcAt,BitVec.add_assoc,← BitVec.ofNat_add,
        show 84+12*j+4+4+(104-12*j) = 196 by omega];rfl
    have cpu : cpuStep s2 (br 16 17 off .BNE) = {s2 with pc := pcAt e (if x = y then 84+12*(j+1) else 196)} := by
      have lhs : s2.reg 16 = addr x := by simp (config := {decide := true}) only [s2,s1,putOther,putSelf]
      have rhs : s2.reg 17 = addr y := putSelf _ _ _ _ (by decide)
      change (if decide (s2.reg 16 ≠ s2.reg 17) then {s2 with pc := s2.pc + off.signExtend 64} else cpuAdvance s2 4) = _
      simp only [decide_eq_true_eq,lhs,rhs,target,ne_eq,natEq x y hx hy,ite_not]
      split
      · rw [show 84+12*(j+1) = 84+12*j+4+4+4 by omega]
        exact congrArg (fun p => {s2 with pc := p}) (advanceAt (s := s2) h2.pc 4)
      · rfl
    obtain ⟨u3,f3,h3⟩ := branch (s := s2) h2 (by omega) (by unfold lengthOf;omega)
      (br 16 17 off .BNE) wide3 dec3
      (retireBne _ s2 h2.agree h2.board 16 17 off (by rw [pos,BitVec.toNat_ofNat];omega)
        (h2.even (by omega) (by unfold lengthOf;omega))) rfl _ cpu rfl
    rw [compareLog,show 88+12*j = 84+12*j+4 by omega,show 92+12*j = 84+12*j+4+4 by omega]
    apply f1.pre
    apply f2.pre
    apply f3.pre
    by_cases eq : x = y
    · rw [ite_eq_left eq] at h3 ⊢
      rw [ite_eq_left (show ProcessEth1Data.word (previous a i) j = ProcessEth1Data.word a.vote j from eq)]
      apply ih (j+1) (by omega) _ _ h3
      ·
        refine ⟨l.mem,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals simp (config := {decide := true}) only [s2,s1,regPC,putOther,putSelf,l.body,l.out,l.high,l.count,l.pos,l.tally,l.left]
      · intro k hk
        by_cases ke : k = j
        · subst k;exact eq
        · exact agree k (by omega)
    · rw [ite_eq_right eq] at h3 ⊢
      rw [ite_eq_right (show ProcessEth1Data.word (previous a i) j ≠ ProcessEth1Data.word a.vote j from eq)]
      have miss : ¬same a i := fun same => eq (allWords.mp same j hj)
      apply cont _ _ h3
      rw [tally,ite_eq_right miss]
      refine ⟨l.mem,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals simp (config := {decide := true}) only [s2,s1,regPC,putOther,putSelf,l.body,l.out,l.high,l.count,l.pos,l.tally,l.left]
private theorem scan (ha : admitted e m a) (he : Entry m a) (ok : sufficient a)
    (n i : Nat) (count : i+n = a.count) (u : SailMachine) (s : CPU)
    (h : Ready e a.preset (if n = 0 then 208 else 84) u s)
    (l : Loop m a i (tally a i) n s) : Runs e m a u s (scanLog e a i n) := by
  induction n generalizing i u s with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    exact commit ha he _ h l.body l.out l.high l.pos l.tally l.count l.mem ok
  | succ n ih =>
    rw [scanLog]
    refine compareWords ha he (rem := n+1) (i := i) (by omega) _ ?_ 9 0 rfl u s h l (by intros;omega)
    intro v s196 H196 reg
    have hb := he.bounds
    obtain ⟨u200,f196,H200⟩ := setReg (s := s196) H196 (by decide) (by unfold lengthOf;decide) (addi 15 15 72)
      (by cases a.preset <;> decide) (decode196 _ _ H196.board) (retireAddi _ _ H196.agree H196.board _ _ _) rfl
      15 (addr (row a (i+1))) (by decide) (by
        change cpuPut _ 15 (s196.reg 15 + addr 72) = _
        rw [reg.pos,← BitVec.ofNat_add,show row a i+72 = row a (i+1) by unfold row;omega])
      (ev := quiet e 196) (Event.mk.injEq .. |>.mpr ⟨H196.pc,H196.sp,rfl,rfl⟩)
    let s200 := cpuPut (cpuAdvance s196 4) 15 (addr (row a (i+1)))
    obtain ⟨u204,f200,H204⟩ := setReg (s := s200) H200 (by decide) (by unfold lengthOf;decide) (addi 30 30 (-1))
      (by cases a.preset <;> decide) (decode200 _ _ H200.board) (retireAddi _ _ H200.agree H200.board _ _ _) rfl
      30 (addr n) (by decide) (by
        have rem : s200.reg 30 = addr (n+1) := (putOther _ _ _ _ _ (by decide)).trans reg.left
        change cpuPut _ 30 (s200.reg 30 + (-1)) = _
        rw [rem];unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
      (ev := quiet e 200) (Event.mk.injEq .. |>.mpr ⟨H200.pc,H200.sp,rfl,rfl⟩)
    let s204 := cpuPut (cpuAdvance s200 4) 30 (addr n)
    have taken : s204.pc + ((-120 : BitVec 13)).signExtend 64 = pcAt e 84 := by
      rw [show s204.pc = pcAt e 204 from H204.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s204 (br 30 0 (-120) .BNE) = {s204 with pc := pcAt e (if n ≠ 0 then 84 else 208)} := by
      have lhs : s204.reg 30 = addr (n) := by simp (config := {decide := true}) only [s204, s200, regPC, keep, putOther, putSelf] <;> rfl
      have rhs : s204.reg 0 = addr (0) := rfl
      change (if decide (s204.reg 30 ≠ s204.reg 0) then {s204 with pc := s204.pc + ((-120 : BitVec 13)).signExtend 64} else cpuAdvance s204 4) = _
      simp only [decide_eq_true_eq,lhs,rhs,taken,ne_eq,natEq n 0 (by omega) (by decide)]
      split
      · rfl
      · exact congrArg (fun p => {s204 with pc := p}) (advanceAt (s := s204) H204.pc 4)
    obtain ⟨u208,f204,H208⟩ := branch (s := s204) H204 (by decide) (by unfold lengthOf;decide) (br 30 0 (-120) .BNE)
      (by cases a.preset <;> decide) (decode204 _ _ H204.board)
      (retireBne _ s204 H204.agree H204.board 30 0 (-120) (by decide) (H204.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
    generalize pcAt e (if n ≠ 0 then 84 else 208) = pc204 at f204 H208
    let s208 := {s204 with pc := pc204}
    change Ready e a.preset (if n ≠ 0 then 84 else 208) u208 s208 at H208
    have rest : Runs e m a u208 s208 (if n ≠ 0 then scanLog e a (i+1) n else scanLog e a (i+1) n) := by
      rw [ite_self]
      simp only [ne_eq,ite_not] at H208
      apply ih _ (by omega) _ _ H208
      refine ⟨reg.mem,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals simp (config := {decide := true}) only [s208,s204,s200,regPC,putOther,putSelf,
        reg.body,reg.out,reg.high,reg.count,reg.tally]
    rw [ite_self] at rest
    exact f196.pre (f200.pre (f204.pre (rest)))

private theorem beginScan (ha : admitted e m a) (he : Entry m a)
    (s68 : CPU) (H68 : Ready e a.preset 68 u s68)
    (x10 : s68.reg 10 = addr (a.state))
    (x11 : s68.reg 11 = addr (a.body))
    (x14 : s68.reg 14 = addr (a.out))
    (x28 : s68.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096))
    (x15 : s68.reg 15 = addr (a.start))
    (x6 : s68.reg 6 = addr (a.count))
    (mem : s68.mem = m) (ok : sufficient a) :
    Runs e m a u s68 (beginLog e a) := by
  have hb := he.bounds
  obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide) (by unfold lengthOf;decide) (alu 15 10 15 .ADD)
    (by cases a.preset <;> decide) (decode68 _ _ H68.board) (retireAdd _ _ H68.agree H68.board _ _ _) rfl
    15 (addr (row a 0)) (by decide) (by
      have lhs : s68.reg 10 = addr (a.state) := x10
      have rhs : s68.reg 15 = addr (a.start) := x15
      change cpuPut _ 15 (s68.reg 10 + s68.reg 15) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 15 (addr (row a 0))
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold lengthOf;decide) (addi 29 0 1)
    (by cases a.preset <;> decide) (decode72 _ _ H72.board) (retireAddi _ _ H72.agree H72.board _ _ _) rfl
    29 (addr 1) (by decide) (rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 29 (addr 1)
  obtain ⟨u80,f76,H80⟩ := setReg (s := s76) H76 (by decide) (by unfold lengthOf;decide) (addi 30 6 0)
    (by cases a.preset <;> decide) (decode76 _ _ H76.board) (retireAddi _ _ H76.agree H76.board _ _ _) rfl
    30 (addr a.count) (by decide) (by
      have val : s76.reg 6 = addr a.count := by simp (config := {decide := true}) only [s76, s72, regPC, keep, putOther, putSelf, x6] <;> rfl
      change cpuPut _ 30 (s76.reg 6 + addr 0) = _
      rw [val,← BitVec.ofNat_add];rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 30 (addr a.count)
  have taken : s80.pc + (128#13).signExtend 64 = pcAt e 208 := by
    rw [show s80.pc = pcAt e 80 from H80.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s80 (br 30 0 128 .BEQ) = {s80 with pc := pcAt e (if a.count = 0 then 208 else 84)} := by
    have lhs : s80.reg 30 = addr (a.count) := by simp (config := {decide := true}) only [s80, s76, s72, regPC, keep, putOther, putSelf] <;> rfl
    have rhs : s80.reg 0 = addr (0) := by simp (config := {decide := true}) only [s80, s76, s72, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide (s80.reg 30 = s80.reg 0) then {s80 with pc := s80.pc + (128#13).signExtend 64} else cpuAdvance s80 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,natEq a.count 0 (by omega) (by decide)]
    split
    · rfl
    · exact congrArg (fun p => {s80 with pc := p}) (advanceAt (s := s80) H80.pc 4)
  obtain ⟨u84,f80,H84⟩ := branch (s := s80) H80 (by decide) (by unfold lengthOf;decide) (br 30 0 128 .BEQ)
    (by cases a.preset <;> decide) (decode80 _ _ H80.board)
    (NodeStreamList.retireBeq _ s80 H80.agree H80.board 30 0 128 (by decide) (H80.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if a.count = 0 then 208 else 84) = pc80 at f80 H84
  let s84 := {s80 with pc := pc80}
  change Ready e a.preset (if a.count = 0 then 208 else 84) u84 s84 at H84
  have rest : Runs e m a u84 s84 (if a.count = 0 then scanLog e a 0 a.count else scanLog e a 0 a.count) := by
    rw [ite_self]
    apply scan ha he ok _ _ (by omega) _ _ H84
    refine ⟨mem,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) only [s84,s80,s76,s72,regPC,putOther,putSelf,
      x11,x14,x28,x6] <;> rfl
  rw [ite_self] at rest
  exact f68.pre (f72.pre (f76.pre (f80.pre (rest))))

private theorem roomCheck (ha : admitted e m a) (he : Entry m a)
    (s40 : CPU) (H40 : Ready e a.preset 40 u s40)
    (x10 : s40.reg 10 = addr (a.state))
    (x11 : s40.reg 11 = addr (a.body))
    (x14 : s40.reg 14 = addr (a.out))
    (x28 : s40.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096))
    (x15 : s40.reg 15 = addr (a.start))
    (x6 : s40.reg 6 = addr (a.count))
    (x16 : s40.reg 16 = addr (a.next))
    (mem : s40.mem = m) (work : 1048576 ≤ a.work) (cap : a.count < bound a) :
    Runs e m a u s40 (roomLog e a) := by
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (alu 16 16 15 .SUB)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board) (retireSub _ _ H40.agree H40.board _ _ _) rfl
    16 (addr a.next-addr a.start) (by decide) (by change cpuPut _ 16 (s40.reg 16-s40.reg 15) = _;rw [x16,x15])
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 16 (addr a.next-addr a.start)
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold lengthOf;decide) (addi 17 0 72)
    (by cases a.preset <;> decide) (decode44 _ _ H44.board) (retireAddi _ _ H44.agree H44.board _ _ _) rfl
    17 (addr 72) (by decide) (rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 17 (addr 72)
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;decide) (product 5 6 17)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board) (retireProduct _ _ H48.agree H48.board _ _ _) rfl
    5 (addr (a.count*72)) (by decide) (by
      change cpuPut _ 5 (mult_to_bits_half (l := 64) .Signed .Signed (s48.reg 6) (s48.reg 17) .Low) = _
      have lhs : s48.reg 6 = addr a.count := by simp (config := {decide := true}) only [s48, s44, regPC, keep, putOther, putSelf, x6] <;> rfl
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,lhs,
        show s48.reg 17 = addr 72 from rfl,← BitVec.ofNat_mul])
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 5 (addr (a.count*72))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;decide) (alu 16 16 5 .SUB)
    (by cases a.preset <;> decide) (decode52 _ _ H52.board) (retireSub _ _ H52.agree H52.board _ _ _) rfl
    16 (addr (room a)) (by decide) (by
      change cpuPut _ 16 (s52.reg 16-s52.reg 5) = _
      have val : s52.reg 16 = addr a.next-addr a.start := by simp (config := {decide := true}) only [s52,s48,s44,putOther,putSelf]
      rw [val,show s52.reg 5 = addr (a.count*72) from rfl,he.roomEq])
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 16 (addr (room a))
  have small : room a < 2^64 := by have := he.bounds;unfold room;omega
  have taken : s56.pc + (12#13).signExtend 64 = pcAt e 68 := by
    rw [show s56.pc = pcAt e 56 from H56.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s56 (br 16 17 12 .BGEU) = {s56 with pc := pcAt e (if 72 ≤ room a then 68 else 60)} := by
    have lhs : s56.reg 16 = addr (room a) := by simp (config := {decide := true}) only [s56, s52, s48, s44, regPC, keep, putOther, putSelf, x16] <;> rfl
    have rhs : s56.reg 17 = addr (72) := by simp (config := {decide := true}) only [s56, s52, s48, s44, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide ((s56.reg 17).toNat ≤ (s56.reg 16).toNat) then {s56 with pc := s56.pc + (12#13).signExtend 64} else cpuAdvance s56 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by decide : 72 < 2^64)]
    split
    · rfl
    · exact congrArg (fun p => {s56 with pc := p}) (advanceAt (s := s56) H56.pc 4)
  obtain ⟨u60,f56,H60⟩ := branch (s := s56) H56 (by decide) (by unfold lengthOf;decide) (br 16 17 12 .BGEU)
    (by cases a.preset <;> decide) (decode56 _ _ H56.board)
    (retireBgeu _ s56 H56.agree H56.board 16 17 12 (by decide) (H56.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if 72 ≤ room a then 68 else 60) = pc56 at f56 H60
  let s60 := {s56 with pc := pc56}
  change Ready e a.preset (if 72 ≤ room a then 68 else 60) u60 s60 at H60
  have rest : Runs e m a u60 s60 (if 72 ≤ room a then beginLog e a else [quiet e 60,quiet e 64]) := by
    by_cases fit : 72 ≤ room a
    · rw [ite_eq_left fit] at H60 ⊢
      exact beginScan ha he _ H60 (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, regPC, keep, putOther, putSelf, x10] <;> rfl) (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, regPC, keep, putOther, putSelf, x11] <;> rfl) (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, regPC, keep, putOther, putSelf, x14] <;> rfl) (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, regPC, keep, putOther, putSelf, x28] <;> rfl) (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, regPC, keep, putOther, putSelf, x15] <;> rfl) (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, regPC, keep, putOther, putSelf, x6] <;> rfl) mem ⟨work,cap,fit⟩
    · rw [ite_eq_right fit] at H60 ⊢
      exact finish ha H60 (status := 1) (by decide) (by change Post m a 1 s40.mem;rw [mem];exact postError (fun h => fit h.2.2)) (by decide) (by unfold lengthOf;decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (imm := 1) rfl (decode60 _ _ H60.board) (decode64 _)
  exact f40.pre (f44.pre (f48.pre (f52.pre (f56.pre (rest)))))
theorem shiftNat (he : Entry m a) :
    addr a.count >>> bits a.preset = addr (a.count >>> bits a.preset) := by
  have := he.bounds
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (by omega))]

theorem shifted (he : Entry m a) :
    addr (a.count >>> bits a.preset) = 0 ↔ a.count >>> bits a.preset = 0 := by
  have := he.bounds
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (by omega))]
  rfl

private theorem checkPeriod (ha : admitted e m a) (he : Entry m a)
    (s12 : CPU) (H12 : Ready e a.preset 12 u s12)
    (x10 : s12.reg 10 = addr (a.state))
    (x11 : s12.reg 11 = addr (a.body))
    (x14 : s12.reg 14 = addr (a.out))
    (mem : s12.mem = m) (work : 1048576 ≤ a.work) :
    Runs e m a u s12 (boundLog e a) := by
  have hb := he.bounds
  have st := he.stateAligned
  have al := he.aligned
  have ba := he.bodyAligned
  have oa := he.outAligned
  have baseAlign : base a % 8 = 0 := by
    unfold base
    have : field a.preset%8 = 0 := by cases a.preset <;> decide
    omega
  have hp : src a % 8 = 0 := by unfold src;omega
  have hd : dst a % 8 = 0 := by unfold dst row;omega
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold lengthOf;decide) (high 28 (field a.preset))
    (by cases a.preset <;> decide) (decode12 _ _ H12.board) (retireHigh _ _ _ _ H12.agree H12.board) rfl
    28 (addr (((field a.preset+2048)/4096)*4096)) (by decide)
    (by cases a.preset <;> rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 28 (addr (((field a.preset+2048)/4096)*4096))
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold lengthOf;decide) (alu 28 10 28 .ADD)
    (by cases a.preset <;> decide) (decode16 _ _ H16.board) (retireAdd _ _ H16.agree H16.board _ _ _) rfl
    28 (addr (a.state+((field a.preset+2048)/4096)*4096)) (by decide) (by
      have lhs : s16.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s16, regPC, keep, putOther, putSelf, x10] <;> rfl
      have rhs : s16.reg 28 = addr (((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s16, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 28 (s16.reg 10 + s16.reg 28) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 28 (addr (a.state+((field a.preset+2048)/4096)*4096))
  obtain ⟨u24,f20,H24⟩ := read (s := s20) ha H20 (by decide) (by unfold lengthOf;decide)
    28 (base a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun _ hq => .inl (by unfold Within at *;omega))
    15 (by decide) (lower (field a.preset)) (by
      have reg20 : s20.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s20, s16, regPC, keep, putOther, putSelf] <;> rfl
      have eq : addr (((field a.preset+2048)/4096)*4096) + (lower (field a.preset)).signExtend 64 =
          addr (field a.preset) := by cases a.preset <;> decide
      rw [reg20,show addr (a.state+((field a.preset+2048)/4096)*4096) = addr a.state + addr (((field a.preset+2048)/4096)*4096) by unfold addr;rw [BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [base,Nat.add_assoc,Nat.add_zero] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode20 _ _ H20.board)
  have val20 : u64At s20.mem (base a+0) = a.start := by change u64At s12.mem _ = _;rw [mem];exact he.startEq
  rw [val20] at f20 H24
  let s24 := cpuPut (cpuAdvance s20 4) 15 (addr (a.start))
  obtain ⟨u28,f24,H28⟩ := read (s := s24) ha H24 (by decide) (by unfold lengthOf;decide)
    28 (base a+8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun _ hq => .inl (by unfold Within at *;omega))
    6 (by decide) (lower (field a.preset+8)) (by
      have reg24 : s24.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl
      have eq : addr (((field a.preset+2048)/4096)*4096) + (lower (field a.preset+8)).signExtend 64 =
          addr (field a.preset+8) := by cases a.preset <;> decide
      rw [reg24,show addr (a.state+((field a.preset+2048)/4096)*4096) = addr a.state + addr (((field a.preset+2048)/4096)*4096) by unfold addr;rw [BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [base,Nat.add_assoc,Nat.add_zero] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode24 _ _ H24.board)
  have val24 : u64At s24.mem (base a+8+0) = a.count := by change u64At s12.mem _ = _;rw [mem];exact he.countEq
  rw [val24] at f24 H28
  let s28 := cpuPut (cpuAdvance s24 4) 6 (addr (a.count))
  obtain ⟨u32,f28,H32⟩ := read (s := s28) ha H28 (by decide) (by unfold lengthOf;decide)
    28 (base a+24) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun _ hq => .inl (by unfold Within at *;omega))
    16 (by decide) (lower (field a.preset+24)) (by
      have reg28 : s28.reg 28 = addr (a.state+((field a.preset+2048)/4096)*4096) := by simp (config := {decide := true}) only [s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl
      have eq : addr (((field a.preset+2048)/4096)*4096) + (lower (field a.preset+24)).signExtend 64 =
          addr (field a.preset+24) := by cases a.preset <;> decide
      rw [reg28,show addr (a.state+((field a.preset+2048)/4096)*4096) = addr a.state + addr (((field a.preset+2048)/4096)*4096) by unfold addr;rw [BitVec.ofNat_add],BitVec.add_assoc,eq,← BitVec.ofNat_add]
      simp only [base,Nat.add_assoc,Nat.add_zero] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode28 _ _ H28.board)
  have val28 : u64At s28.mem (base a+24+0) = a.next := by change u64At s12.mem _ = _;rw [mem];exact he.nextEq
  rw [val28] at f28 H32
  let s32 := cpuPut (cpuAdvance s28 4) 16 (addr (a.next))
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;decide) (lantern_store_size.shift 5 6 (BitVec.ofNat 6 (bits a.preset)) .SRLI)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireSrl _ _ H32.agree H32.board _ _ _) rfl
    5 (addr (a.count >>> bits a.preset)) (by decide) (by
      have count : s32.reg 6 = addr a.count := by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 5 (s32.reg 6 >>> (BitVec.ofNat 6 (bits a.preset)).toNat) = _
      rw [count,show (BitVec.ofNat 6 (bits a.preset)).toNat = bits a.preset by cases a.preset <;> decide,shiftNat he])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 5 (addr (a.count >>> bits a.preset))
  have full : a.count >>> bits a.preset = 0 ↔ a.count < bound a := by
    unfold bound;rw [Nat.shiftRight_eq_div_pow];cases a.preset <;> simp [ProcessEth1Data.bits,period] <;> omega
  have taken : s36.pc + (24#13).signExtend 64 = pcAt e 60 := by
    rw [show s36.pc = pcAt e 36 from H36.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s36 (br 5 0 24 .BNE) = {s36 with pc := pcAt e (if ¬a.count < bound a then 60 else 40)} := by
    have lhs : s36.reg 5 = addr (a.count >>> bits a.preset) := by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl
    have rhs : s36.reg 0 = addr (0) := by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide (s36.reg 5 ≠ s36.reg 0) then {s36 with pc := s36.pc + (24#13).signExtend 64} else cpuAdvance s36 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,show addr 0 = 0 from rfl,ne_eq,shifted he,full]
    split
    · rfl
    · exact congrArg (fun p => {s36 with pc := p}) (advanceAt (s := s36) H36.pc 4)
  obtain ⟨u40,f36,H40⟩ := branch (s := s36) H36 (by decide) (by unfold lengthOf;decide) (br 5 0 24 .BNE)
    (by cases a.preset <;> decide) (decode36 _ _ H36.board)
    (retireBne _ s36 H36.agree H36.board 5 0 24 (by decide) (H36.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if ¬a.count < bound a then 60 else 40) = pc36 at f36 H40
  let s40 := {s36 with pc := pc36}
  change Ready e a.preset (if ¬a.count < bound a then 60 else 40) u40 s40 at H40
  have rest : Runs e m a u40 s40 (if ¬a.count < bound a then [quiet e 60,quiet e 64] else roomLog e a) := by
    by_cases good : a.count < bound a
    · rw [ite_eq_right (fun h => h good)] at H40 ⊢
      exact roomCheck ha he _ H40 (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf, x10] <;> rfl) (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf, x11] <;> rfl) (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf, x14] <;> rfl) (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl) mem work good
    · rw [ite_eq_left good] at H40 ⊢
      exact finish ha H40 (status := 1) (by decide) (by change Post m a 1 s12.mem;rw [mem];exact postError (fun h => good h.2.1)) (by decide) (by unfold lengthOf;decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (imm := 1) rfl (decode60 _ _ H40.board) (decode64 _)
  rw [ite_not] at rest
  exact f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (f32.pre (f36.pre (rest)))))))
private theorem startBody (ha : admitted e m a) (he : Entry m a) (s0 : CPU)
    (H0 : Ready e a.preset 0 u s0) (x10 : s0.reg 10 = addr a.state) (x11 : s0.reg 11 = addr a.body)
    (x13 : s0.reg 13 = addr a.scratch) (x14 : s0.reg 14 = addr a.out) (mem : s0.mem = m) :
    Runs e m a u s0 (footprint e m a) := by
  have hb := he.bounds
  obtain ⟨u4,f0,H4⟩ := read (s := s0) ha H0 (by decide) (by unfold lengthOf;decide)
    13 a.scratch 8 0 (by unfold Fits;omega) he.workAligned ha.2.2.2.2.1 (fun _ h => .inr (.inr h))
    16 (by decide) 0 (by rw [x13];exact BitVec.add_zero _) (by decide) (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  have val : u64At s0.mem (a.scratch+0) = a.work := by rw [mem];exact he.workEq
  rw [val] at H4 f0
  let s4 := cpuPut (cpuAdvance s0 4) 16 (addr a.work)
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;decide) (high 17 1048576)
    (by cases a.preset <;> decide) (decode4 _ _ H4.board) (retireHigh _ _ _ _ H4.agree H4.board) rfl
    17 (addr (((1048576+2048)/4096)*4096)) (by decide)
    (by rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 17 (addr (((1048576+2048)/4096)*4096))
  have taken : s8.pc + (52#13).signExtend 64 = pcAt e 60 := by
    rw [show s8.pc = pcAt e 8 from H8.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s8 (br 16 17 52 .BLTU) = {s8 with pc := pcAt e (if a.work < 1048576 then 60 else 12)} := by
    have lhs : s8.reg 16 = addr (a.work) := by simp (config := {decide := true}) only [s8, s4, regPC, keep, putOther, putSelf] <;> rfl
    have rhs : s8.reg 17 = addr (1048576) := by simp (config := {decide := true}) only [s8, s4, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide ((s8.reg 16).toNat < (s8.reg 17).toNat) then {s8 with pc := s8.pc + (52#13).signExtend 64} else cpuAdvance s8 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.work < 2^64),Nat.mod_eq_of_lt (by decide : 1048576 < 2^64)]
    split
    · rfl
    · exact congrArg (fun p => {s8 with pc := p}) (advanceAt (s := s8) H8.pc 4)
  obtain ⟨u12,f8,H12⟩ := branch (s := s8) H8 (by decide) (by unfold lengthOf;decide) (br 16 17 52 .BLTU)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board)
    (retireBltu _ s8 H8.agree H8.board 16 17 52 (by
      change Sail.BitVec.access (s8.pc + (52#13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H8.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if a.work < 1048576 then 60 else 12) = pc8 at f8 H12
  let s12 := {s8 with pc := pc8}
  change Ready e a.preset (if a.work < 1048576 then 60 else 12) u12 s12 at H12
  have rest : Runs e m a u12 s12 (if a.work < 1048576 then [quiet e 60,quiet e 64] else boundLog e a) := by
    by_cases no : a.work < 1048576
    · rw [ite_eq_left no] at H12 ⊢
      exact finish ha H12 (status := 1) (by decide) (by change Post m a 1 s0.mem;rw [mem];exact postError (fun h => Nat.not_le.mpr no h.1)) (by decide) (by unfold lengthOf;decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (imm := 1) rfl (decode60 _ _ H12.board) (decode64 _)
    · rw [ite_eq_right no] at H12 ⊢
      exact checkPeriod ha he _ H12 (by simp (config := {decide := true}) only [s12, s8, s4, regPC, keep, putOther, putSelf, x10] <;> rfl) (by simp (config := {decide := true}) only [s12, s8, s4, regPC, keep, putOther, putSelf, x11] <;> rfl) (by simp (config := {decide := true}) only [s12, s8, s4, regPC, keep, putOther, putSelf, x14] <;> rfl) mem (Nat.le_of_not_lt no)
  rw [show (if a.work < 1048576 then [quiet e 60,quiet e 64] else boundLog e a) =
    (if 1048576 ≤ a.work then boundLog e a else [quiet e 60,quiet e 64]) by by_cases fail : a.work < 1048576 <;> simp [fail,show 1048576 ≤ a.work ↔ ¬a.work < 1048576 by omega]] at rest
  exact f0.pre (f4.pre (f8.pre (rest)))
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

  have H0 : Ready e a.preset 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.state := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.body := h.argRegs 1 (by simp [argsList])
  have arg3 : s0.reg 13 = addr a.scratch := h.argRegs 3 (by simp [argsList])
  have arg4 : s0.reg 14 = addr a.out := h.argRegs 4 (by simp [argsList])
  have run := startBody ha he s0 H0 arg0 arg1 arg3 arg4 mem
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_process_eth1_data
