import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_settle_builder_payment.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_settle_builder_payment

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SettleBuilderPayment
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide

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
  saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 11 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Preset}

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e p i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide)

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 12 ∧ r ≠ 11 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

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
    (saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 11 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 12 ∨ dst = 11 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17)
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
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf a.preset)
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 12 ∨ rd = 11 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17)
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
def clearLog (e : Env) (a : Args) := writeLog e 140 (payment a + 8*0) :: writeLog e 144 (payment a + 8*1) :: writeLog e 148 (payment a + 8*2) :: writeLog e 152 (payment a + 8*3) :: writeLog e 156 (payment a + 8*4) :: writeLog e 160 (payment a + 8*5) :: writeLog e 164 (payment a + 8*6) :: quiet e 168 :: quiet e 172 :: []
def addLog (e : Env) (a : Args) := quiet e 88 :: writeLog e 92 (header a+8) :: quiet e 96 :: readLog e 100 (src a + 8*0) :: writeLog e 104 (dst a + 8*0) :: readLog e 108 (src a + 8*1) :: writeLog e 112 (dst a + 8*1) :: readLog e 116 (src a + 8*2) :: writeLog e 120 (dst a + 8*2) :: readLog e 124 (src a + 8*3) :: writeLog e 128 (dst a + 8*3) :: readLog e 132 (src a + 8*4) :: writeLog e 136 (dst a + 8*4) :: clearLog e a
def missLog (e : Env) := [quiet e 184,quiet e 188]
def checkLog (e : Env) (a : Args) := quiet e 44 :: quiet e 48 :: quiet e 52 :: readLog e 56 (header a+8) :: readLog e 60 (header a) :: quiet e 64 :: quiet e 68 :: quiet e 72 :: readLog e 76 (header a+16) :: quiet e 80 :: quiet e 84 ::
  (if room a < 40 then missLog e else addLog e a)
def validLog (e : Env) (a : Args) := quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 28 :: quiet e 32 :: readLog e 36 (payment a+32) :: quiet e 40 ::
  (if a.amount = 0 then clearLog e a else checkLog e a)
def footprint (e : Env) (_ : Memory) (a : Args) := readLog e 0 (a.index) :: quiet e 4 :: quiet e 8 ::
  (if limit a.preset ≤ a.pos then [quiet e 176,quiet e 180] else validLog e a)

private theorem clear (ha : admitted e m a) (he : Entry m a)
    (s140 : CPU) (H140 : Ready e a.preset 140 u s140)
    (x14 : s140.reg 14 = addr (payment a))
    (ok : Good a) (pref : Clearing m a 0 s140.mem) :
    Runs e m a u s140 (clearLog e a) := by
  have lim := he.bounds
  have place := he.valid ok.valid
  have st := he.stateAligned
  have headAlign : header a % 8 = 0 := by have := layout a.preset;unfold header;omega
  obtain ⟨u144,f140,H144,w140⟩ := write (s := s140) ha H140 (by decide) (by unfold lengthOf;decide)
    0 14 0 (payment a + 8*0) (0) (by
      have reg140 : s140.reg 14 = addr (payment a) := x14
      change s140.reg 14 + addr 0 = _
      rw [reg140,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.zero (i := 0) (by decide) hq) (by cases a.preset <;> decide) (decode140 _ _ H140.board)
  let s144 := {cpuAdvance s140 4 with mem := store64Mem s140.mem (addr (payment a + 8*0)) (addr (0))}
  have c1 : Clearing m a 1 s144.mem := pref.next he ok (by decide) w140
  obtain ⟨u148,f144,H148,w144⟩ := write (s := s144) ha H144 (by decide) (by unfold lengthOf;decide)
    0 14 8 (payment a + 8*1) (0) (by
      have reg144 : s144.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s144, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s144.reg 14 + addr 8 = _
      rw [reg144,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.zero (i := 1) (by decide) hq) (by cases a.preset <;> decide) (decode144 _ _ H144.board)
  let s148 := {cpuAdvance s144 4 with mem := store64Mem s144.mem (addr (payment a + 8*1)) (addr (0))}
  have c2 : Clearing m a 2 s148.mem := c1.next he ok (by decide) w144
  obtain ⟨u152,f148,H152,w148⟩ := write (s := s148) ha H148 (by decide) (by unfold lengthOf;decide)
    0 14 16 (payment a + 8*2) (0) (by
      have reg148 : s148.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s148, s144, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s148.reg 14 + addr 16 = _
      rw [reg148,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.zero (i := 2) (by decide) hq) (by cases a.preset <;> decide) (decode148 _ _ H148.board)
  let s152 := {cpuAdvance s148 4 with mem := store64Mem s148.mem (addr (payment a + 8*2)) (addr (0))}
  have c3 : Clearing m a 3 s152.mem := c2.next he ok (by decide) w148
  obtain ⟨u156,f152,H156,w152⟩ := write (s := s152) ha H152 (by decide) (by unfold lengthOf;decide)
    0 14 24 (payment a + 8*3) (0) (by
      have reg152 : s152.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s152, s148, s144, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s152.reg 14 + addr 24 = _
      rw [reg152,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.zero (i := 3) (by decide) hq) (by cases a.preset <;> decide) (decode152 _ _ H152.board)
  let s156 := {cpuAdvance s152 4 with mem := store64Mem s152.mem (addr (payment a + 8*3)) (addr (0))}
  have c4 : Clearing m a 4 s156.mem := c3.next he ok (by decide) w152
  obtain ⟨u160,f156,H160,w156⟩ := write (s := s156) ha H156 (by decide) (by unfold lengthOf;decide)
    0 14 32 (payment a + 8*4) (0) (by
      have reg156 : s156.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s156, s152, s148, s144, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s156.reg 14 + addr 32 = _
      rw [reg156,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.zero (i := 4) (by decide) hq) (by cases a.preset <;> decide) (decode156 _ _ H156.board)
  let s160 := {cpuAdvance s156 4 with mem := store64Mem s156.mem (addr (payment a + 8*4)) (addr (0))}
  have c5 : Clearing m a 5 s160.mem := c4.next he ok (by decide) w156
  obtain ⟨u164,f160,H164,w160⟩ := write (s := s160) ha H160 (by decide) (by unfold lengthOf;decide)
    0 14 40 (payment a + 8*5) (0) (by
      have reg160 : s160.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s160, s156, s152, s148, s144, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s160.reg 14 + addr 40 = _
      rw [reg160,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.zero (i := 5) (by decide) hq) (by cases a.preset <;> decide) (decode160 _ _ H160.board)
  let s164 := {cpuAdvance s160 4 with mem := store64Mem s160.mem (addr (payment a + 8*5)) (addr (0))}
  have c6 : Clearing m a 6 s164.mem := c5.next he ok (by decide) w160
  obtain ⟨u168,f164,H168,w164⟩ := write (s := s164) ha H164 (by decide) (by unfold lengthOf;decide)
    0 14 48 (payment a + 8*6) (0) (by
      have reg164 : s164.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s164, s160, s156, s152, s148, s144, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s164.reg 14 + addr 48 = _
      rw [reg164,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by decide)
    (fun _ hq => ok.zero (i := 6) (by decide) hq) (by cases a.preset <;> decide) (decode164 _ _ H164.board)
  let s168 := {cpuAdvance s164 4 with mem := store64Mem s164.mem (addr (payment a + 8*6)) (addr (0))}
  have c7 : Clearing m a 7 s168.mem := c6.next he ok (by decide) w164
  have rest := finish ha H168 (status := 0) (by decide) (c7.finish he ok) (by decide) (by unfold lengthOf;decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (imm := 0) rfl (decode168 _ _ H168.board) (decode172 _)
  exact f140.pre (f144.pre (f148.pre (f152.pre (f156.pre (f160.pre (f164.pre (rest)))))))

private theorem append (ha : admitted e m a) (he : Entry m a)
    (s88 : CPU) (H88 : Ready e a.preset 88 u s88)
    (x10 : s88.reg 10 = addr (a.state))
    (x11 : s88.reg 11 = addr (header a))
    (x12 : s88.reg 12 = addr (a.count))
    (x13 : s88.reg 13 = addr (offset a))
    (x14 : s88.reg 14 = addr (payment a))
    (mem : s88.mem = m) (ok : Good a) (positive : a.amount ≠ 0) :
    Runs e m a u s88 (addLog e a) := by
  have lim := he.bounds
  have place := he.valid ok.valid
  have st := he.stateAligned
  have headAlign : header a % 8 = 0 := by have := layout a.preset;unfold header;omega
  have space := he.space ok positive
  obtain ⟨u92,f88,H92⟩ := setReg (s := s88) H88 (by decide) (by unfold lengthOf;decide) (addi 12 12 1)
    (by cases a.preset <;> decide) (decode88 _ _ H88.board) (retireAddi _ _ H88.agree H88.board _ _ _) rfl
    12 (addr (a.count+1)) (by decide) (by change cpuPut _ 12 (s88.reg 12 + addr 1) = _;rw [x12,← BitVec.ofNat_add])
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 12 (addr (a.count+1))
  obtain ⟨u96,f92,H96,w92⟩ := write (s := s92) ha H92 (by decide) (by unfold lengthOf;decide)
    12 11 8 (header a+8) (a.count+1) (by
      have reg92 : s92.reg 11 = addr (header a) := by simp (config := {decide := true}) only [s92, regPC, keep, putOther, putSelf, x11] <;> rfl
      change s92.reg 11 + addr 8 = _
      rw [reg92,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (by omega)
    (fun _ hq => ok.count positive hq) (by cases a.preset <;> decide) (decode92 _ _ H92.board)
  let s96 := {cpuAdvance s92 4 with mem := store64Mem s92.mem (addr (header a+8)) (addr (a.count+1))}
  have w : Write s88.mem (header a+8) (a.count+1) s96.mem := w92
  rw [mem] at w
  have a0 := startAdd ok positive w
  obtain ⟨u100,f96,H100⟩ := setReg (s := s96) H96 (by decide) (by unfold lengthOf;decide) (alu 13 10 13 .ADD)
    (by cases a.preset <;> decide) (decode96 _ _ H96.board) (retireAdd _ _ H96.agree H96.board _ _ _) rfl
    13 (addr (dst a)) (by decide) (by
      have lhs : s96.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s96, s92, regPC, keep, putOther, putSelf, x10] <;> rfl
      have rhs : s96.reg 13 = addr (offset a) := by simp (config := {decide := true}) only [s96, s92, regPC, keep, putOther, putSelf, x13] <;> rfl
      change cpuPut _ 13 (s96.reg 10 + s96.reg 13) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 13 (addr (dst a))
  obtain ⟨u104,f100,H104⟩ := read (s := s100) ha H100 (by decide) (by unfold lengthOf;decide)
    14 (src a + 8*0) 8 0 (by unfold Fits;unfold src;omega) (by unfold src;omega) (stateRAM ha (by unfold src;omega) (by unfold src;omega)) (fun _ hq => .inl (by unfold Within at *;unfold src at *;omega))
    15 (by decide) 8 (by
      have reg100 : s100.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s100, s96, s92, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s100.reg 14 + addr 8 = _
      rw [reg100,← BitVec.ofNat_add] <;> unfold src;first | rfl | (congr 1;omega))
    (by decide) (by cases a.preset <;> decide) (decode100 _ _ H100.board)
  let s104 := cpuPut (cpuAdvance s100 4) 15 (addr (u64At s100.mem (src a + 8*0)))
  obtain ⟨u108,f104,H108,w104⟩ := write (s := s104) ha H104 (by decide) (by unfold lengthOf;decide)
    15 13 0 (dst a + 8*0) (u64At s100.mem (src a + 8*0)) (by
      have reg104 : s104.reg 13 = addr (dst a) := by simp (config := {decide := true}) only [s104, s100, s96, s92, regPC, keep, putOther, putSelf, x13] <;> rfl
      change s104.reg 13 + addr 0 = _
      rw [reg104,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (SettleBuilderPayment.u64At_lt ..)
    (fun _ hq => ok.data positive (i := 0) (by decide) hq) (by cases a.preset <;> decide) (decode104 _ _ H104.board)
  let s108 := {cpuAdvance s104 4 with mem := store64Mem s104.mem (addr (dst a + 8*0)) (addr (u64At s100.mem (src a + 8*0)))}
  have a1 : Added m a 1 s108.mem := a0.next he ok positive (by decide) w104
  obtain ⟨u112,f108,H112⟩ := read (s := s108) ha H108 (by decide) (by unfold lengthOf;decide)
    14 (src a + 8*1) 8 0 (by unfold Fits;unfold src;omega) (by unfold src;omega) (stateRAM ha (by unfold src;omega) (by unfold src;omega)) (fun _ hq => .inl (by unfold Within at *;unfold src at *;omega))
    15 (by decide) 16 (by
      have reg108 : s108.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s108, s104, s100, s96, s92, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s108.reg 14 + addr 16 = _
      rw [reg108,← BitVec.ofNat_add] <;> unfold src;first | rfl | (congr 1;omega))
    (by decide) (by cases a.preset <;> decide) (decode108 _ _ H108.board)
  let s112 := cpuPut (cpuAdvance s108 4) 15 (addr (u64At s108.mem (src a + 8*1)))
  obtain ⟨u116,f112,H116,w112⟩ := write (s := s112) ha H112 (by decide) (by unfold lengthOf;decide)
    15 13 8 (dst a + 8*1) (u64At s108.mem (src a + 8*1)) (by
      have reg112 : s112.reg 13 = addr (dst a) := by simp (config := {decide := true}) only [s112, s108, s104, s100, s96, s92, regPC, keep, putOther, putSelf, x13] <;> rfl
      change s112.reg 13 + addr 8 = _
      rw [reg112,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (SettleBuilderPayment.u64At_lt ..)
    (fun _ hq => ok.data positive (i := 1) (by decide) hq) (by cases a.preset <;> decide) (decode112 _ _ H112.board)
  let s116 := {cpuAdvance s112 4 with mem := store64Mem s112.mem (addr (dst a + 8*1)) (addr (u64At s108.mem (src a + 8*1)))}
  have a2 : Added m a 2 s116.mem := a1.next he ok positive (by decide) w112
  obtain ⟨u120,f116,H120⟩ := read (s := s116) ha H116 (by decide) (by unfold lengthOf;decide)
    14 (src a + 8*2) 8 0 (by unfold Fits;unfold src;omega) (by unfold src;omega) (stateRAM ha (by unfold src;omega) (by unfold src;omega)) (fun _ hq => .inl (by unfold Within at *;unfold src at *;omega))
    15 (by decide) 24 (by
      have reg116 : s116.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, s92, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s116.reg 14 + addr 24 = _
      rw [reg116,← BitVec.ofNat_add] <;> unfold src;first | rfl | (congr 1;omega))
    (by decide) (by cases a.preset <;> decide) (decode116 _ _ H116.board)
  let s120 := cpuPut (cpuAdvance s116 4) 15 (addr (u64At s116.mem (src a + 8*2)))
  obtain ⟨u124,f120,H124,w120⟩ := write (s := s120) ha H120 (by decide) (by unfold lengthOf;decide)
    15 13 16 (dst a + 8*2) (u64At s116.mem (src a + 8*2)) (by
      have reg120 : s120.reg 13 = addr (dst a) := by simp (config := {decide := true}) only [s120, s116, s112, s108, s104, s100, s96, s92, regPC, keep, putOther, putSelf, x13] <;> rfl
      change s120.reg 13 + addr 16 = _
      rw [reg120,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (SettleBuilderPayment.u64At_lt ..)
    (fun _ hq => ok.data positive (i := 2) (by decide) hq) (by cases a.preset <;> decide) (decode120 _ _ H120.board)
  let s124 := {cpuAdvance s120 4 with mem := store64Mem s120.mem (addr (dst a + 8*2)) (addr (u64At s116.mem (src a + 8*2)))}
  have a3 : Added m a 3 s124.mem := a2.next he ok positive (by decide) w120
  obtain ⟨u128,f124,H128⟩ := read (s := s124) ha H124 (by decide) (by unfold lengthOf;decide)
    14 (src a + 8*3) 8 0 (by unfold Fits;unfold src;omega) (by unfold src;omega) (stateRAM ha (by unfold src;omega) (by unfold src;omega)) (fun _ hq => .inl (by unfold Within at *;unfold src at *;omega))
    15 (by decide) 32 (by
      have reg124 : s124.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s124, s120, s116, s112, s108, s104, s100, s96, s92, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s124.reg 14 + addr 32 = _
      rw [reg124,← BitVec.ofNat_add] <;> unfold src;first | rfl | (congr 1;omega))
    (by decide) (by cases a.preset <;> decide) (decode124 _ _ H124.board)
  let s128 := cpuPut (cpuAdvance s124 4) 15 (addr (u64At s124.mem (src a + 8*3)))
  obtain ⟨u132,f128,H132,w128⟩ := write (s := s128) ha H128 (by decide) (by unfold lengthOf;decide)
    15 13 24 (dst a + 8*3) (u64At s124.mem (src a + 8*3)) (by
      have reg128 : s128.reg 13 = addr (dst a) := by simp (config := {decide := true}) only [s128, s124, s120, s116, s112, s108, s104, s100, s96, s92, regPC, keep, putOther, putSelf, x13] <;> rfl
      change s128.reg 13 + addr 24 = _
      rw [reg128,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (SettleBuilderPayment.u64At_lt ..)
    (fun _ hq => ok.data positive (i := 3) (by decide) hq) (by cases a.preset <;> decide) (decode128 _ _ H128.board)
  let s132 := {cpuAdvance s128 4 with mem := store64Mem s128.mem (addr (dst a + 8*3)) (addr (u64At s124.mem (src a + 8*3)))}
  have a4 : Added m a 4 s132.mem := a3.next he ok positive (by decide) w128
  obtain ⟨u136,f132,H136⟩ := read (s := s132) ha H132 (by decide) (by unfold lengthOf;decide)
    14 (src a + 8*4) 8 0 (by unfold Fits;unfold src;omega) (by unfold src;omega) (stateRAM ha (by unfold src;omega) (by unfold src;omega)) (fun _ hq => .inl (by unfold Within at *;unfold src at *;omega))
    15 (by decide) 40 (by
      have reg132 : s132.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s132, s128, s124, s120, s116, s112, s108, s104, s100, s96, s92, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s132.reg 14 + addr 40 = _
      rw [reg132,← BitVec.ofNat_add] <;> unfold src;first | rfl | (congr 1;omega))
    (by decide) (by cases a.preset <;> decide) (decode132 _ _ H132.board)
  let s136 := cpuPut (cpuAdvance s132 4) 15 (addr (u64At s132.mem (src a + 8*4)))
  obtain ⟨u140,f136,H140,w136⟩ := write (s := s136) ha H136 (by decide) (by unfold lengthOf;decide)
    15 13 32 (dst a + 8*4) (u64At s132.mem (src a + 8*4)) (by
      have reg136 : s136.reg 13 = addr (dst a) := by simp (config := {decide := true}) only [s136, s132, s128, s124, s120, s116, s112, s108, s104, s100, s96, s92, regPC, keep, putOther, putSelf, x13] <;> rfl
      change s136.reg 13 + addr 32 = _
      rw [reg136,← BitVec.ofNat_add] <;> rfl) (rfl)
    (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (SettleBuilderPayment.u64At_lt ..)
    (fun _ hq => ok.data positive (i := 4) (by decide) hq) (by cases a.preset <;> decide) (decode136 _ _ H136.board)
  let s140 := {cpuAdvance s136 4 with mem := store64Mem s136.mem (addr (dst a + 8*4)) (addr (u64At s132.mem (src a + 8*4)))}
  have a5 : Added m a 5 s140.mem := a4.next he ok positive (by decide) w136
  have rest := clear ha he _ H140 (by simp (config := {decide := true}) only [s140, s136, s132, s128, s124, s120, s116, s112, s108, s104, s100, s96, s92, regPC, keep, putOther, putSelf, x14] <;> rfl) ok a5.ready
  exact f88.pre (f92.pre (f96.pre (f100.pre (f104.pre (f108.pre (f112.pre (f116.pre (f120.pre (f124.pre (f128.pre (f132.pre (f136.pre (rest)))))))))))))
def sizeLog (e : Env) (a : Args) := quiet e 64 :: quiet e 68 :: quiet e 72 :: readLog e 76 (header a+16) :: quiet e 80 :: quiet e 84 ::
  (if room a < 40 then missLog e else addLog e a)

private theorem checkSize (ha : admitted e m a) (he : Entry m a)
    (s64 : CPU) (H64 : Ready e a.preset 64 u s64)
    (x10 : s64.reg 10 = addr (a.state))
    (x11 : s64.reg 11 = addr (header a))
    (x12 : s64.reg 12 = addr (a.count))
    (x13 : s64.reg 13 = addr (a.start))
    (x14 : s64.reg 14 = addr (payment a))
    (mem : s64.mem = m) (valid : a.pos < limit a.preset) (positive : a.amount ≠ 0) :
    Runs e m a u s64 (sizeLog e a) := by
  have b := he.bounds
  have headAlign : header a % 8 = 0 := by have := he.stateAligned;have := layout a.preset;unfold header;omega
  obtain ⟨u68,f64,H68⟩ := setReg (s := s64) H64 (by decide) (by unfold lengthOf;decide) (addi 17 0 40)
    (by cases a.preset <;> decide) (decode64 _ _ H64.board) (retireAddi _ _ H64.agree H64.board _ _ _) rfl
    17 (addr 40) (by decide) (rfl)
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 17 (addr 40)
  obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide) (by unfold lengthOf;decide) (product 15 12 17)
    (by cases a.preset <;> decide) (decode68 _ _ H68.board) (retireProduct _ _ H68.agree H68.board _ _ _) rfl
    15 (addr (a.count*40)) (by decide) (by
      change cpuPut _ 15 (mult_to_bits_half (l := 64) .Signed .Signed (s68.reg 12) (s68.reg 17) .Low) = _
      have lhs : s68.reg 12 = addr (a.count) := by simp (config := {decide := true}) only [s68, regPC, keep, putOther, putSelf, x12] <;> rfl
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,lhs,
        show s68.reg 17 = addr 40 from rfl,← BitVec.ofNat_mul])
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 15 (addr (a.count*40))
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold lengthOf;decide) (alu 13 13 15 .ADD)
    (by cases a.preset <;> decide) (decode72 _ _ H72.board) (retireAdd _ _ H72.agree H72.board _ _ _) rfl
    13 (addr (offset a)) (by decide) (by
      have lhs : s72.reg 13 = addr (a.start) := by simp (config := {decide := true}) only [s72, s68, regPC, keep, putOther, putSelf, x13] <;> rfl
      have rhs : s72.reg 15 = addr (a.count*40) := by simp (config := {decide := true}) only [s72, s68, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 13 (s72.reg 13 + s72.reg 15) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 13 (addr (offset a))
  obtain ⟨u80,f76,H80⟩ := read (s := s76) ha H76 (by decide) (by unfold lengthOf;decide)
    11 (header a+16) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    16 (by decide) 16 (by
      have reg76 : s76.reg 11 = addr (header a) := by simp (config := {decide := true}) only [s76, s72, s68, regPC, keep, putOther, putSelf, x11] <;> rfl
      change s76.reg 11 + addr 16 = _
      rw [reg76,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases a.preset <;> decide) (decode76 _ _ H76.board)
  have val76 : u64At s76.mem (header a+16) = a.stop := by change u64At s64.mem _ = _;rw [mem];exact he.stopEq
  rw [show u64At s76.mem ((header a+16)+0) = a.stop from val76] at f76 H80
  let s80 := cpuPut (cpuAdvance s76 4) 16 (addr (a.stop))
  obtain ⟨u84,f80,H84⟩ := setReg (s := s80) H80 (by decide) (by unfold lengthOf;decide) (alu 16 16 13 .SUB)
    (by cases a.preset <;> decide) (decode80 _ _ H80.board) (retireSub _ _ H80.agree H80.board _ _ _) rfl
    16 (addr (room a)) (by decide) (by
      have lhs : s80.reg 16 = addr (a.stop) := by simp (config := {decide := true}) only [s80, s76, s72, s68, regPC, keep, putOther, putSelf] <;> rfl
      have rhs : s80.reg 13 = addr (offset a) := by simp (config := {decide := true}) only [s80, s76, s72, s68, regPC, keep, putOther, putSelf, x13] <;> rfl
      change cpuPut _ 16 (s80.reg 16 - s80.reg 13) = _
      rw [lhs,rhs,he.roomEq] <;> rfl)
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 16 (addr (room a))
  have rm : room a < 2^64 := by unfold room;omega
  have taken : s84.pc + (100#13).signExtend 64 = pcAt e 184 := by
    rw [show s84.pc = pcAt e 84 from H84.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s84 (br 16 17 100 .BLTU) = {s84 with pc := pcAt e (if room a < 40 then 184 else 88)} := by
    have lhs : s84.reg 16 = addr (room a) := by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, regPC, keep, putOther, putSelf] <;> rfl
    have rhs : s84.reg 17 = addr (40) := by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide ((s84.reg 16).toNat < (s84.reg 17).toNat) then {s84 with pc := s84.pc + (100#13).signExtend 64} else cpuAdvance s84 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,BitVec.toNat_ofNat,Nat.mod_eq_of_lt rm,Nat.mod_eq_of_lt (by decide : 40 < 2^64)]
    split
    · rfl
    · exact congrArg (fun p => {s84 with pc := p}) (advanceAt (s := s84) H84.pc 4)
  obtain ⟨u88,f84,H88⟩ := branch (s := s84) H84 (by decide) (by unfold lengthOf;decide) (br 16 17 100 .BLTU)
    (by cases a.preset <;> decide) (decode84 _ _ H84.board)
    (retireBltu _ s84 H84.agree H84.board 16 17 100 (by
      change Sail.BitVec.access (s84.pc + (100#13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H84.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if room a < 40 then 184 else 88) = pc84 at f84 H88
  let s88 := {s84 with pc := pc84}
  change Ready e a.preset (if room a < 40 then 184 else 88) u88 s88 at H88
  have rest : Runs e m a u88 s88 (if room a < 40 then missLog e else addLog e a) := by
    by_cases bad : room a < 40
    · rw [ite_eq_left bad] at H88 ⊢
      have no : ¬Good a := fun h => (Nat.not_le_of_lt bad) (h.fits valid positive)
      exact finish ha H88 (status := 1) (by decide) (failure he 1 no (by rw [ite_eq_left valid]) mem) (by decide) (by unfold lengthOf;decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (imm := 1) rfl (decode184 _ _ H88.board) (decode188 _)
    · rw [ite_eq_right bad] at H88 ⊢
      apply append ha he _ H88
      · exact by simp (config := {decide := true}) only [s88, s84, s80, s76, s72, s68, regPC, keep, putOther, putSelf, x10] <;> rfl
      · exact by simp (config := {decide := true}) only [s88, s84, s80, s76, s72, s68, regPC, keep, putOther, putSelf, x11] <;> rfl
      · exact by simp (config := {decide := true}) only [s88, s84, s80, s76, s72, s68, regPC, keep, putOther, putSelf, x12] <;> rfl
      · exact by simp (config := {decide := true}) only [s88, s84, s80, s76, s72, s68, regPC, keep, putOther, putSelf, x13] <;> rfl
      · exact by simp (config := {decide := true}) only [s88, s84, s80, s76, s72, s68, regPC, keep, putOther, putSelf, x14] <;> rfl
      · rw [show s88.mem = s84.mem from rfl, show s84.mem = s80.mem from rfl, show s80.mem = s76.mem from rfl, show s76.mem = s72.mem from rfl, show s72.mem = s68.mem from rfl, show s68.mem = s64.mem from rfl,mem]
      · exact ⟨valid,fun _ _ => by omega⟩
      · exact positive
  exact f64.pre (f68.pre (f72.pre (f76.pre (f80.pre (f84.pre (rest))))))

private theorem space (ha : admitted e m a) (he : Entry m a)
    (s44 : CPU) (H44 : Ready e a.preset 44 u s44)
    (x10 : s44.reg 10 = addr (a.state))
    (x14 : s44.reg 14 = addr (payment a))
    (mem : s44.mem = m) (valid : a.pos < limit a.preset) (positive : a.amount ≠ 0) :
    Runs e m a u s44 (checkLog e a) := by
  have b := he.bounds
  have headAlign : header a % 8 = 0 := by have := he.stateAligned;have := layout a.preset;unfold header;omega
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by unfold lengthOf;decide) (high 11 (queue a.preset))
    (by cases a.preset <;> decide) (decode44 _ _ H44.board) (retireHigh _ _ _ _ H44.agree H44.board) rfl
    11 ((upper (queue a.preset) +++ 0#12).signExtend 64) (by decide) rfl
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 11 ((upper (queue a.preset) +++ 0#12).signExtend 64)
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;decide) (addi 11 11 (lower (queue a.preset)))
    (by cases a.preset <;> decide) (decode48 _ _ H48.board) (retireAddi _ _ H48.agree H48.board _ _ _) rfl
    11 (addr (queue a.preset)) (by decide) (by
      change cpuPut _ 11 (s48.reg 11 + (lower (queue a.preset)).signExtend 64) = _
      rw [show s48.reg 11 = (upper (queue a.preset) +++ 0#12).signExtend 64 from rfl]
      exact congrArg (cpuPut (cpuAdvance s48 4) 11) (by cases a.preset <;> decide))
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 11 (addr (queue a.preset))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;decide) (alu 11 10 11 .ADD)
    (by cases a.preset <;> decide) (decode52 _ _ H52.board) (retireAdd _ _ H52.agree H52.board _ _ _) rfl
    11 (addr (header a)) (by decide) (by
      have lhs : s52.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s52, s48, regPC, keep, putOther, putSelf, x10] <;> rfl
      have rhs : s52.reg 11 = addr (queue a.preset) := by simp (config := {decide := true}) only [s52, s48, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 11 (s52.reg 10 + s52.reg 11) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 11 (addr (header a))
  obtain ⟨u60,f56,H60⟩ := read (s := s56) ha H56 (by decide) (by unfold lengthOf;decide)
    11 (header a+8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    12 (by decide) 8 (by
      have reg56 : s56.reg 11 = addr (header a) := by simp (config := {decide := true}) only [s56, s52, s48, regPC, keep, putOther, putSelf] <;> rfl
      change s56.reg 11 + addr 8 = _
      rw [reg56,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases a.preset <;> decide) (decode56 _ _ H56.board)
  have val56 : u64At s56.mem (header a+8) = a.count := by change u64At s44.mem _ = _;rw [mem];exact he.countEq
  rw [show u64At s56.mem ((header a+8)+0) = a.count from val56] at f56 H60
  let s60 := cpuPut (cpuAdvance s56 4) 12 (addr (a.count))
  obtain ⟨u64,f60,H64⟩ := read (s := s60) ha H60 (by decide) (by unfold lengthOf;decide)
    11 (header a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    13 (by decide) 0 (by
      have reg60 : s60.reg 11 = addr (header a) := by simp (config := {decide := true}) only [s60, s56, s52, s48, regPC, keep, putOther, putSelf] <;> rfl
      change s60.reg 11 + addr 0 = _
      rw [reg60,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases a.preset <;> decide) (decode60 _ _ H60.board)
  have val60 : u64At s60.mem (header a) = a.start := by change u64At s44.mem _ = _;rw [mem];exact he.startEq
  rw [show u64At s60.mem ((header a)+0) = a.start from val60] at f60 H64
  let s64 := cpuPut (cpuAdvance s60 4) 13 (addr (a.start))
  have rest := checkSize ha he _ H64 (by simp (config := {decide := true}) only [s64, s60, s56, s52, s48, regPC, keep, putOther, putSelf, x10] <;> rfl) (by simp (config := {decide := true}) only [s64, s60, s56, s52, s48, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s64, s60, s56, s52, s48, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s64, s60, s56, s52, s48, regPC, keep, putOther, putSelf] <;> rfl) (by simp (config := {decide := true}) only [s64, s60, s56, s52, s48, regPC, keep, putOther, putSelf, x14] <;> rfl) mem valid positive
  exact f44.pre (f48.pre (f52.pre (f56.pre (f60.pre (rest)))))

private theorem select (ha : admitted e m a) (he : Entry m a)
    (s12 : CPU) (H12 : Ready e a.preset 12 u s12)
    (x10 : s12.reg 10 = addr (a.state))
    (x12 : s12.reg 12 = addr (a.pos))
    (mem : s12.mem = m) (valid : a.pos < limit a.preset) :
    Runs e m a u s12 (validLog e a) := by
  have b := he.bounds
  have val := he.valid valid
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold lengthOf;decide) (addi 13 0 56)
    (by cases a.preset <;> decide) (decode12 _ _ H12.board) (retireAddi _ _ H12.agree H12.board _ _ _) rfl
    13 (addr 56) (by decide) (rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 13 (addr 56)
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold lengthOf;decide) (product 12 12 13)
    (by cases a.preset <;> decide) (decode16 _ _ H16.board) (retireProduct _ _ H16.agree H16.board _ _ _) rfl
    12 (addr (a.pos*56)) (by decide) (by
      change cpuPut _ 12 (mult_to_bits_half (l := 64) .Signed .Signed (s16.reg 12) (s16.reg 13) .Low) = _
      have lhs : s16.reg 12 = addr (a.pos) := by simp (config := {decide := true}) only [s16, regPC, keep, putOther, putSelf, x12] <;> rfl
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,lhs,
        show s16.reg 13 = addr 56 from rfl,← BitVec.ofNat_mul])
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 12 (addr (a.pos*56))
  obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by decide) (by unfold lengthOf;decide) (high 14 (payments a.preset))
    (by cases a.preset <;> decide) (decode20 _ _ H20.board) (retireHigh _ _ _ _ H20.agree H20.board) rfl
    14 ((upper (payments a.preset) +++ 0#12).signExtend 64) (by decide) rfl
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 14 ((upper (payments a.preset) +++ 0#12).signExtend 64)
  obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold lengthOf;decide) (addi 14 14 (lower (payments a.preset)))
    (by cases a.preset <;> decide) (decode24 _ _ H24.board) (retireAddi _ _ H24.agree H24.board _ _ _) rfl
    14 (addr (payments a.preset)) (by decide) (by
      change cpuPut _ 14 (s24.reg 14 + (lower (payments a.preset)).signExtend 64) = _
      rw [show s24.reg 14 = (upper (payments a.preset) +++ 0#12).signExtend 64 from rfl]
      exact congrArg (cpuPut (cpuAdvance s24 4) 14) (by cases a.preset <;> decide))
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 14 (addr (payments a.preset))
  obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold lengthOf;decide) (alu 14 10 14 .ADD)
    (by cases a.preset <;> decide) (decode28 _ _ H28.board) (retireAdd _ _ H28.agree H28.board _ _ _) rfl
    14 (addr (base a)) (by decide) (by
      have lhs : s28.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s28, s24, s20, s16, regPC, keep, putOther, putSelf, x10] <;> rfl
      have rhs : s28.reg 14 = addr (payments a.preset) := by simp (config := {decide := true}) only [s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 14 (s28.reg 10 + s28.reg 14) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 14 (addr (base a))
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;decide) (alu 14 14 12 .ADD)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireAdd _ _ H32.agree H32.board _ _ _) rfl
    14 (addr (payment a)) (by decide) (by
      have lhs : s32.reg 14 = addr (base a) := by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl
      have rhs : s32.reg 12 = addr (a.pos*56) := by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf, x12] <;> rfl
      change cpuPut _ 14 (s32.reg 14 + s32.reg 12) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 14 (addr (payment a))
  obtain ⟨u40,f36,H40⟩ := read (s := s36) ha H36 (by decide) (by unfold lengthOf;decide)
    14 (payment a+32) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega)) (fun _ hq => .inl (by unfold Within at *;omega))
    15 (by decide) 32 (by
      have reg36 : s36.reg 14 = addr (payment a) := by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl
      change s36.reg 14 + addr 32 = _
      rw [reg36,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases a.preset <;> decide) (decode36 _ _ H36.board)
  have val36 : u64At s36.mem (payment a+32) = a.amount := by change u64At s12.mem _ = _;rw [mem];exact he.amountEq valid
  rw [show u64At s36.mem ((payment a+32)+0) = a.amount from val36] at f36 H40
  let s40 := cpuPut (cpuAdvance s36 4) 15 (addr (a.amount))
  have taken : s40.pc + (100#13).signExtend 64 = pcAt e 140 := by
    rw [show s40.pc = pcAt e 40 from H40.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s40 (br 15 0 100 .BEQ) = {s40 with pc := pcAt e (if a.amount = 0 then 140 else 44)} := by
    have lhs : s40.reg 15 = addr (a.amount) := by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl
    have rhs : s40.reg 0 = addr (0) := by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide (s40.reg 15 = s40.reg 0) then {s40 with pc := s40.pc + (100#13).signExtend 64} else cpuAdvance s40 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,natEq _ 0 val.2.2.2 (by decide)]
    split
    · rfl
    · exact congrArg (fun p => {s40 with pc := p}) (advanceAt (s := s40) H40.pc 4)
  obtain ⟨u44,f40,H44⟩ := branch (s := s40) H40 (by decide) (by unfold lengthOf;decide) (br 15 0 100 .BEQ)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board)
    (NodeStreamList.retireBeq _ s40 H40.agree H40.board 15 0 100 (by decide) (H40.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if a.amount = 0 then 140 else 44) = pc40 at f40 H44
  let s44 := {s40 with pc := pc40}
  change Ready e a.preset (if a.amount = 0 then 140 else 44) u44 s44 at H44
  have rest : Runs e m a u44 s44 (if a.amount = 0 then clearLog e a else checkLog e a) := by
    by_cases zero : a.amount = 0
    · rw [ite_eq_left zero] at H44 ⊢
      apply clear ha he _ H44 (by simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl) ⟨valid,fun _ nz => (nz zero).elim⟩
      change Clearing m a 0 s12.mem;rw [mem];exact noBid zero
    · rw [ite_eq_right zero] at H44 ⊢
      exact space ha he _ H44 (by simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf, x10] <;> rfl) (by simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, regPC, keep, putOther, putSelf] <;> rfl) mem valid zero
  exact f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (f32.pre (f36.pre (f40.pre (rest))))))))

private theorem startBody (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e a.preset 0 u s0)
    (x10 : s0.reg 10 = addr (a.state))
    (x11 : s0.reg 11 = addr (a.index))
    (mem : s0.mem = m) :
    Runs e m a u s0 (footprint e m a) := by
  obtain ⟨u4,f0,H4⟩ := read (s := s0) ha H0 (by decide) (by unfold lengthOf;decide)
    11 (a.index) 8 0 he.indexFit he.indexAligned ha.2.2.2 (fun _ hq => .inr hq)
    12 (by decide) 0 (by
      have reg0 : s0.reg 11 = addr (a.index) := x11
      change s0.reg 11 + addr 0 = _
      rw [reg0,← BitVec.ofNat_add] <;> first | rfl | (congr 1;omega))
    (by decide) (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  have val0 : u64At s0.mem (a.index) = a.pos := by change u64At s0.mem _ = _;rw [mem];exact he.indexEq
  rw [show u64At s0.mem ((a.index)+0) = a.pos from val0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 12 (addr (a.pos))
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;decide) (addi 13 0 (lower (limit a.preset)))
    (by cases a.preset <;> decide) (decode4 _ _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    13 (addr (limit a.preset)) (by decide) (by
      change cpuPut _ 13 ((0 : Addr) + (lower (limit a.preset)).signExtend 64) = _
      exact congrArg (cpuPut (cpuAdvance s4 4) 13) (by cases a.preset <;> decide))
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 13 (addr (limit a.preset))
  have pm := he.bounds.2.1
  have lm := (layout a.preset).2.2.2.2
  have taken : s8.pc + (168#13).signExtend 64 = pcAt e 176 := by
    rw [show s8.pc = pcAt e 8 from H8.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s8 (br 12 13 168 .BGEU) = {s8 with pc := pcAt e (if limit a.preset ≤ a.pos then 176 else 12)} := by
    have lhs : s8.reg 12 = addr (a.pos) := by simp (config := {decide := true}) only [s8, s4, regPC, keep, putOther, putSelf] <;> rfl
    have rhs : s8.reg 13 = addr (limit a.preset) := by simp (config := {decide := true}) only [s8, s4, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide ((s8.reg 13).toNat ≤ (s8.reg 12).toNat) then {s8 with pc := s8.pc + (168#13).signExtend 64} else cpuAdvance s8 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pm,Nat.mod_eq_of_lt lm]
    split
    · rfl
    · exact congrArg (fun p => {s8 with pc := p}) (advanceAt (s := s8) H8.pc 4)
  obtain ⟨u12,f8,H12⟩ := branch (s := s8) H8 (by decide) (by unfold lengthOf;decide) (br 12 13 168 .BGEU)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board)
    (retireBgeu _ s8 H8.agree H8.board 12 13 168 (by decide) (H8.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if limit a.preset ≤ a.pos then 176 else 12) = pc8 at f8 H12
  let s12 := {s8 with pc := pc8}
  change Ready e a.preset (if limit a.preset ≤ a.pos then 176 else 12) u12 s12 at H12
  have rest : Runs e m a u12 s12 (if limit a.preset ≤ a.pos then [quiet e 176,quiet e 180] else validLog e a) := by
    by_cases bad : limit a.preset ≤ a.pos
    · rw [ite_eq_left bad] at H12 ⊢
      have no : ¬Good a := fun h => (Nat.not_lt_of_le bad) h.valid
      exact finish ha H12 (status := 70) (by decide) (failure he 70 no (by rw [ite_eq_right (Nat.not_lt_of_le bad)]) mem) (by decide) (by unfold lengthOf;decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) (imm := 70) rfl (decode176 _ _ H12.board) (decode180 _)
    · rw [ite_eq_right bad] at H12 ⊢
      exact select ha he _ H12 (by simp (config := {decide := true}) only [s12, s8, s4, regPC, keep, putOther, putSelf, x10] <;> rfl) (by simp (config := {decide := true}) only [s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl) mem (by omega)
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

  have H0 : Ready e a.preset 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.state := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.index := h.argRegs 1 (by simp [argsList])
  have run := startBody ha he s0 H0 arg0 arg1 mem
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_settle_builder_payment
