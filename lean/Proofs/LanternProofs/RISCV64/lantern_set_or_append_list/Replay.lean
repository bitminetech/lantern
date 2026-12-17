import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_set_or_append_list.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_set_or_append_list

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SetOrAppendList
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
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

private structure Ready (e : Env) (p : Bool) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Bool}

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 12 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 12 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17)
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

private theorem read (ha : admitted e m a) (h : Ready e (capped a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (capped a))
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 12 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17)
    (wide : isRVC (half (capped a) k) = false) (dec : Dec32 (capped a) u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (capped a) (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e (capped a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (capped a))
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half (capped a) k) = false) (dec : Dec32 (capped a) u k (publish src base off)) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e k p) ∧ Ready e (capped a) (k+4) v dest ∧ Write s.mem p val post := by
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
  have code : Placed (capped a) e.canRead e.base post := by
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

private theorem predecessor (n : Nat) : addr (8*(n+1)) - 8 = addr (8*n) := by
  unfold addr
  rw [Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel ..

private theorem nz {n : Nat} (h : n < 2^64) : addr n ≠ 0 ↔ n ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,show (0 : Addr).toNat = 0 from rfl]

def loopLog (e : Env) (a : Args) (j : Nat) : Nat → List Event
  | 0 => [quiet e 112,quiet e 116]
  | n+1 => readLog e 88 (a.value+j) :: writeLog e 92 (dst a+j) ::
    quiet e 96 :: quiet e 100 :: quiet e 104 :: quiet e 108 :: loopLog e a (j+8) n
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
private theorem copyLoop (ha : admitted e m a) (he : Entry m a) (hit : sufficient a)
    (n j : Nat) (lim : j+8*(n+1) = a.stride)
    (s88 : CPU) (H88 : Ready e (capped a) 88 u s88)
    (pref : Filled m a j s88.mem)
    (src : s88.reg 13 = addr (a.value+j))
    (dstReg : s88.reg 15 = addr (dst a+j))
    (cnt : s88.reg 17 = addr (8*(n+1))) :
    Runs e m a u s88 (loopLog e a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j u s88 with
  | ind n ih =>
  rw [loopLog]
  have bounds := he.bounds
  have cap := he.enough hit
  have limit := he.dstFit hit
  have width : a.stride < 2^64 := by rw [← he.strideEq];exact SetOrAppendList.u64At_lt ..
  have al : (a.value+j)%8 = 0 ∧ (dst a+j)%8 = 0 := by
    have := he.valueAligned
    have := he.dstAligned (by omega)
    have sh := he.shape
    omega
  obtain ⟨u88,step88,H92⟩ := read (s := s88) ha H88 (by decide) (by cases capped a <;> decide)
    13 a.value a.stride j he.valueFit al.1 ha.2.2.2.2.2 (fun _ q => .inr (.inr (.inr q))) 5 (by omega) 0
    (by change s88.reg 13 + 0#64 = _;rw [src,BitVec.add_zero])
    (by decide) (by cases capped a <;> decide) (decode88 _ _ H88.board)
  let s92 := cpuPut (cpuAdvance s88 4) 5 (addr (u64At s88.mem (a.value+j)))
  obtain ⟨u92,step92,H96,w92⟩ := write (s := s92) ha H92 (by decide) (by cases capped a <;> decide)
    5 15 (0) (dst a+j) (u64At s88.mem (a.value+j)) (by change s92.reg 15 + 0#64 = _;simp (config := {decide := true}) only [s92, putOther, putSelf, regPC, dstReg, BitVec.add_zero] <;> rfl) (rfl) (by unfold Fits at *;omega)
    (al.2) (stateRAM ha (by unfold dst;omega) (by unfold dst;omega)) (SetOrAppendList.u64At_lt ..)
    (fun _ q => offsetWrite hit (by omega) q) (by cases (capped a) <;> decide) (decode92 _ _ H92.board)
  let s96 := {cpuAdvance s92 4 with mem := store64Mem s92.mem (addr (dst a+j)) (addr (u64At s88.mem (a.value+j)))}
  have next := pref.word he hit (by omega) (w92.1.2.trans (pref.sourceWord he (by omega))) w92.2
  obtain ⟨u96,step96,H100⟩ := setReg (s := s96) H96 (by decide) (by cases capped a <;> decide) (addi 13 13 8)
    (by cases (capped a) <;> decide) (decode96 _ _ H96.board) (retireAddi _ _ H96.agree H96.board _ _ _) rfl
    13 (addr (a.value+j+8)) (by decide) (by
      have h : s96.reg 13 = addr (a.value+j) := by simp (config := {decide := true}) only [s96, s92, putOther, putSelf, regPC, keep, src] <;> rfl
      change cpuPut _ 13 (s96.reg 13 + addr 8) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 13 (addr (a.value+j+8))
  obtain ⟨u100,step100,H104⟩ := setReg (s := s100) H100 (by decide) (by cases capped a <;> decide) (addi 15 15 8)
    (by cases (capped a) <;> decide) (decode100 _ _ H100.board) (retireAddi _ _ H100.agree H100.board _ _ _) rfl
    15 (addr (dst a+j+8)) (by decide) (by
      have h : s100.reg 15 = addr (dst a+j) := by simp (config := {decide := true}) only [s100, s96, s92, putOther, putSelf, regPC, keep, dstReg] <;> rfl
      change cpuPut _ 15 (s100.reg 15 + addr 8) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 15 (addr (dst a+j+8))
  obtain ⟨u104,step104,H108⟩ := setReg (s := s104) H104 (by decide) (by cases capped a <;> decide) (addi 17 17 (-8))
    (by cases (capped a) <;> decide) (decode104 _ _ H104.board) (retireAddi _ _ H104.agree H104.board _ _ _) rfl
    17 (addr (8*n)) (by decide) (by change cpuPut _ 17 (s104.reg 17 + (-8 : Addr)) = _;rw [← predecessor n,BitVec.sub_eq_add_neg];simp (config := {decide := true}) only [s104, s100, s96, s92, putOther, putSelf, regPC, cnt, keep] <;> rfl)
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 17 (addr (8*n))
  have flag108 : s108.reg 17 ≠ s108.reg 0 ↔ addr (8*n) ≠ 0 := by
    simp (config := {decide := true}) only [s108, putOther, putSelf, regPC, CPU.reg] <;> rfl
  have taken108 : s108.pc + (8172#13).signExtend 64 = pcAt e 88 := by
    rw [show s108.pc = pcAt e 108 from H108.pc,pcAt,BitVec.add_assoc];rfl
  have cpu108 : cpuStep s108 (br 17 0 8172 .BNE) = {s108 with pc := pcAt e (if addr (8*n) ≠ 0 then 88 else 112)} := by
    change (if decide (s108.reg 17 ≠ s108.reg 0) then {s108 with pc := s108.pc + (8172#13).signExtend 64} else cpuAdvance s108 4) = _
    simp only [decide_eq_true_eq,flag108,taken108]
    split
    · rfl
    · exact congrArg (fun p => {s108 with pc := p}) (advanceAt (s := s108) H108.pc 4)
  obtain ⟨u108,step108,H112⟩ := branch (s := s108) H108 (by decide) (by cases capped a <;> decide) (br 17 0 8172 .BNE)
    (by cases (capped a) <;> decide) (decode108 _ _ H108.board)
    (retireBne _ s108 H108.agree H108.board 17 0 8172 (by decide) (H108.even (by decide) (by cases capped a <;> decide))) rfl _ cpu108 rfl
  generalize pcAt e (if addr (8*n) ≠ 0 then 88 else 112) = pc108 at step108 H112
  let s112 := {s108 with pc := pc108}
  change Ready e (capped a) (if addr (8*n) ≠ 0 then 88 else 112) u108 s112 at H112
  have rest : Runs e m a u108 s112 (loopLog e a (j+8) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)] at H112
      rw [loopLog]
      have eq : j+8 = a.stride := by omega
      rw [eq] at next
      exact finish ha H112 (status := 0) (by decide) (next.finish hit)
        (by decide) (by unfold lengthOf;decide) (by cases capped a <;> decide) (by cases capped a <;> decide)
        (imm := 0) rfl (decode112 _ _ H112.board) (decode116 _)
    | succ k =>
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))] at H112
      apply ih k (by omega) (j+8) (by omega) s112 H112 next
      · simp (config := {decide := true}) only [s112, s108, s104, s100, s96, s92, putOther, putSelf, regPC, keep, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s112, s108, s104, s100, s96, s92, putOther, putSelf, regPC, keep, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s112, s108, s104, s100, s96, s92, putOther, putSelf, regPC, keep, cnt] <;> rfl
  exact step88.pre (step92.pre (step96.pre (step100.pre (step104.pre (step108.pre (rest))))))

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
private theorem addrIn {x n i : Nat} (fit : Fits x n) (h : i < n) :
    Within x n (addr (x + i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def byteLog (e : Env) (a : Args) :=
  [rb e 120 a.value,wb e 124 (dst a),quiet e 128,quiet e 132]

private theorem copyByte (ha : admitted e m a) (he : Entry m a) (hit : sufficient a)
    (byte : a.stride = 1) (s120 : CPU) (H120 : Ready e (capped a) 120 u s120)
    (pref : Filled m a 0 s120.mem) (src : s120.reg 13 = addr a.value)
    (dest : s120.reg 15 = addr (dst a)) :
    Runs e m a u s120 (byteLog e a) := by
  let u120 := u
  have loc120 : s120.reg 13 + (0 : BitVec 12).signExtend 64 = addr a.value := by
    rw [src];exact BitVec.add_zero _
  have perm120 : e.canRead (addr a.value) 1 = true :=
    ha.2.1.readPerm _ (.inr (.inr (.inr (addrIn he.valueFit (i := 0) (by omega)))))
  have win120 : RAMWindow (s120.reg 13 + (0 : BitVec 12).signExtend 64) 1 :=
    loc120.symm ▸ ha.1.readableRAM _ perm120
  have allowed120 : canReadSpan e.canRead (s120.reg 13 + (0 : BitVec 12).signExtend 64) 1 = true := by
    rw [loc120];simp [canReadSpan,perm120]
  have run120 := execute_LOAD1_RAM (setNextPC u120 (cpuAdvance s120 4).pc) s120 13 5 0 true
    (H120.board.of_system (SystemRegistersAgree.setNextPC u120 _)) (H120.agree.regs.next _)
    (H120.agree.ram.of_mem_eq rfl) win120 allowed120
  obtain ⟨v120,rt120,bd120,ag120,sys120⟩ := AppSpace.retireGpr H120.agree H120.board 4 octet 5 _ run120
  have rd120 : Retired e.canRead u120 s120 4 octet := ⟨v120,rt120,bd120,ag120,sys120⟩
  let s124 := cpuPut (cpuAdvance s120 4) 5 ((s120.mem (addr (a.value))).zeroExtend 64)
  obtain ⟨u124,f120,H124⟩ := setReg (s := s120) H120 (by decide) (by unfold lengthOf;decide) octet
    (by cases capped a <;> decide) (decode120 _ _ H120.board) rd120 rfl 5
    ((s120.mem (addr (a.value))).zeroExtend 64) (by decide) (by
      change cpuPut _ 5 ((s120.mem (s120.reg 13 + (0 : BitVec 12).signExtend 64)).zeroExtend 64) = _
      rw [loc120])
    (ev := rb e 120 (a.value)) (Event.mk.injEq .. |>.mpr
      ⟨H120.pc,H120.sp,congrArg (fun x => [DataAccess.mk false x 1]) loc120,rfl⟩)
  have hw : Writable a (addr (dst a)) := ⟨hit,.inr (addrIn (he.dstFit hit) (i := 0) (by omega))⟩
  have perm : e.canRead (addr (dst a)) 1 = true :=
    ha.2.1.readPerm _ (.inl (he.written hw))
  have loc : s124.reg 15 + (0 : BitVec 12).signExtend 64 = addr (dst a) := by
    have e15 : s124.reg 15 = addr (dst a) := (putOther _ _ _ _ _ (by decide)).trans dest
    rw [e15];exact BitVec.add_zero _
  have ram : RAMWindow (s124.reg 15 + (0 : BitVec 12).signExtend 64) 1 :=
    loc.symm ▸ ha.1.readableRAM _ perm
  obtain ⟨w,rw',bw,aw,sys'⟩ := retireByte u124 s124 H124.agree H124.board 15 5 0 ram
  have st : Retired e.canRead u124 s124 4 emitByte := ⟨w,rw',bw,aw,sys'⟩
  let post := writeMem1 s124.mem (addr (dst a)) (s120.mem (addr a.value))
  let s128 := {cpuAdvance s124 4 with mem := post}
  have cpu : cpuStep s124 emitByte = s128 := by
    change {s124 with pc := (cpuAdvance s124 4).pc, mem := writeMem1 s124.mem (s124.reg 15 + (0 : BitVec 12).signExtend 64) ((s124.reg 5).setWidth 8)} = _
    have narrow : ((s120.mem (addr a.value)).zeroExtend 64).setWidth 8 = s120.mem (addr a.value) := by simp [BitVec.zeroExtend]
    rw [loc,show s124.reg 5 = (s120.mem (addr a.value)).zeroExtend 64 from rfl,narrow];rfl
  have frame : ∀ q, q ≠ addr (dst a) → post q = s124.mem q :=
    fun q hn => by simp [post,writeMem1,hn,Ne.symm hn]
  have filled : Filled m a (0+1) post := by
    apply pref.more he hit (by omega)
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa [post,writeMem1] using pref.source he (j := 0) (by omega)
    · intro q hq
      apply frame
      intro eq
      apply hq
      rw [eq]
      exact addrIn (x := dst a) (n := 1) (i := 0) (byte ▸ he.dstFit hit) (by decide)
  have H := H124
  have code : Placed (capped a) e.canRead e.base post := by
    refine ⟨H.code.window,H.code.aligned,?_,H.code.mapped⟩
    intro j hj
    have im : image e (e.base + addr j) := by
      have hw := H.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun eq => ha.2.1.dataApart _ (eq.symm ▸ hw) im)).trans (H.code.loaded j hj)
  obtain ⟨u128,f124,H128⟩ := exec32 (s := s124) H124 (by decide) (by unfold lengthOf;decide) emitByte
    (by cases (capped a) <;> decide) (decode124 _ _ H124.board) st rfl cpu
    (ev := wb e 124 (dst a)) (Event.mk.injEq .. |>.mpr
      ⟨H124.pc,H124.sp,congrArg (fun x => [DataAccess.mk true x 1]) loc,rfl⟩) (j := 128)
    (advanceAt (s := s124) H124.pc 4) code H124.saved
  rw [show 0+1 = a.stride by omega] at filled
  exact f120.pre (f124.pre (finish ha H128 (status := 0) (by decide) (filled.finish hit)
    (by decide) (by unfold lengthOf;decide) (by cases capped a <;> decide) (by cases capped a <;> decide)
    (imm := 0) rfl (decode128 _ _ H128.board) (decode132 _)))

def copyLog (e : Env) (a : Args) :=
  quiet e 76 :: quiet e 80 :: quiet e 84 ::
    (if a.stride = 1 then byteLog e a else loopLog e a 0 (a.stride/8))
def commitLog (e : Env) (a : Args) :=
  quiet e 68 :: writeLog e 72 (header a+8) :: copyLog e a
def missLog (e : Env) := [quiet e 136,quiet e 140]
def spaceLog (e : Env) (a : Args) :=
  readLog e 48 (a.part+8) :: quiet e 52 :: readLog e 56 (endRef a) :: quiet e 60 :: quiet e 64 ::
    (if room a < a.stride then missLog e else commitLog e a)
def appendLog (e : Env) (a : Args) :=
  quiet e 36 :: quiet e 40 :: quiet e 44 ::
    (if bound (capped a) ≤ a.pos then missLog e else spaceLog e a)
def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.index) :: readLog e 4 (a.part) :: quiet e 8 :: readLog e 12 (header a) :: readLog e 16 (header a+8) :: readLog e 20 (a.part+16) :: quiet e 24 :: quiet e 28 :: quiet e 32 ::
    (if a.pos ≠ a.count then copyLog e a else appendLog e a)

private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem copy (ha : admitted e m a) (he : Entry m a)
    (s76 : CPU) (H76 : Ready e (capped a) 76 u s76)
    (x10 : s76.reg 10 = addr (a.state))
    (x13 : s76.reg 13 = addr (a.value))
    (x15 : s76.reg 15 = addr (offset a))
    (x17 : s76.reg 17 = addr (a.stride))
    (hit : sufficient a) (pref : Filled m a 0 s76.mem) :
    Runs e m a u s76 (copyLog e a) := by
  obtain ⟨u80,f76,H80⟩ := setReg (s := s76) H76 (by decide) (by unfold lengthOf;decide) (alu 15 10 15 .ADD)
    (by cases capped a <;> decide) (decode76 _ _ H76.board) (retireAdd _ _ H76.agree H76.board _ _ _) rfl
    15 (addr (dst a)) (by decide) (by
      have lhs : s76.reg 10 = addr (a.state) := x10
      have rhs : s76.reg 15 = addr (offset a) := x15
      change cpuPut _ 15 (s76.reg 10 + s76.reg 15) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 15 (addr (dst a))
  obtain ⟨u84,f80,H84⟩ := setReg (s := s80) H80 (by decide) (by unfold lengthOf;decide) (addi 5 0 1)
    (by cases capped a <;> decide) (decode80 _ _ H80.board) (retireAddi _ _ H80.agree H80.board _ _ _) rfl
    5 (addr 1) (by decide) (rfl)
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 5 (addr 1)
  have width : a.stride < 2^64 := by rw [← he.strideEq];exact SetOrAppendList.u64At_lt ..
  have taken : s84.pc + (36#13).signExtend 64 = pcAt e 120 := by
    rw [show s84.pc = pcAt e 84 from H84.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s84 (br 17 5 36 .BEQ) = {s84 with pc := pcAt e (if a.stride = 1 then 120 else 88)} := by
    have lhs : s84.reg 17 = addr (a.stride) := by simp (config := {decide := true}) only [s84, s80, regPC, keep, putOther, putSelf, x17] <;> rfl
    have rhs : s84.reg 5 = addr (1) := by simp (config := {decide := true}) only [s84, s80, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide (s84.reg 17 = s84.reg 5) then {s84 with pc := s84.pc + (36#13).signExtend 64} else cpuAdvance s84 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,natEq _ 1 width (by decide)]
    split
    · rfl
    · exact congrArg (fun p => {s84 with pc := p}) (advanceAt (s := s84) H84.pc 4)
  obtain ⟨u88,f84,H88⟩ := branch (s := s84) H84 (by decide) (by unfold lengthOf;decide) (br 17 5 36 .BEQ)
    (by cases capped a <;> decide) (decode84 _ _ H84.board)
    (NodeStreamList.retireBeq _ s84 H84.agree H84.board 17 5 36 (by decide) (H84.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if a.stride = 1 then 120 else 88) = pc84 at f84 H88
  let s88 := {s84 with pc := pc84}
  change Ready e (capped a) (if a.stride = 1 then 120 else 88) u88 s88 at H88
  have rest : Runs e m a u88 s88 (if a.stride = 1 then byteLog e a else loopLog e a 0 (a.stride/8)) := by
    by_cases byte : a.stride = 1
    · rw [ite_eq_left byte] at H88 ⊢
      exact copyByte ha he hit byte _ H88 pref (by simp (config := {decide := true}) only [s88, s84, s80, regPC, keep, putOther, putSelf, x13] <;> rfl) (by simp (config := {decide := true}) only [s88, s84, s80, regPC, keep, putOther, putSelf, x15] <;> rfl)
    rw [ite_eq_right byte] at H88 ⊢
    have words := he.shape.resolve_left byte
    generalize hn : a.stride/8 = size
    cases size with
    | zero => omega
    | succ n =>
      have hn' : 8*(n+1) = a.stride := by omega
      apply copyLoop ha he hit n 0 (by omega) _ H88 pref
      · exact by simp (config := {decide := true}) only [s88, s84, s80, regPC, keep, putOther, putSelf, x13] <;> rfl
      · exact by simp (config := {decide := true}) only [s88, s84, s80, regPC, keep, putOther, putSelf, x15] <;> rfl
      · rw [hn'];exact by simp (config := {decide := true}) only [s88, s84, s80, regPC, keep, putOther, putSelf, x17] <;> rfl
  exact f76.pre (f80.pre (f84.pre (rest)))

private theorem commit (ha : admitted e m a) (he : Entry m a)
    (s68 : CPU) (H68 : Ready e (capped a) 68 u s68)
    (x10 : s68.reg 10 = addr (a.state))
    (x13 : s68.reg 13 = addr (a.value))
    (x15 : s68.reg 15 = addr (offset a))
    (x17 : s68.reg 17 = addr (a.stride))
    (x12 : s68.reg 12 = addr (a.pos))
    (x14 : s68.reg 14 = addr (header a))
    (mem : s68.mem = m) (last : a.pos = a.count) (hit : sufficient a) :
    Runs e m a u s68 (commitLog e a) := by
  obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide) (by unfold lengthOf;decide) (addi 12 12 1)
    (by cases capped a <;> decide) (decode68 _ _ H68.board) (retireAddi _ _ H68.agree H68.board _ _ _) rfl
    12 (addr (a.count+1)) (by decide) (by change cpuPut _ 12 (s68.reg 12 + addr 1) = _;rw [x12,last,← BitVec.ofNat_add])
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 12 (addr (a.count+1))
  have := he.bounds
  have st := he.stateAligned
  have field := he.fieldAligned
  obtain ⟨u76,f72,H76,w72⟩ := write (s := s72) ha H72 (by decide) (by unfold lengthOf;decide)
    12 14 8 (header a+8) (a.count+1)
    (by
      have lhs : s72.reg 14 = addr (header a) := by simp (config := {decide := true}) only [s72, regPC, keep, putOther, putSelf, x14] <;> rfl
      change s72.reg 14 + addr 8 = _
      rw [lhs,← BitVec.ofNat_add]) rfl
    (by unfold Fits header;omega) (by unfold header;omega)
    (stateRAM ha (by unfold header;omega) (by unfold header;omega)) (by omega)
    (fun _ q => ⟨hit,.inl ⟨last,q⟩⟩) (by cases capped a <;> decide) (decode72 _ _ H72.board)
  let s76 := {cpuAdvance s72 4 with mem := store64Mem s72.mem (addr (header a+8)) (addr (a.count+1))}
  have hmem : s72.mem = m := mem
  have rest : Runs e m a u76 s76 (copyLog e a) := by
    apply copy ha he _ H76
    · exact by simp (config := {decide := true}) only [s76, s72, regPC, keep, putOther, putSelf, x10] <;> rfl
    · exact by simp (config := {decide := true}) only [s76, s72, regPC, keep, putOther, putSelf, x13] <;> rfl
    · exact by simp (config := {decide := true}) only [s76, s72, regPC, keep, putOther, putSelf, x15] <;> rfl
    · exact by simp (config := {decide := true}) only [s76, s72, regPC, keep, putOther, putSelf, x17] <;> rfl
    · exact hit
    · have ww : Write s72.mem (header a+8) (a.count+1) s76.mem := w72
      rw [hmem] at ww
      exact appendStart hit last ww
  exact f68.pre (f72.pre (rest))

private theorem checkSpace (ha : admitted e m a) (he : Entry m a)
    (s48 : CPU) (H48 : Ready e (capped a) 48 u s48)
    (x10 : s48.reg 10 = addr (a.state))
    (x13 : s48.reg 13 = addr (a.value))
    (x15 : s48.reg 15 = addr (offset a))
    (x17 : s48.reg 17 = addr (a.stride))
    (x12 : s48.reg 12 = addr (a.pos))
    (x14 : s48.reg 14 = addr (header a))
    (x11 : s48.reg 11 = addr (a.part))
    (mem : s48.mem = m) (last : a.pos = a.count) (lt : a.pos < bound (capped a)) :
    Runs e m a u s48 (spaceLog e a) := by
  have := he.bounds
  have align := he.nextAligned
  obtain ⟨u52,f48,H52⟩ := read (s := s48) ha H48 (by decide) (by unfold lengthOf;decide)
    11 a.part 24 (8) he.partFit (by have := he.partAligned;omega) ha.2.2.2.1
    (fun _ q => .inr (.inl q)) 5 (by omega) 8 (by
      have lhs : s48.reg 11 = addr (a.part) := x11
      change s48.reg 11 + addr 8 = _
      rw [lhs,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases capped a <;> decide) (decode48 _ _ H48.board)
  have val48 : u64At s48.mem (a.part+(8)) = a.nextField := by
    change u64At s48.mem _ = _
    rw [mem];exact he.nextEq
  rw [val48] at f48 H52
  let s52 := cpuPut (cpuAdvance s48 4) 5 (addr (a.nextField))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;decide) (alu 5 10 5 .ADD)
    (by cases capped a <;> decide) (decode52 _ _ H52.board) (retireAdd _ _ H52.agree H52.board _ _ _) rfl
    5 (addr (endRef a)) (by decide) (by
      have lhs : s52.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s52, regPC, keep, putOther, putSelf, x10] <;> rfl
      have rhs : s52.reg 5 = addr (a.nextField) := by simp (config := {decide := true}) only [s52, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 5 (s52.reg 10 + s52.reg 5) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 5 (addr (endRef a))
  obtain ⟨u60,f56,H60⟩ := read (s := s56) ha H56 (by decide) (by unfold lengthOf;decide)
    5 a.state a.extent (a.nextField) he.stateFit (by have := he.stateAligned;omega) ha.2.2.1
    (fun _ q => .inl q) 5 (by omega) 0 (by
      have lhs : s56.reg 5 = addr (endRef a) := by simp (config := {decide := true}) only [s56, s52, regPC, keep, putOther, putSelf] <;> rfl
      change s56.reg 5 + addr 0 = _
      rw [lhs,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases capped a <;> decide) (decode56 _ _ H56.board)
  have val56 : u64At s56.mem (a.state+(a.nextField)) = a.stop := by
    change u64At s48.mem _ = _
    rw [mem];exact he.stopEq
  rw [val56] at f56 H60
  let s60 := cpuPut (cpuAdvance s56 4) 5 (addr (a.stop))
  obtain ⟨u64,f60,H64⟩ := setReg (s := s60) H60 (by decide) (by unfold lengthOf;decide) (alu 5 5 15 .SUB)
    (by cases capped a <;> decide) (decode60 _ _ H60.board) (retireSub _ _ H60.agree H60.board _ _ _) rfl
    5 (addr (room a)) (by decide) (by
      have lhs : s60.reg 5 = addr (a.stop) := by simp (config := {decide := true}) only [s60, s56, s52, regPC, keep, putOther, putSelf] <;> rfl
      have rhs : s60.reg 15 = addr (offset a) := by simp (config := {decide := true}) only [s60, s56, s52, regPC, keep, putOther, putSelf, x15] <;> rfl
      change cpuPut _ 5 (s60.reg 5 - s60.reg 15) = _
      rw [lhs,rhs,he.roomEq] <;> rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 5 (addr (room a))
  have rm : room a < 2^64 := by unfold room;omega
  have sz : a.stride < 2^64 := by rw [← he.strideEq];exact SetOrAppendList.u64At_lt ..
  have taken : s64.pc + (72#13).signExtend 64 = pcAt e 136 := by
    rw [show s64.pc = pcAt e 64 from H64.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s64 (br 5 17 72 .BLTU) = {s64 with pc := pcAt e (if room a < a.stride then 136 else 68)} := by
    have lhs : s64.reg 5 = addr (room a) := by simp (config := {decide := true}) only [s64, s60, s56, s52, regPC, keep, putOther, putSelf] <;> rfl
    have rhs : s64.reg 17 = addr (a.stride) := by simp (config := {decide := true}) only [s64, s60, s56, s52, regPC, keep, putOther, putSelf, x17] <;> rfl
    change (if decide ((s64.reg 5).toNat < (s64.reg 17).toNat) then {s64 with pc := s64.pc + (72#13).signExtend 64} else cpuAdvance s64 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,BitVec.toNat_ofNat,Nat.mod_eq_of_lt rm,Nat.mod_eq_of_lt sz]
    split
    · rfl
    · exact congrArg (fun p => {s64 with pc := p}) (advanceAt (s := s64) H64.pc 4)
  obtain ⟨u68,f64,H68⟩ := branch (s := s64) H64 (by decide) (by unfold lengthOf;decide) (br 5 17 72 .BLTU)
    (by cases capped a <;> decide) (decode64 _ _ H64.board)
    (retireBltu _ s64 H64.agree H64.board 5 17 72 (by
      change Sail.BitVec.access (s64.pc + (72#13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H64.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if room a < a.stride then 136 else 68) = pc64 at f64 H68
  let s68 := {s64 with pc := pc64}
  change Ready e (capped a) (if room a < a.stride then 136 else 68) u68 s68 at H68
  have rest : Runs e m a u68 s68 (if room a < a.stride then missLog e else commitLog e a) := by
    by_cases bad : room a < a.stride
    · rw [ite_eq_left bad] at H68 ⊢
      exact finish ha H68 (status := 1) (by decide)
        (failed (by unfold sufficient;omega) (congrFun mem))
        (by decide) (by unfold lengthOf;decide) (by cases capped a <;> decide) (by cases capped a <;> decide) (imm := 1) rfl
        (decode136 _ _ H68.board) (decode140 _)
    · rw [ite_eq_right bad] at H68 ⊢
      apply commit ha he _ H68
      · exact by simp (config := {decide := true}) only [s68, s64, s60, s56, s52, regPC, keep, putOther, putSelf, x10] <;> rfl
      · exact by simp (config := {decide := true}) only [s68, s64, s60, s56, s52, regPC, keep, putOther, putSelf, x13] <;> rfl
      · exact by simp (config := {decide := true}) only [s68, s64, s60, s56, s52, regPC, keep, putOther, putSelf, x15] <;> rfl
      · exact by simp (config := {decide := true}) only [s68, s64, s60, s56, s52, regPC, keep, putOther, putSelf, x17] <;> rfl
      · exact by simp (config := {decide := true}) only [s68, s64, s60, s56, s52, regPC, keep, putOther, putSelf, x12] <;> rfl
      · exact by simp (config := {decide := true}) only [s68, s64, s60, s56, s52, regPC, keep, putOther, putSelf, x14] <;> rfl
      · exact mem
      · exact last
      · exact .inr ⟨lt,by omega⟩
  exact f48.pre (f52.pre (f56.pre (f60.pre (f64.pre (rest)))))

private theorem checkBound (ha : admitted e m a) (he : Entry m a)
    (s36 : CPU) (H36 : Ready e (capped a) 36 u s36)
    (x10 : s36.reg 10 = addr (a.state))
    (x13 : s36.reg 13 = addr (a.value))
    (x15 : s36.reg 15 = addr (offset a))
    (x17 : s36.reg 17 = addr (a.stride))
    (x12 : s36.reg 12 = addr (a.pos))
    (x14 : s36.reg 14 = addr (header a))
    (x11 : s36.reg 11 = addr (a.part))
    (mem : s36.mem = m) (last : a.pos = a.count) :
    Runs e m a u s36 (appendLog e a) := by
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold lengthOf;decide) (addi 5 0 (unit (capped a)))
    (by cases capped a <;> decide) (decode36 _ _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _) rfl
    5 ((unit (capped a)).signExtend 64) (by decide) (by change cpuPut _ 5 ((0 : Addr) + (unit (capped a)).signExtend 64) = _;exact congrArg (cpuPut (cpuAdvance s36 4) 5) (BitVec.zero_add _))
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 5 ((unit (capped a)).signExtend 64)
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (shift 5 5 (scale (capped a)) .SLLI)
    (by cases capped a <;> decide) (decode40 _ _ H40.board) (retireSll _ _ H40.agree H40.board _ _ _) rfl
    5 (addr (bound (capped a))) (by decide) (by
      change cpuPut _ 5 (s40.reg 5 <<< (scale (capped a)).toNat) = _
      rw [show s40.reg 5 = (unit (capped a)).signExtend 64 from rfl]
      cases capped a <;> rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 5 (addr (bound (capped a)))
  have := he.bounds
  have posLim : a.pos < 2^64 := by omega
  have maxLim : bound (capped a) < 2^64 := by cases capped a <;> decide
  have taken : s44.pc + (92#13).signExtend 64 = pcAt e 136 := by
    rw [show s44.pc = pcAt e 44 from H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s44 (br 12 5 92 .BGEU) = {s44 with pc := pcAt e (if bound (capped a) ≤ a.pos then 136 else 48)} := by
    have lhs : s44.reg 12 = addr (a.pos) := by simp (config := {decide := true}) only [s44, s40, regPC, keep, putOther, putSelf, x12] <;> rfl
    have rhs : s44.reg 5 = addr (bound (capped a)) := by simp (config := {decide := true}) only [s44, s40, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide ((s44.reg 5).toNat ≤ (s44.reg 12).toNat) then {s44 with pc := s44.pc + (92#13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,BitVec.toNat_ofNat,Nat.mod_eq_of_lt posLim,Nat.mod_eq_of_lt maxLim]
    split
    · rfl
    · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u48,f44,H48⟩ := branch (s := s44) H44 (by decide) (by unfold lengthOf;decide) (br 12 5 92 .BGEU)
    (by cases capped a <;> decide) (decode44 _ _ H44.board)
    (retireBgeu _ s44 H44.agree H44.board 12 5 92 (by decide) (H44.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if bound (capped a) ≤ a.pos then 136 else 48) = pc44 at f44 H48
  let s48 := {s44 with pc := pc44}
  change Ready e (capped a) (if bound (capped a) ≤ a.pos then 136 else 48) u48 s48 at H48
  have rest : Runs e m a u48 s48 (if bound (capped a) ≤ a.pos then missLog e else spaceLog e a) := by
    by_cases bad : bound (capped a) ≤ a.pos
    · rw [ite_eq_left bad] at H48 ⊢
      exact finish ha H48 (status := 1) (by decide)
        (failed (by unfold sufficient;omega) (congrFun mem))
        (by decide) (by unfold lengthOf;decide) (by cases capped a <;> decide) (by cases capped a <;> decide) (imm := 1) rfl
        (decode136 _ _ H48.board) (decode140 _)
    · rw [ite_eq_right bad] at H48 ⊢
      apply checkSpace ha he _ H48
      · exact by simp (config := {decide := true}) only [s48, s44, s40, regPC, keep, putOther, putSelf, x10] <;> rfl
      · exact by simp (config := {decide := true}) only [s48, s44, s40, regPC, keep, putOther, putSelf, x13] <;> rfl
      · exact by simp (config := {decide := true}) only [s48, s44, s40, regPC, keep, putOther, putSelf, x15] <;> rfl
      · exact by simp (config := {decide := true}) only [s48, s44, s40, regPC, keep, putOther, putSelf, x17] <;> rfl
      · exact by simp (config := {decide := true}) only [s48, s44, s40, regPC, keep, putOther, putSelf, x12] <;> rfl
      · exact by simp (config := {decide := true}) only [s48, s44, s40, regPC, keep, putOther, putSelf, x14] <;> rfl
      · exact by simp (config := {decide := true}) only [s48, s44, s40, regPC, keep, putOther, putSelf, x11] <;> rfl
      · exact mem
      · exact last
      · omega
  exact f36.pre (f40.pre (f44.pre (rest)))

private theorem startBody (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (capped a) 0 u s0)
    (x10 : s0.reg 10 = addr (a.state))
    (x11 : s0.reg 11 = addr (a.part))
    (x12 : s0.reg 12 = addr (a.index))
    (x13 : s0.reg 13 = addr (a.value))
    (mem : s0.mem = m) :
    Runs e m a u s0 (footprint e m a) := by
  have := he.bounds
  have align := he.fieldAligned
  obtain ⟨u4,f0,H4⟩ := read (s := s0) ha H0 (by decide) (by unfold lengthOf;decide)
    12 a.index 8 (0) he.indexFit (by have := he.indexAligned;omega) ha.2.2.2.2.1
    (fun _ q => .inr (.inr (.inl q))) 12 (by omega) 0 (by
      have lhs : s0.reg 12 = addr (a.index) := x12
      change s0.reg 12 + addr 0 = _
      rw [lhs,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases capped a <;> decide) (decode0 _ _ H0.board)
  have val0 : u64At s0.mem (a.index+(0)) = a.pos := by
    change u64At s0.mem _ = _
    rw [mem];exact he.posEq
  rw [val0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 12 (addr (a.pos))
  obtain ⟨u8,f4,H8⟩ := read (s := s4) ha H4 (by decide) (by unfold lengthOf;decide)
    11 a.part 24 (0) he.partFit (by have := he.partAligned;omega) ha.2.2.2.1
    (fun _ q => .inr (.inl q)) 14 (by omega) 0 (by
      have lhs : s4.reg 11 = addr (a.part) := by simp (config := {decide := true}) only [s4, regPC, keep, putOther, putSelf, x11] <;> rfl
      change s4.reg 11 + addr 0 = _
      rw [lhs,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases capped a <;> decide) (decode4 _ _ H4.board)
  have val4 : u64At s4.mem (a.part+(0)) = a.field := by
    change u64At s0.mem _ = _
    rw [mem];exact he.fieldEq
  rw [val4] at f4 H8
  let s8 := cpuPut (cpuAdvance s4 4) 14 (addr (a.field))
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold lengthOf;decide) (alu 14 10 14 .ADD)
    (by cases capped a <;> decide) (decode8 _ _ H8.board) (retireAdd _ _ H8.agree H8.board _ _ _) rfl
    14 (addr (header a)) (by decide) (by
      have lhs : s8.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s8, s4, regPC, keep, putOther, putSelf, x10] <;> rfl
      have rhs : s8.reg 14 = addr (a.field) := by simp (config := {decide := true}) only [s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 14 (s8.reg 10 + s8.reg 14) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 14 (addr (header a))
  obtain ⟨u16,f12,H16⟩ := read (s := s12) ha H12 (by decide) (by unfold lengthOf;decide)
    14 a.state a.extent (a.field) he.stateFit (by have := he.stateAligned;omega) ha.2.2.1
    (fun _ q => .inl q) 15 (by omega) 0 (by
      have lhs : s12.reg 14 = addr (header a) := by simp (config := {decide := true}) only [s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      change s12.reg 14 + addr 0 = _
      rw [lhs,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases capped a <;> decide) (decode12 _ _ H12.board)
  have val12 : u64At s12.mem (a.state+(a.field)) = a.start := by
    change u64At s0.mem _ = _
    rw [mem];exact he.startEq
  rw [val12] at f12 H16
  let s16 := cpuPut (cpuAdvance s12 4) 15 (addr (a.start))
  obtain ⟨u20,f16,H20⟩ := read (s := s16) ha H16 (by decide) (by unfold lengthOf;decide)
    14 a.state a.extent (a.field+8) he.stateFit (by have := he.stateAligned;omega) ha.2.2.1
    (fun _ q => .inl q) 16 (by omega) 8 (by
      have lhs : s16.reg 14 = addr (header a) := by simp (config := {decide := true}) only [s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      change s16.reg 14 + addr 8 = _
      rw [lhs,← BitVec.ofNat_add];unfold header;rw [Nat.add_assoc])
    (by decide) (by cases capped a <;> decide) (decode16 _ _ H16.board)
  have val16 : u64At s16.mem (a.state+(a.field+8)) = a.count := by
    change u64At s0.mem _ = _
    rw [mem];rw [← Nat.add_assoc];exact he.countEq
  rw [val16] at f16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 16 (addr (a.count))
  rw [← Nat.add_assoc] at f16
  obtain ⟨u24,f20,H24⟩ := read (s := s20) ha H20 (by decide) (by unfold lengthOf;decide)
    11 a.part 24 (16) he.partFit (by have := he.partAligned;omega) ha.2.2.2.1
    (fun _ q => .inr (.inl q)) 17 (by omega) 16 (by
      have lhs : s20.reg 11 = addr (a.part) := by simp (config := {decide := true}) only [s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x11] <;> rfl
      change s20.reg 11 + addr 16 = _
      rw [lhs,← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases capped a <;> decide) (decode20 _ _ H20.board)
  have val20 : u64At s20.mem (a.part+(16)) = a.stride := by
    change u64At s0.mem _ = _
    rw [mem];exact he.strideEq
  rw [val20] at f20 H24
  let s24 := cpuPut (cpuAdvance s20 4) 17 (addr (a.stride))
  obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold lengthOf;decide) (mulInst)
    (by cases capped a <;> decide) (decode24 _ _ H24.board) (retireMul _ _ H24.agree H24.board) rfl
    5 (addr (a.pos*a.stride)) (by decide) (by
      change cpuPut _ 5 (mult_to_bits_half (l := 64) .Signed .Signed (s24.reg 12) (s24.reg 17) .Low) = _
      have lhs : s24.reg 12 = addr a.pos := by simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x12] <;> rfl
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,lhs,
        show s24.reg 17 = addr a.stride from rfl,← BitVec.ofNat_mul])
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 5 (addr (a.pos*a.stride))
  obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold lengthOf;decide) (alu 15 15 5 .ADD)
    (by cases capped a <;> decide) (decode28 _ _ H28.board) (retireAdd _ _ H28.agree H28.board _ _ _) rfl
    15 (addr (offset a)) (by decide) (by
      have lhs : s28.reg 15 = addr (a.start) := by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      have rhs : s28.reg 5 = addr (a.pos*a.stride) := by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      change cpuPut _ 15 (s28.reg 15 + s28.reg 5) = _
      rw [lhs,rhs,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 15 (addr (offset a))
  have posLim : a.pos < 2^64 := by have := he.position;omega
  have cntLim : a.count < 2^64 := by omega
  have taken : s32.pc + (44#13).signExtend 64 = pcAt e 76 := by
    rw [show s32.pc = pcAt e 32 from H32.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s32 (br 12 16 44 .BNE) = {s32 with pc := pcAt e (if a.pos ≠ a.count then 76 else 36)} := by
    have lhs : s32.reg 12 = addr (a.pos) := by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x12] <;> rfl
    have rhs : s32.reg 16 = addr (a.count) := by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
    change (if decide (s32.reg 12 ≠ s32.reg 16) then {s32 with pc := s32.pc + (44#13).signExtend 64} else cpuAdvance s32 4) = _
    simp only [decide_eq_true_eq,lhs,rhs,taken,ne_eq,natEq _ _ posLim cntLim]
    split
    · rfl
    · exact congrArg (fun p => {s32 with pc := p}) (advanceAt (s := s32) H32.pc 4)
  obtain ⟨u36,f32,H36⟩ := branch (s := s32) H32 (by decide) (by unfold lengthOf;decide) (br 12 16 44 .BNE)
    (by cases capped a <;> decide) (decode32 _ _ H32.board)
    (retireBne _ s32 H32.agree H32.board 12 16 44 (by decide) (H32.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if a.pos ≠ a.count then 76 else 36) = pc32 at f32 H36
  let s36 := {s32 with pc := pc32}
  change Ready e (capped a) (if a.pos ≠ a.count then 76 else 36) u36 s36 at H36
  have rest : Runs e m a u36 s36 (if a.pos ≠ a.count then copyLog e a else appendLog e a) := by
    by_cases ne : a.pos ≠ a.count
    · rw [ite_eq_left ne] at H36 ⊢
      apply copy ha he _ H36
      · exact by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x10] <;> rfl
      · exact by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x13] <;> rfl
      · exact by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      · exact by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      · exact .inl ne
      · change Filled m a 0 s0.mem;rw [mem];exact replaceStart he ne
    · rw [ite_eq_right ne] at H36 ⊢
      apply checkBound ha he _ H36
      · exact by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x10] <;> rfl
      · exact by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x13] <;> rfl
      · exact by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      · exact by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      · exact by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x12] <;> rfl
      · exact by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf] <;> rfl
      · exact by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, regPC, keep, putOther, putSelf, x11] <;> rfl
      · exact mem
      · exact Classical.not_not.mp ne
  exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (f28.pre (f32.pre (rest)))))))))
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
  have code : Placed (capped a) e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e (capped a) 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.state := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.part := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.index := h.argRegs 2 (by simp [argsList])
  have arg3 : s0.reg 13 = addr a.value := h.argRegs 3 (by simp [argsList])
  have run := startBody ha he s0 H0 arg0 arg1 arg2 arg3 mem
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_set_or_append_list
