import LanternProofs.RISCV64.lantern_rlp_uint256.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.MatchingHeadArithmetic
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_get_matching_head_attestations.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_matching_head_attestations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetMatchingHeadAttestations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 4800000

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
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

private structure Ready (e : Env) (p : Shape) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 31 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 30 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Shape}

private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e p i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide) (by first | decide | (unfold lengthOf;decide)) (by decide)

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 31 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17 ∧ r ≠ 6 ∧ r ≠ 30) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2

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
    (saved : ∀ r, r ≠ 5 → r ≠ 31 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 30 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 31 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17 ∨ dst = 6 ∨ dst = 30)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e p (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31 hnew6 hnew11
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h14 h15 h16 h13 h17 h30 h31 hnew6 hnew11)

private theorem read (ha : admitted e m a) (h : Ready e (shape a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (shape a))
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 31 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17 ∨ rd = 6 ∨ rd = 30)
    (wide : isRVC (half (shape a) k) = false) (dec : Dec32 (shape a) u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (shape a) (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e (shape a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (shape a))
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half (shape a) k) = false) (dec : Dec32 (shape a) u k (publish src base off)) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e k p) ∧ Ready e (shape a) (k+4) v dest ∧ Write s.mem p val post := by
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
  have code : Placed (shape a) e.canRead e.base post := by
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

set_option maxHeartbeats 4800000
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
private theorem listRAM (ha : admitted e m a) {x : Nat} (h : a.out ≤ x) (hi : x+8 ≤ a.out+a.room) :
    RAMWindow (addr x) 8 := by
  rw [show addr x = addr a.out + addr (x-a.out) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h]]
  exact ha.2.2.2.1.offset (by omega)
private theorem regMem (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut (cpuAdvance s 4) r v).mem = s.mem := by unfold cpuPut writeRegCpu;split <;> rfl


def endLog (e : Env) (a : Args) := quiet e 316 :: writeLog e 320 (a.out+8) :: writeLog e 324 (a.out+16) :: quiet e 328 :: quiet e 332 :: []
def advanceLog (e : Env) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 300 (cursor a i) :: quiet e 304 :: quiet e 308 :: quiet e 312 :: tail
def putLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 284 :: quiet e 288 :: writeLog e 292 (cell a (used m a i)) :: quiet e 296 :: advanceLog e a i tail
def head3Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 272 (cursor a i+64) :: readLog e 276 (blockAt m a i+24) :: quiet e 280 :: (if beacon m a i 24 = blockWord m a i 24 then putLog e m a i tail else advanceLog e a i tail)
def head2Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 260 (cursor a i+56) :: readLog e 264 (blockAt m a i+16) :: quiet e 268 :: (if beacon m a i 16 = blockWord m a i 16 then head3Log e m a i tail else advanceLog e a i tail)
def head1Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 248 (cursor a i+48) :: readLog e 252 (blockAt m a i+8) :: quiet e 256 :: (if beacon m a i 8 = blockWord m a i 8 then head2Log e m a i tail else advanceLog e a i tail)
def head0Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 236 (cursor a i+40) :: readLog e 240 (blockAt m a i+0) :: quiet e 244 :: (if beacon m a i 0 = blockWord m a i 0 then head1Log e m a i tail else advanceLog e a i tail)
def slotLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 184 (cursor a i+24) :: readLog e 188 (a.state+48) :: quiet e 192 :: (if slot m a i < a.slot.toNat then
    quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: (if slot m a i+hist a < 2^64 then
      quiet e 212 :: (if slot m a i+hist a < a.slot.toNat then quiet e 336 :: quiet e 340 :: [] else
        quiet e 216 :: quiet e 220 :: quiet e 224 :: quiet e 228 :: quiet e 232 :: head0Log e m a i tail)
      else quiet e 344 :: quiet e 348 :: []) else quiet e 336 :: quiet e 340 :: [])
def test3Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 172 (cursor a i+144) :: readLog e 176 (rootAt a+24) :: quiet e 180 :: (if left m a i 24 = right m a 24 then slotLog e m a i tail else advanceLog e a i tail)
def test2Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 160 (cursor a i+136) :: readLog e 164 (rootAt a+16) :: quiet e 168 :: (if left m a i 16 = right m a 16 then test3Log e m a i tail else advanceLog e a i tail)
def test1Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 148 (cursor a i+128) :: readLog e 152 (rootAt a+8) :: quiet e 156 :: (if left m a i 8 = right m a 8 then test2Log e m a i tail else advanceLog e a i tail)
def test0Log (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 136 (cursor a i+120) :: readLog e 140 (rootAt a+0) :: quiet e 144 :: (if left m a i 0 = right m a 0 then test1Log e m a i tail else advanceLog e a i tail)
def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 128 :: endLog e a
  | n+1 => quiet e 128 :: quiet e 132 :: test0Log e m a i (loopLog e m a (i+1) n)
def lookupLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 72 :: readLog e 76 (a.state+48) :: quiet e 80 :: (if first a < a.slot.toNat then
    quiet e 84 :: quiet e 88 :: quiet e 92 :: quiet e 96 :: (if first a+hist a < 2^64 then quiet e 100 :: quiet e 104 :: quiet e 108 :: quiet e 112 :: quiet e 116 :: readLog e 120 (headAt a) :: quiet e 124 :: loopLog e m a 0 a.count
      else quiet e 344 :: quiet e 348 :: []) else quiet e 336 :: quiet e 340 :: [])
def selectedLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 44 (headAt a+8) :: quiet e 48 :: quiet e 52 :: readLog e 56 (a.out) :: quiet e 60 :: (if a.room < need a then quiet e 360 :: quiet e 364 :: [] else
    quiet e 64 :: quiet e 68 :: (if a.count = 0 then endLog e a else lookupLog e m a))
def invalidLog (e : Env) := quiet e 352 :: quiet e 356 :: []
def olderLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 28 :: (if current a < a.query.toNat then invalidLog e else
    quiet e 32 :: quiet e 36 :: (if a.query.toNat = prev a then quiet e 40 :: selectedLog e m a else invalidLog e))
def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.state+48) :: quiet e 4 :: readLog e 8 (a.epoch) :: quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: (if a.query.toNat = current a then selectedLog e m a else olderLog e m a)

private structure Loop (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (s : CPU) : Prop where
  src : s.reg 10 = addr a.state
  dst : s.reg 12 = addr a.out
  num : s.reg 15 = addr a.count
  cur : s.reg 16 = addr (pos a i)
  idx : s.reg 17 = addr i
  len : s.reg 28 = addr (used m a i)
  root : s.reg 29 = addr (rootAt a)

private theorem publishList (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    (s316 : CPU) (H316 : Ready e (shape a) 316 u s316)
    (h : Scanned m a a.count s316.mem)
    (x12 : s316.reg 12 = addr a.out) (len : s316.reg 28 = addr (used m a a.count)) :
    Runs e m a u s316 (endLog e a) := by
  have hb := he.bounds
  have hn := he.num
  have hu := usedBound m a a.count
  have room : 24+8*a.count ≤ a.room := cap
  have align := he.outAligned
  obtain ⟨u320,f316,H320⟩ := setReg (s := s316) H316 (by decide) (by unfold lengthOf;decide) (addi 5 0 24)
    (by cases shape a <;> decide) (decode316 _ _ H316.board) (retireAddi _ _ H316.agree H316.board _ _ _) rfl
    5 (addr 24) (by decide) (rfl)
    (ev := quiet e 316) (Event.mk.injEq .. |>.mpr ⟨H316.pc,H316.sp,rfl,rfl⟩)
  let s320 := cpuPut (cpuAdvance s316 4) 5 (addr 24)
  obtain ⟨u324,f320,H324,w320⟩ := write (s := s320) ha H320 (by decide) (by unfold lengthOf;decide)
    5 12 8 (a.out+8) (24)
    (by change s320.reg 12 + addr 8 = _;rw [show s320.reg 12 = addr a.out from x12,← BitVec.ofNat_add]) rfl
    (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega)) (by omega)
    (by intro q hq; refine ⟨⟨ok,cap,good⟩,?_⟩;unfold Within at hq ⊢;omega) (by cases shape a <;> decide) (decode320 _ _ H320.board)
  let s324 := {cpuAdvance s320 4 with mem := store64Mem s320.mem (addr (a.out+8)) (addr (24))}
  obtain ⟨u328,f324,H328,w324⟩ := write (s := s324) ha H324 (by decide) (by unfold lengthOf;decide)
    28 12 16 (a.out+16) (used m a a.count)
    (by change s324.reg 12 + addr 16 = _;rw [show s324.reg 12 = addr a.out from x12,← BitVec.ofNat_add]) len
    (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega)) (by omega)
    (by intro q hq; refine ⟨⟨ok,cap,good⟩,?_⟩;unfold Within at hq ⊢;omega) (by cases shape a <;> decide) (decode324 _ _ H324.board)
  let s328 := {cpuAdvance s324 4 with mem := store64Mem s324.mem (addr (a.out+16)) (addr (used m a a.count))}
  have rest := finish ha H328 (status := 0) (by decide) (h.finish he ok cap good w320 w324) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl (decode328 _ _ H328.board) (decode332 _)
  exact f316.pre (f320.pre (f324.pre (rest)))

private theorem advance (ha : admitted e m a) (he : Entry m a) (_ok : Recent a)
    (cap : need a ≤ a.room) (_good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 128 u s → Loop m a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s300 : CPU) (H300 : Ready e (shape a) 300 u s300) (src : s300.reg 10 = addr a.state) (dst : s300.reg 12 = addr a.out)
    (num : s300.reg 15 = addr a.count) (cur : s300.reg 16 = addr (pos a i))
    (idx : s300.reg 17 = addr i) (root : s300.reg 29 = addr (rootAt a))
    (ptr : s300.reg 7 = addr (cursor a i)) (h : Scanned m a (i+1) s300.mem) (len : s300.reg 28 = addr (used m a (i+1))) :
    Runs e m a u s300 (advanceLog e a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have brange := blockRange he i
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  obtain ⟨u304,f300,H304⟩ := read (s := s300) ha H300 (by decide) (by unfold lengthOf;decide)
    7 (cursor a i) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 6 (by decide) 0 (by change s300.reg 7+addr 0 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode300 _ _ H300.board)
  have val300 : u64At s300.mem (cursor a i+0) = u64At m (cursor a i) := by exact h.next he cap hi
  rw [val300] at f300 H304
  let s304 := cpuPut (cpuAdvance s300 4) 6 (addr (u64At m (cursor a i)))
  obtain ⟨u308,f304,H308⟩ := setReg (s := s304) H304 (by decide) (by unfold lengthOf;decide) (alu 16 16 6 .ADD)
    (by cases shape a <;> decide) (decode304 _ _ H304.board) (retireAdd _ _ H304.agree H304.board _ _ _) rfl
    16 (addr (pos a (i+1))) (by decide) (by
      change cpuPut _ 16 (s304.reg 16 + addr (u64At m (cursor a i))) = _
      rw [show s304.reg 16 = addr (pos a i) from cur,← BitVec.ofNat_add,hc.2.2])
    (ev := quiet e 304) (Event.mk.injEq .. |>.mpr ⟨H304.pc,H304.sp,rfl,rfl⟩)
  let s308 := cpuPut (cpuAdvance s304 4) 16 (addr (pos a (i+1)))
  obtain ⟨u312,f308,H312⟩ := setReg (s := s308) H308 (by decide) (by unfold lengthOf;decide) (addi 17 17 1)
    (by cases shape a <;> decide) (decode308 _ _ H308.board) (retireAddi _ _ H308.agree H308.board _ _ _) rfl
    17 (addr (i+1)) (by decide) (by change cpuPut _ 17 (s308.reg 17 + addr 1) = _;rw [show s308.reg 17 = addr i from idx,← BitVec.ofNat_add])
    (ev := quiet e 308) (Event.mk.injEq .. |>.mpr ⟨H308.pc,H308.sp,rfl,rfl⟩)
  let s312 := cpuPut (cpuAdvance s308 4) 17 (addr (i+1))
  have taken : s312.pc + ((-184) : BitVec 13).signExtend 64 = pcAt e 128 := by
    rw [show s312.pc = pcAt e 312 from H312.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s312 (br 0 0 (-184) .BGEU) = {s312 with pc := pcAt e 128} := by
    have eq : ((s312.reg 0).toNat ≤ (s312.reg 0).toNat)  := by
      exact Nat.le_refl _
    change (if decide ((s312.reg 0).toNat ≤ (s312.reg 0).toNat) then {s312 with pc := s312.pc + ((-184) : BitVec 13).signExtend 64} else cpuAdvance s312 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    rfl
  obtain ⟨u316,f312,H316⟩ := branch (s := s312) H312 (by decide) (by unfold lengthOf;decide) (br 0 0 (-184) .BGEU)
    (by cases shape a <;> decide) (decode312 _ _ H312.board)
    (retireBgeu _ s312 H312.agree H312.board 0 0 (-184) (by decide) (H312.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e 128 = pc312 at f312 H316
  let s316 := {s312 with pc := pc312}
  change Ready e (shape a) 128 u316 s316 at H316
  have rest := cont _ s316 H316 ⟨src,dst,num,rfl,rfl,len,root⟩ h
  exact f300.pre (f304.pre (f308.pre (f312.pre (rest))))

private theorem pushIndex (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 128 u s → Loop m a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s284 : CPU) (H284 : Ready e (shape a) 284 u s284) (l : Loop m a i s284)
    (ptr : s284.reg 7 = addr (cursor a i)) (h : Scanned m a i s284.mem) (yes : selected m a i = true) (valid : available m a i) :
    Runs e m a u s284 (putLog e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have brange := blockRange he i
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  obtain ⟨u288,f284,H288⟩ := setReg (s := s284) H284 (by decide) (by unfold lengthOf;decide) (shift 6 28 3 .SLLI)
    (by cases shape a <;> decide) (decode284 _ _ H284.board) (retireSll _ _ H284.agree H284.board _ _ _) rfl
    6 (addr (8*(used m a i))) (by decide) (by
      change cpuPut _ 6 (s284.reg 28 <<< 3) = _
      rw [show s284.reg 28 = addr (used m a i) from l.len]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show used m a i < 2^64 by omega),Nat.shiftLeft_eq,Nat.mul_comm 8];rfl)
    (ev := quiet e 284) (Event.mk.injEq .. |>.mpr ⟨H284.pc,H284.sp,rfl,rfl⟩)
  let s288 := cpuPut (cpuAdvance s284 4) 6 (addr (8*(used m a i)))
  obtain ⟨u292,f288,H292⟩ := setReg (s := s288) H288 (by decide) (by unfold lengthOf;decide) (alu 6 12 6 .ADD)
    (by cases shape a <;> decide) (decode288 _ _ H288.board) (retireAdd _ _ H288.agree H288.board _ _ _) rfl
    6 (addr (a.out+8*used m a i)) (by decide) (by
      change cpuPut _ 6 (s288.reg 12 + s288.reg 6) = _
      rw [show s288.reg 12 = addr a.out from l.dst,show s288.reg 6 = addr (8*used m a i) from rfl,← BitVec.ofNat_add])
    (ev := quiet e 288) (Event.mk.injEq .. |>.mpr ⟨H288.pc,H288.sp,rfl,rfl⟩)
  let s292 := cpuPut (cpuAdvance s288 4) 6 (addr (a.out+8*used m a i))
  have cellFit : cell a (used m a i)+8 ≤ a.out+a.room := by unfold need at cap;unfold cell;omega
  obtain ⟨u296,f292,H296,wr⟩ := write (s := s292) ha H292 (by decide) (by unfold lengthOf;decide)
    16 6 24 (cell a (used m a i)) (pos a i)
    (by change addr (a.out+8*used m a i) + addr 24 = _;rw [← BitVec.ofNat_add];rw [show a.out+8*used m a i+24 = cell a (used m a i) by unfold cell;omega]) l.cur
    (by unfold Fits;omega) (by have := he.outAligned;unfold cell;omega)
    (listRAM ha (by unfold cell;omega) cellFit) (by unfold cursor at hc;omega)
    (fun _ hq => writableCell (m := m) ok good cap hi hq) (by cases shape a <;> decide) (decode292 _ _ H292.board)
  let s296 := {cpuAdvance s292 4 with mem := store64Mem s292.mem (addr (cell a (used m a i))) (addr (pos a i))}
  obtain ⟨u300,f296,H300⟩ := setReg (s := s296) H296 (by decide) (by unfold lengthOf;decide) (addi 28 28 1)
    (by cases shape a <;> decide) (decode296 _ _ H296.board) (retireAddi _ _ H296.agree H296.board _ _ _) rfl
    28 (addr (used m a (i+1))) (by decide) (by change cpuPut _ 28 (s296.reg 28 + addr 1) = _;rw [show s296.reg 28 = addr (used m a i) from l.len,← BitVec.ofNat_add,usedNext yes])
    (ev := quiet e 296) (Event.mk.injEq .. |>.mpr ⟨H296.pc,H296.sp,rfl,rfl⟩)
  let s300 := cpuPut (cpuAdvance s296 4) 28 (addr (used m a (i+1)))
  have rest := advance ha he ok cap good hi cont _ H300 l.src l.dst l.num l.cur l.idx l.root ptr (h.push he cap hi yes valid wr) rfl
  exact f284.pre (f288.pre (f292.pre (f296.pre (rest))))

private theorem matchWord3 (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 128 u s → Loop m a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s272 : CPU) (H272 : Ready e (shape a) 272 u s272) (l : Loop m a i s272)
    (ptr : s272.reg 7 = addr (cursor a i)) (h : Scanned m a i s272.mem) (root : s272.reg 5 = addr (blockAt m a i)) (yes : targetMatch m a i = true) (valid : available m a i) (p0 : beacon m a i 0 = blockWord m a i 0) (p1 : beacon m a i 8 = blockWord m a i 8) (p2 : beacon m a i 16 = blockWord m a i 16) :
    Runs e m a u s272 (head3Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have brange := blockRange he i
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  obtain ⟨u276,f272,H276⟩ := read (s := s272) ha H272 (by decide) (by unfold lengthOf;decide)
    7 (cursor a i+64) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 30 (by decide) 64 (by change s272.reg 7 + addr 64 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode272 _ _ H272.board)
  have val272 : u64At s272.mem (cursor a i+64+0) = beacon m a i 24 := by exact (h.headFields he cap hi 24 (by decide)).1
  rw [val272] at f272 H276
  let s276 := cpuPut (cpuAdvance s272 4) 30 (addr (beacon m a i 24))
  obtain ⟨u280,f276,H280⟩ := read (s := s276) ha H276 (by decide) (by unfold lengthOf;decide)
    5 (blockAt m a i+24) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 31 (by decide) 24 (by change s276.reg 5 + addr 24 = _;rw [show s276.reg 5 = addr (blockAt m a i) from root,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode276 _ _ H276.board)
  have val276 : u64At s276.mem (blockAt m a i+24+0) = blockWord m a i 24 := by exact (h.headFields he cap hi 24 (by decide)).2
  rw [val276] at f276 H280
  let s280 := cpuPut (cpuAdvance s276 4) 31 (addr (blockWord m a i 24))
  have taken : s280.pc + (20 : BitVec 13).signExtend 64 = pcAt e 300 := by
    rw [show s280.pc = pcAt e 280 from H280.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s280 (br 30 31 20 .BNE) = {s280 with pc := pcAt e (if beacon m a i 24 = blockWord m a i 24 then 284 else 300)} := by
    have eq : (s280.reg 30 ≠ s280.reg 31) ↔ ¬beacon m a i 24 = blockWord m a i 24 := by
      change addr (beacon m a i 24) ≠ addr (blockWord m a i 24) ↔ _;exact not_congr (natEq _ _ (GetCurrentEpoch.u64At_lt ..) (GetCurrentEpoch.u64At_lt ..))
    change (if decide (s280.reg 30 ≠ s280.reg 31) then {s280 with pc := s280.pc + (20 : BitVec 13).signExtend 64} else cpuAdvance s280 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s280 with pc := p}) (advanceAt (s := s280) H280.pc 4)
    · rfl
  obtain ⟨u284,f280,H284⟩ := branch (s := s280) H280 (by decide) (by unfold lengthOf;decide) (br 30 31 20 .BNE)
    (by cases shape a <;> decide) (decode280 _ _ H280.board)
    (retireBne _ s280 H280.agree H280.board 30 31 20 (by decide) (H280.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if beacon m a i 24 = blockWord m a i 24 then 284 else 300) = pc280 at f280 H284
  let s284 := {s280 with pc := pc280}
  change Ready e (shape a) (if beacon m a i 24 = blockWord m a i 24 then 284 else 300) u284 s284 at H284
  have rest : Runs e m a u284 s284 (if beacon m a i 24 = blockWord m a i 24 then putLog e m a i tail else advanceLog e a i tail) := by
    by_cases p3 : beacon m a i 24 = blockWord m a i 24
    · simp only [ite_eq_left p3] at H284 ⊢
      exact pushIndex ha he ok cap good hi cont _ H284 ⟨l.src,l.dst,l.num,l.cur,l.idx,l.len,l.root⟩ ptr h (by simp [selected,yes,headMatch,p0,p1,p2,p3]) valid
    · simp only [ite_eq_right p3] at H284 ⊢
      have miss : headMatch m a i = false := by simp [headMatch,p3]
      have skip : selected m a i = false := by simp [selected,miss]
      exact advance ha he ok cap good hi cont _ H284
        l.src l.dst l.num l.cur l.idx l.root ptr (h.skip skip (fun _ => valid)) (by rw [usedSame skip];exact l.len)
  exact f272.pre (f276.pre (f280.pre (rest)))

private theorem matchWord2 (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 128 u s → Loop m a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s260 : CPU) (H260 : Ready e (shape a) 260 u s260) (l : Loop m a i s260)
    (ptr : s260.reg 7 = addr (cursor a i)) (h : Scanned m a i s260.mem) (root : s260.reg 5 = addr (blockAt m a i)) (yes : targetMatch m a i = true) (valid : available m a i) (p0 : beacon m a i 0 = blockWord m a i 0) (p1 : beacon m a i 8 = blockWord m a i 8) :
    Runs e m a u s260 (head2Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have brange := blockRange he i
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  obtain ⟨u264,f260,H264⟩ := read (s := s260) ha H260 (by decide) (by unfold lengthOf;decide)
    7 (cursor a i+56) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 30 (by decide) 56 (by change s260.reg 7 + addr 56 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode260 _ _ H260.board)
  have val260 : u64At s260.mem (cursor a i+56+0) = beacon m a i 16 := by exact (h.headFields he cap hi 16 (by decide)).1
  rw [val260] at f260 H264
  let s264 := cpuPut (cpuAdvance s260 4) 30 (addr (beacon m a i 16))
  obtain ⟨u268,f264,H268⟩ := read (s := s264) ha H264 (by decide) (by unfold lengthOf;decide)
    5 (blockAt m a i+16) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 31 (by decide) 16 (by change s264.reg 5 + addr 16 = _;rw [show s264.reg 5 = addr (blockAt m a i) from root,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode264 _ _ H264.board)
  have val264 : u64At s264.mem (blockAt m a i+16+0) = blockWord m a i 16 := by exact (h.headFields he cap hi 16 (by decide)).2
  rw [val264] at f264 H268
  let s268 := cpuPut (cpuAdvance s264 4) 31 (addr (blockWord m a i 16))
  have taken : s268.pc + (32 : BitVec 13).signExtend 64 = pcAt e 300 := by
    rw [show s268.pc = pcAt e 268 from H268.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s268 (br 30 31 32 .BNE) = {s268 with pc := pcAt e (if beacon m a i 16 = blockWord m a i 16 then 272 else 300)} := by
    have eq : (s268.reg 30 ≠ s268.reg 31) ↔ ¬beacon m a i 16 = blockWord m a i 16 := by
      change addr (beacon m a i 16) ≠ addr (blockWord m a i 16) ↔ _;exact not_congr (natEq _ _ (GetCurrentEpoch.u64At_lt ..) (GetCurrentEpoch.u64At_lt ..))
    change (if decide (s268.reg 30 ≠ s268.reg 31) then {s268 with pc := s268.pc + (32 : BitVec 13).signExtend 64} else cpuAdvance s268 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s268 with pc := p}) (advanceAt (s := s268) H268.pc 4)
    · rfl
  obtain ⟨u272,f268,H272⟩ := branch (s := s268) H268 (by decide) (by unfold lengthOf;decide) (br 30 31 32 .BNE)
    (by cases shape a <;> decide) (decode268 _ _ H268.board)
    (retireBne _ s268 H268.agree H268.board 30 31 32 (by decide) (H268.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if beacon m a i 16 = blockWord m a i 16 then 272 else 300) = pc268 at f268 H272
  let s272 := {s268 with pc := pc268}
  change Ready e (shape a) (if beacon m a i 16 = blockWord m a i 16 then 272 else 300) u272 s272 at H272
  have rest : Runs e m a u272 s272 (if beacon m a i 16 = blockWord m a i 16 then head3Log e m a i tail else advanceLog e a i tail) := by
    by_cases p2 : beacon m a i 16 = blockWord m a i 16
    · simp only [ite_eq_left p2] at H272 ⊢
      exact matchWord3 ha he ok cap good hi cont _ H272 ⟨l.src,l.dst,l.num,l.cur,l.idx,l.len,l.root⟩ ptr h root yes valid p0 p1 p2
    · simp only [ite_eq_right p2] at H272 ⊢
      have miss : headMatch m a i = false := by simp [headMatch,p2]
      have skip : selected m a i = false := by simp [selected,miss]
      exact advance ha he ok cap good hi cont _ H272
        l.src l.dst l.num l.cur l.idx l.root ptr (h.skip skip (fun _ => valid)) (by rw [usedSame skip];exact l.len)
  exact f260.pre (f264.pre (f268.pre (rest)))

private theorem matchWord1 (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 128 u s → Loop m a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s248 : CPU) (H248 : Ready e (shape a) 248 u s248) (l : Loop m a i s248)
    (ptr : s248.reg 7 = addr (cursor a i)) (h : Scanned m a i s248.mem) (root : s248.reg 5 = addr (blockAt m a i)) (yes : targetMatch m a i = true) (valid : available m a i) (p0 : beacon m a i 0 = blockWord m a i 0) :
    Runs e m a u s248 (head1Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have brange := blockRange he i
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  obtain ⟨u252,f248,H252⟩ := read (s := s248) ha H248 (by decide) (by unfold lengthOf;decide)
    7 (cursor a i+48) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 30 (by decide) 48 (by change s248.reg 7 + addr 48 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode248 _ _ H248.board)
  have val248 : u64At s248.mem (cursor a i+48+0) = beacon m a i 8 := by exact (h.headFields he cap hi 8 (by decide)).1
  rw [val248] at f248 H252
  let s252 := cpuPut (cpuAdvance s248 4) 30 (addr (beacon m a i 8))
  obtain ⟨u256,f252,H256⟩ := read (s := s252) ha H252 (by decide) (by unfold lengthOf;decide)
    5 (blockAt m a i+8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 31 (by decide) 8 (by change s252.reg 5 + addr 8 = _;rw [show s252.reg 5 = addr (blockAt m a i) from root,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode252 _ _ H252.board)
  have val252 : u64At s252.mem (blockAt m a i+8+0) = blockWord m a i 8 := by exact (h.headFields he cap hi 8 (by decide)).2
  rw [val252] at f252 H256
  let s256 := cpuPut (cpuAdvance s252 4) 31 (addr (blockWord m a i 8))
  have taken : s256.pc + (44 : BitVec 13).signExtend 64 = pcAt e 300 := by
    rw [show s256.pc = pcAt e 256 from H256.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s256 (br 30 31 44 .BNE) = {s256 with pc := pcAt e (if beacon m a i 8 = blockWord m a i 8 then 260 else 300)} := by
    have eq : (s256.reg 30 ≠ s256.reg 31) ↔ ¬beacon m a i 8 = blockWord m a i 8 := by
      change addr (beacon m a i 8) ≠ addr (blockWord m a i 8) ↔ _;exact not_congr (natEq _ _ (GetCurrentEpoch.u64At_lt ..) (GetCurrentEpoch.u64At_lt ..))
    change (if decide (s256.reg 30 ≠ s256.reg 31) then {s256 with pc := s256.pc + (44 : BitVec 13).signExtend 64} else cpuAdvance s256 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s256 with pc := p}) (advanceAt (s := s256) H256.pc 4)
    · rfl
  obtain ⟨u260,f256,H260⟩ := branch (s := s256) H256 (by decide) (by unfold lengthOf;decide) (br 30 31 44 .BNE)
    (by cases shape a <;> decide) (decode256 _ _ H256.board)
    (retireBne _ s256 H256.agree H256.board 30 31 44 (by decide) (H256.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if beacon m a i 8 = blockWord m a i 8 then 260 else 300) = pc256 at f256 H260
  let s260 := {s256 with pc := pc256}
  change Ready e (shape a) (if beacon m a i 8 = blockWord m a i 8 then 260 else 300) u260 s260 at H260
  have rest : Runs e m a u260 s260 (if beacon m a i 8 = blockWord m a i 8 then head2Log e m a i tail else advanceLog e a i tail) := by
    by_cases p1 : beacon m a i 8 = blockWord m a i 8
    · simp only [ite_eq_left p1] at H260 ⊢
      exact matchWord2 ha he ok cap good hi cont _ H260 ⟨l.src,l.dst,l.num,l.cur,l.idx,l.len,l.root⟩ ptr h root yes valid p0 p1
    · simp only [ite_eq_right p1] at H260 ⊢
      have miss : headMatch m a i = false := by simp [headMatch,p1]
      have skip : selected m a i = false := by simp [selected,miss]
      exact advance ha he ok cap good hi cont _ H260
        l.src l.dst l.num l.cur l.idx l.root ptr (h.skip skip (fun _ => valid)) (by rw [usedSame skip];exact l.len)
  exact f248.pre (f252.pre (f256.pre (rest)))

private theorem matchWord0 (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 128 u s → Loop m a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s236 : CPU) (H236 : Ready e (shape a) 236 u s236) (l : Loop m a i s236)
    (ptr : s236.reg 7 = addr (cursor a i)) (h : Scanned m a i s236.mem) (root : s236.reg 5 = addr (blockAt m a i)) (yes : targetMatch m a i = true) (valid : available m a i) :
    Runs e m a u s236 (head0Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have brange := blockRange he i
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  obtain ⟨u240,f236,H240⟩ := read (s := s236) ha H236 (by decide) (by unfold lengthOf;decide)
    7 (cursor a i+40) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 30 (by decide) 40 (by change s236.reg 7 + addr 40 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode236 _ _ H236.board)
  have val236 : u64At s236.mem (cursor a i+40+0) = beacon m a i 0 := by exact (h.headFields he cap hi 0 (by decide)).1
  rw [val236] at f236 H240
  let s240 := cpuPut (cpuAdvance s236 4) 30 (addr (beacon m a i 0))
  obtain ⟨u244,f240,H244⟩ := read (s := s240) ha H240 (by decide) (by unfold lengthOf;decide)
    5 (blockAt m a i+0) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 31 (by decide) 0 (by change s240.reg 5 + addr 0 = _;rw [show s240.reg 5 = addr (blockAt m a i) from root,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode240 _ _ H240.board)
  have val240 : u64At s240.mem (blockAt m a i+0+0) = blockWord m a i 0 := by exact (h.headFields he cap hi 0 (by decide)).2
  rw [val240] at f240 H244
  let s244 := cpuPut (cpuAdvance s240 4) 31 (addr (blockWord m a i 0))
  have taken : s244.pc + (56 : BitVec 13).signExtend 64 = pcAt e 300 := by
    rw [show s244.pc = pcAt e 244 from H244.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s244 (br 30 31 56 .BNE) = {s244 with pc := pcAt e (if beacon m a i 0 = blockWord m a i 0 then 248 else 300)} := by
    have eq : (s244.reg 30 ≠ s244.reg 31) ↔ ¬beacon m a i 0 = blockWord m a i 0 := by
      change addr (beacon m a i 0) ≠ addr (blockWord m a i 0) ↔ _;exact not_congr (natEq _ _ (GetCurrentEpoch.u64At_lt ..) (GetCurrentEpoch.u64At_lt ..))
    change (if decide (s244.reg 30 ≠ s244.reg 31) then {s244 with pc := s244.pc + (56 : BitVec 13).signExtend 64} else cpuAdvance s244 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s244 with pc := p}) (advanceAt (s := s244) H244.pc 4)
    · rfl
  obtain ⟨u248,f244,H248⟩ := branch (s := s244) H244 (by decide) (by unfold lengthOf;decide) (br 30 31 56 .BNE)
    (by cases shape a <;> decide) (decode244 _ _ H244.board)
    (retireBne _ s244 H244.agree H244.board 30 31 56 (by decide) (H244.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if beacon m a i 0 = blockWord m a i 0 then 248 else 300) = pc244 at f244 H248
  let s248 := {s244 with pc := pc244}
  change Ready e (shape a) (if beacon m a i 0 = blockWord m a i 0 then 248 else 300) u248 s248 at H248
  have rest : Runs e m a u248 s248 (if beacon m a i 0 = blockWord m a i 0 then head1Log e m a i tail else advanceLog e a i tail) := by
    by_cases p0 : beacon m a i 0 = blockWord m a i 0
    · simp only [ite_eq_left p0] at H248 ⊢
      exact matchWord1 ha he ok cap good hi cont _ H248 ⟨l.src,l.dst,l.num,l.cur,l.idx,l.len,l.root⟩ ptr h root yes valid p0
    · simp only [ite_eq_right p0] at H248 ⊢
      have miss : headMatch m a i = false := by simp [headMatch,p0]
      have skip : selected m a i = false := by simp [selected,miss]
      exact advance ha he ok cap good hi cont _ H248
        l.src l.dst l.num l.cur l.idx l.root ptr (h.skip skip (fun _ => valid)) (by rw [usedSame skip];exact l.len)
  exact f236.pre (f240.pre (f244.pre (rest)))

private theorem truncMask (x : Addr) (p : Shape) :
    (x <<< (64-GetMatchingHeadAttestations.bits p)) >>> (64-GetMatchingHeadAttestations.bits p) = x &&& addr (slotsPerHistoricalRoot p-1) := by
  rw [show slotsPerHistoricalRoot p = 2^GetMatchingHeadAttestations.bits p by cases p <;> decide]
  have lim : GetMatchingHeadAttestations.bits p ≤ 64 := by cases p <;> decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]
  by_cases h : i < GetMatchingHeadAttestations.bits p
  · simp [show (64 - GetMatchingHeadAttestations.bits p + i) < 64 by omega,h,hi]
  · simp [show ¬(64 - GetMatchingHeadAttestations.bits p + i) < 64 by omega,h]



private theorem atSlot (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 128 u s → Loop m a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s184 : CPU) (H184 : Ready e (shape a) 184 u s184) (l : Loop m a i s184)
    (ptr : s184.reg 7 = addr (cursor a i)) (h : Scanned m a i s184.mem) (yes : targetMatch m a i = true) :
    Runs e m a u s184 (slotLog e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have brange := blockRange he i
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  have hs := a.slot.toNat_lt
  have ht := slotLt m a i
  have al := he.stateAligned
  obtain ⟨u188,f184,H188⟩ := read (s := s184) ha H184 (by decide) (by unfold lengthOf;decide)
    7 (cursor a i+24) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 6 (by decide) 24 (by change s184.reg 7 + addr 24 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode184 _ _ H184.board)
  have val184 : u64At s184.mem (cursor a i+24+0) = slot m a i := by exact h.read he cap (by omega) (by omega) (by omega)
  rw [val184] at f184 H188
  let s188 := cpuPut (cpuAdvance s184 4) 6 (addr (slot m a i))
  obtain ⟨u192,f188,H192⟩ := read (s := s188) ha H188 (by decide) (by unfold lengthOf;decide)
    10 (a.state+48) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 30 (by decide) 48 (by change s188.reg 10 + addr 48 = _;rw [show s188.reg 10 = addr a.state from l.src,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode188 _ _ H188.board)
  have val188 : u64At s188.mem (a.state+48+0) = a.slot.toNat := by change u64At s184.mem _ = _;rw [h.read he cap (by omega) (by omega) (by omega),he.slotEq]
  rw [val188] at f188 H192
  let s192 := cpuPut (cpuAdvance s188 4) 30 (addr (a.slot.toNat))
  have taken : s192.pc + (144 : BitVec 13).signExtend 64 = pcAt e 336 := by
    rw [show s192.pc = pcAt e 192 from H192.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s192 (br 6 30 144 .BGEU) = {s192 with pc := pcAt e (if slot m a i < a.slot.toNat then 196 else 336)} := by
    have eq : ((s192.reg 30).toNat ≤ (s192.reg 6).toNat) ↔ ¬slot m a i < a.slot.toNat := by
      change (addr a.slot.toNat).toNat ≤ (addr (slot m a i)).toNat ↔ _;rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ht];omega
    change (if decide ((s192.reg 30).toNat ≤ (s192.reg 6).toNat) then {s192 with pc := s192.pc + (144 : BitVec 13).signExtend 64} else cpuAdvance s192 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s192 with pc := p}) (advanceAt (s := s192) H192.pc 4)
    · rfl
  obtain ⟨u196,f192,H196⟩ := branch (s := s192) H192 (by decide) (by unfold lengthOf;decide) (br 6 30 144 .BGEU)
    (by cases shape a <;> decide) (decode192 _ _ H192.board)
    (retireBgeu _ s192 H192.agree H192.board 6 30 144 (by decide) (H192.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if slot m a i < a.slot.toNat then 196 else 336) = pc192 at f192 H196
  let s196 := {s192 with pc := pc192}
  change Ready e (shape a) (if slot m a i < a.slot.toNat then 196 else 336) u196 s196 at H196
  have rest : Runs e m a u196 s196 (if slot m a i < a.slot.toNat then
      quiet e 196 :: quiet e 200 :: quiet e 204 :: quiet e 208 :: (if slot m a i+hist a < 2^64 then quiet e 212 :: (if slot m a i+hist a < a.slot.toNat then quiet e 336 :: quiet e 340 :: [] else
        quiet e 216 :: quiet e 220 :: quiet e 224 :: quiet e 228 :: quiet e 232 :: head0Log e m a i tail) else quiet e 344 :: quiet e 348 :: []) else quiet e 336 :: quiet e 340 :: []) := by
    by_cases early : slot m a i < a.slot.toNat
    case neg =>
      simp only [ite_eq_right early] at H196 ⊢
      exact finish ha H196 (status := 2) (by decide) (h.abort he ok cap good hi yes (.inl ⟨rfl,.inl (by omega)⟩)) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 2) rfl (decode336 _ _ H196.board) (decode340 _)
    simp only [ite_eq_left early] at H196 ⊢
    obtain ⟨u200,f196,H200⟩ := setReg (s := s196) H196 (by decide) (by unfold lengthOf;decide) (addi 5 0 1)
      (by cases shape a <;> decide) (decode196 _ _ H196.board) (retireAddi _ _ H196.agree H196.board _ _ _) rfl
      5 (addr 1) (by decide) (rfl)
      (ev := quiet e 196) (Event.mk.injEq .. |>.mpr ⟨H196.pc,H196.sp,rfl,rfl⟩)
    let s200 := cpuPut (cpuAdvance s196 4) 5 (addr 1)
    obtain ⟨u204,f200,H204⟩ := setReg (s := s200) H200 (by decide) (by unfold lengthOf;decide) (shift 5 5 (BitVec.ofNat 6 (bits (shape a))) .SLLI)
      (by cases shape a <;> decide) (decode200 _ _ H200.board) (retireSll _ _ H200.agree H200.board _ _ _) rfl
      5 (addr (hist a)) (by decide) (by unfold hist;cases shape a <;> rfl)
      (ev := quiet e 200) (Event.mk.injEq .. |>.mpr ⟨H200.pc,H200.sp,rfl,rfl⟩)
    let s204 := cpuPut (cpuAdvance s200 4) 5 (addr (hist a))
    obtain ⟨u208,f204,H208⟩ := setReg (s := s204) H204 (by decide) (by unfold lengthOf;decide) (alu 5 6 5 .ADD)
      (by cases shape a <;> decide) (decode204 _ _ H204.board) (retireAdd _ _ H204.agree H204.board _ _ _) rfl
      5 (addr (window m a i)) (by decide) (by change cpuPut _ 5 (addr (slot m a i) + addr (hist a)) = _;rw [window_eq])
      (ev := quiet e 204) (Event.mk.injEq .. |>.mpr ⟨H204.pc,H204.sp,rfl,rfl⟩)
    let s208 := cpuPut (cpuAdvance s204 4) 5 (addr (window m a i))
    have taken : s208.pc + (136 : BitVec 13).signExtend 64 = pcAt e 344 := by
      rw [show s208.pc = pcAt e 208 from H208.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s208 (br 5 6 136 .BLTU) = {s208 with pc := pcAt e (if slot m a i+hist a < 2^64 then 212 else 344)} := by
      have eq : ((s208.reg 5).toNat < (s208.reg 6).toNat) ↔ ¬slot m a i+hist a < 2^64 := by
        change (addr (window m a i)).toNat < (addr (slot m a i)).toNat ↔ _;rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (window_lt ..),Nat.mod_eq_of_lt ht];exact slotCarry ..
      change (if decide ((s208.reg 5).toNat < (s208.reg 6).toNat) then {s208 with pc := s208.pc + (136 : BitVec 13).signExtend 64} else cpuAdvance s208 4) = _
      simp only [decide_eq_true_eq,eq,taken,ite_not]
      split
      · exact congrArg (fun p => {s208 with pc := p}) (advanceAt (s := s208) H208.pc 4)
      · rfl
    obtain ⟨u212,f208,H212⟩ := branch (s := s208) H208 (by decide) (by unfold lengthOf;decide) (br 5 6 136 .BLTU)
      (by cases shape a <;> decide) (decode208 _ _ H208.board)
      (retireBltu _ s208 H208.agree H208.board 5 6 136 (by
        change Sail.BitVec.access (s208.pc + (136 : BitVec 13).signExtend 64) 0 = 0#1
        rw [taken];apply access0_of_mod2
        have := H208.code.aligned
        unfold pcAt
        rw [BitVec.toNat_add,BitVec.toNat_ofNat]
        omega)) rfl _ cpu rfl
    generalize pcAt e (if slot m a i+hist a < 2^64 then 212 else 344) = pc208 at f208 H212
    let s212 := {s208 with pc := pc208}
    change Ready e (shape a) (if slot m a i+hist a < 2^64 then 212 else 344) u212 s212 at H212
    have rest : Runs e m a u212 s212 (if slot m a i+hist a < 2^64 then quiet e 212 :: (if slot m a i+hist a < a.slot.toNat then quiet e 336 :: quiet e 340 :: [] else
          quiet e 216 :: quiet e 220 :: quiet e 224 :: quiet e 228 :: quiet e 232 :: head0Log e m a i tail) else quiet e 344 :: quiet e 348 :: []) := by
      by_cases safe : slot m a i+hist a < 2^64
      case neg =>
        simp only [ite_eq_right safe] at H212 ⊢
        exact finish ha H212 (status := 4) (by decide) (h.abort he ok cap good hi yes (.inr ⟨rfl,early,by omega⟩)) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 4) rfl (decode344 _ _ H212.board) (decode348 _)
      simp only [ite_eq_left safe] at H212 ⊢
      have taken : s212.pc + (124 : BitVec 13).signExtend 64 = pcAt e 336 := by
        rw [show s212.pc = pcAt e 212 from H212.pc,pcAt,BitVec.add_assoc];rfl
      have cpu : cpuStep s212 (br 5 30 124 .BLTU) = {s212 with pc := pcAt e (if slot m a i+hist a < a.slot.toNat then 336 else 216)} := by
        have eq : ((s212.reg 5).toNat < (s212.reg 30).toNat) ↔ slot m a i+hist a < a.slot.toNat := by
          change (addr (window m a i)).toNat < (addr a.slot.toNat).toNat ↔ _;rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (window_lt ..),Nat.mod_eq_of_lt hs,window,Nat.mod_eq_of_lt safe]
        change (if decide ((s212.reg 5).toNat < (s212.reg 30).toNat) then {s212 with pc := s212.pc + (124 : BitVec 13).signExtend 64} else cpuAdvance s212 4) = _
        simp only [decide_eq_true_eq,eq,taken]
        split
        · rfl
        · exact congrArg (fun p => {s212 with pc := p}) (advanceAt (s := s212) H212.pc 4)
      obtain ⟨u216,f212,H216⟩ := branch (s := s212) H212 (by decide) (by unfold lengthOf;decide) (br 5 30 124 .BLTU)
        (by cases shape a <;> decide) (decode212 _ _ H212.board)
        (retireBltu _ s212 H212.agree H212.board 5 30 124 (by
          change Sail.BitVec.access (s212.pc + (124 : BitVec 13).signExtend 64) 0 = 0#1
          rw [taken];apply access0_of_mod2
          have := H212.code.aligned
          unfold pcAt
          rw [BitVec.toNat_add,BitVec.toNat_ofNat]
          omega)) rfl _ cpu rfl
      generalize pcAt e (if slot m a i+hist a < a.slot.toNat then 336 else 216) = pc212 at f212 H216
      let s216 := {s212 with pc := pc212}
      change Ready e (shape a) (if slot m a i+hist a < a.slot.toNat then 336 else 216) u216 s216 at H216
      have rest : Runs e m a u216 s216 (if slot m a i+hist a < a.slot.toNat then quiet e 336 :: quiet e 340 :: [] else
            quiet e 216 :: quiet e 220 :: quiet e 224 :: quiet e 228 :: quiet e 232 :: head0Log e m a i tail) := by
        by_cases old : slot m a i+hist a < a.slot.toNat
        · simp only [ite_eq_left old] at H216 ⊢
          exact finish ha H216 (status := 2) (by decide) (h.abort he ok cap good hi yes (.inl ⟨rfl,.inr ⟨safe,old⟩⟩)) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 2) rfl (decode336 _ _ H216.board) (decode340 _)
        simp only [ite_eq_right old] at H216 ⊢
        obtain ⟨u220,f216,H220⟩ := setReg (s := s216) H216 (by decide) (by unfold lengthOf;decide) (shift 6 6 (BitVec.ofNat 6 (64-bits (shape a))) .SLLI)
          (by cases shape a <;> decide) (decode216 _ _ H216.board) (retireSll _ _ H216.agree H216.board _ _ _) rfl
          6 (addr (slot m a i) <<< (64-GetMatchingHeadAttestations.bits (shape a))) (by decide) (by cases shape a <;> rfl)
          (ev := quiet e 216) (Event.mk.injEq .. |>.mpr ⟨H216.pc,H216.sp,rfl,rfl⟩)
        let s220 := cpuPut (cpuAdvance s216 4) 6 (addr (slot m a i) <<< (64-GetMatchingHeadAttestations.bits (shape a)))
        obtain ⟨u224,f220,H224⟩ := setReg (s := s220) H220 (by decide) (by unfold lengthOf;decide) (shift 6 6 (BitVec.ofNat 6 (64-bits (shape a))) .SRLI)
          (by cases shape a <;> decide) (decode220 _ _ H220.board) (retireSrl _ _ H220.agree H220.board _ _ _) rfl
          6 (addr (slot m a i % hist a)) (by decide) (by
            have eq : ∀ p, cpuStep s220 (shift 6 6 (BitVec.ofNat 6 (64-GetMatchingHeadAttestations.bits p)) .SRLI) =
                cpuPut (cpuAdvance s220 4) 6 (s220.reg 6 >>> (64-GetMatchingHeadAttestations.bits p)) := by intro p;cases p <;> rfl
            rw [eq,show s220.reg 6 = addr (slot m a i) <<< (64-GetMatchingHeadAttestations.bits (shape a)) from rfl,truncMask,show slotsPerHistoricalRoot (shape a) = hist a from rfl,maskedSlot])
          (ev := quiet e 220) (Event.mk.injEq .. |>.mpr ⟨H220.pc,H220.sp,rfl,rfl⟩)
        let s224 := cpuPut (cpuAdvance s220 4) 6 (addr (slot m a i % hist a))
        obtain ⟨u228,f224,H228⟩ := setReg (s := s224) H224 (by decide) (by unfold lengthOf;decide) (shift 6 6 5 .SLLI)
          (by cases shape a <;> decide) (decode224 _ _ H224.board) (retireSll _ _ H224.agree H224.board _ _ _) rfl
          6 (addr (32*(slot m a i % hist a))) (by decide) (by change cpuPut _ 6 (addr (slot m a i % hist a) <<< 5) = _;rw [blockShift])
          (ev := quiet e 224) (Event.mk.injEq .. |>.mpr ⟨H224.pc,H224.sp,rfl,rfl⟩)
        let s228 := cpuPut (cpuAdvance s224 4) 6 (addr (32*(slot m a i % hist a)))
        obtain ⟨u232,f228,H232⟩ := setReg (s := s228) H228 (by decide) (by unfold lengthOf;decide) (addi 5 10 184)
          (by cases shape a <;> decide) (decode228 _ _ H228.board) (retireAddi _ _ H228.agree H228.board _ _ _) rfl
          5 (addr (a.state+184)) (by decide) (by change cpuPut _ 5 (s228.reg 10 + addr 184) = _;rw [show s228.reg 10 = addr a.state from l.src,← BitVec.ofNat_add])
          (ev := quiet e 228) (Event.mk.injEq .. |>.mpr ⟨H228.pc,H228.sp,rfl,rfl⟩)
        let s232 := cpuPut (cpuAdvance s228 4) 5 (addr (a.state+184))
        obtain ⟨u236,f232,H236⟩ := setReg (s := s232) H232 (by decide) (by unfold lengthOf;decide) (alu 5 5 6 .ADD)
          (by cases shape a <;> decide) (decode232 _ _ H232.board) (retireAdd _ _ H232.agree H232.board _ _ _) rfl
          5 (addr (blockAt m a i)) (by decide) (by change cpuPut _ 5 (addr (a.state+184) + addr (32*(slot m a i % hist a))) = _;rw [← BitVec.ofNat_add];rfl)
          (ev := quiet e 232) (Event.mk.injEq .. |>.mpr ⟨H232.pc,H232.sp,rfl,rfl⟩)
        let s236 := cpuPut (cpuAdvance s232 4) 5 (addr (blockAt m a i))
        have rest := matchWord0 ha he ok cap good hi cont _ H236 ⟨l.src,l.dst,l.num,l.cur,l.idx,l.len,l.root⟩ ptr h rfl yes ⟨early,safe,by omega⟩
        exact f216.pre (f220.pre (f224.pre (f228.pre (f232.pre (rest)))))
      exact f212.pre (rest)
    exact f196.pre (f200.pre (f204.pre (f208.pre (rest))))
  exact f184.pre (f188.pre (f192.pre (rest)))

private theorem compare3 (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 128 u s → Loop m a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s172 : CPU) (H172 : Ready e (shape a) 172 u s172) (l : Loop m a i s172)
    (ptr : s172.reg 7 = addr (cursor a i)) (h : Scanned m a i s172.mem) (p0 : left m a i 0 = right m a 0) (p1 : left m a i 8 = right m a 8) (p2 : left m a i 16 = right m a 16) :
    Runs e m a u s172 (test3Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have brange := blockRange he i
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  obtain ⟨u176,f172,H176⟩ := read (s := s172) ha H172 (by decide) (by unfold lengthOf;decide)
    7 (cursor a i+144) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 30 (by decide) 144 (by change s172.reg 7 + addr 144 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode172 _ _ H172.board)
  have val172 : u64At s172.mem (cursor a i+144+0) = left m a i 24 := by exact (h.fields he cap hi 24 (by decide)).1
  rw [val172] at f172 H176
  let s176 := cpuPut (cpuAdvance s172 4) 30 (addr (left m a i 24))
  obtain ⟨u180,f176,H180⟩ := read (s := s176) ha H176 (by decide) (by unfold lengthOf;decide)
    29 (rootAt a+24) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 31 (by decide) 24 (by change s176.reg 29 + addr 24 = _;rw [show s176.reg 29 = addr (rootAt a) from l.root,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode176 _ _ H176.board)
  have val176 : u64At s176.mem (rootAt a+24+0) = right m a 24 := by exact (h.fields he cap hi 24 (by decide)).2
  rw [val176] at f176 H180
  let s180 := cpuPut (cpuAdvance s176 4) 31 (addr (right m a 24))
  have taken : s180.pc + (120 : BitVec 13).signExtend 64 = pcAt e 300 := by
    rw [show s180.pc = pcAt e 180 from H180.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s180 (br 30 31 120 .BNE) = {s180 with pc := pcAt e (if left m a i 24 = right m a 24 then 184 else 300)} := by
    have eq : (s180.reg 30 ≠ s180.reg 31) ↔ ¬left m a i 24 = right m a 24 := by
      change addr (left m a i 24) ≠ addr (right m a 24) ↔ _;exact not_congr (natEq _ _ (GetCurrentEpoch.u64At_lt ..) (GetCurrentEpoch.u64At_lt ..))
    change (if decide (s180.reg 30 ≠ s180.reg 31) then {s180 with pc := s180.pc + (120 : BitVec 13).signExtend 64} else cpuAdvance s180 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s180 with pc := p}) (advanceAt (s := s180) H180.pc 4)
    · rfl
  obtain ⟨u184,f180,H184⟩ := branch (s := s180) H180 (by decide) (by unfold lengthOf;decide) (br 30 31 120 .BNE)
    (by cases shape a <;> decide) (decode180 _ _ H180.board)
    (retireBne _ s180 H180.agree H180.board 30 31 120 (by decide) (H180.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if left m a i 24 = right m a 24 then 184 else 300) = pc180 at f180 H184
  let s184 := {s180 with pc := pc180}
  change Ready e (shape a) (if left m a i 24 = right m a 24 then 184 else 300) u184 s184 at H184
  have rest : Runs e m a u184 s184 (if left m a i 24 = right m a 24 then slotLog e m a i tail else advanceLog e a i tail) := by
    by_cases p3 : left m a i 24 = right m a 24
    · simp only [ite_eq_left p3] at H184 ⊢
      exact atSlot ha he ok cap good hi cont _ H184 ⟨l.src,l.dst,l.num,l.cur,l.idx,l.len,l.root⟩ ptr h (by unfold targetMatch GetMatchingTargetAttestations.selected;exact decide_eq_true ⟨p0,p1,p2,p3⟩)
    · simp only [ite_eq_right p3] at H184 ⊢
      have miss : targetMatch m a i = false := by simp [targetMatch,GetMatchingTargetAttestations.selected,p3]
      have skip : selected m a i = false := by simp [selected,miss]
      exact advance ha he ok cap good hi cont _ H184
        l.src l.dst l.num l.cur l.idx l.root ptr (h.skip skip (by simp [miss])) (by rw [usedSame skip];exact l.len)
  exact f172.pre (f176.pre (f180.pre (rest)))

private theorem compare2 (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 128 u s → Loop m a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s160 : CPU) (H160 : Ready e (shape a) 160 u s160) (l : Loop m a i s160)
    (ptr : s160.reg 7 = addr (cursor a i)) (h : Scanned m a i s160.mem) (p0 : left m a i 0 = right m a 0) (p1 : left m a i 8 = right m a 8) :
    Runs e m a u s160 (test2Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have brange := blockRange he i
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  obtain ⟨u164,f160,H164⟩ := read (s := s160) ha H160 (by decide) (by unfold lengthOf;decide)
    7 (cursor a i+136) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 30 (by decide) 136 (by change s160.reg 7 + addr 136 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode160 _ _ H160.board)
  have val160 : u64At s160.mem (cursor a i+136+0) = left m a i 16 := by exact (h.fields he cap hi 16 (by decide)).1
  rw [val160] at f160 H164
  let s164 := cpuPut (cpuAdvance s160 4) 30 (addr (left m a i 16))
  obtain ⟨u168,f164,H168⟩ := read (s := s164) ha H164 (by decide) (by unfold lengthOf;decide)
    29 (rootAt a+16) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 31 (by decide) 16 (by change s164.reg 29 + addr 16 = _;rw [show s164.reg 29 = addr (rootAt a) from l.root,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode164 _ _ H164.board)
  have val164 : u64At s164.mem (rootAt a+16+0) = right m a 16 := by exact (h.fields he cap hi 16 (by decide)).2
  rw [val164] at f164 H168
  let s168 := cpuPut (cpuAdvance s164 4) 31 (addr (right m a 16))
  have taken : s168.pc + (132 : BitVec 13).signExtend 64 = pcAt e 300 := by
    rw [show s168.pc = pcAt e 168 from H168.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s168 (br 30 31 132 .BNE) = {s168 with pc := pcAt e (if left m a i 16 = right m a 16 then 172 else 300)} := by
    have eq : (s168.reg 30 ≠ s168.reg 31) ↔ ¬left m a i 16 = right m a 16 := by
      change addr (left m a i 16) ≠ addr (right m a 16) ↔ _;exact not_congr (natEq _ _ (GetCurrentEpoch.u64At_lt ..) (GetCurrentEpoch.u64At_lt ..))
    change (if decide (s168.reg 30 ≠ s168.reg 31) then {s168 with pc := s168.pc + (132 : BitVec 13).signExtend 64} else cpuAdvance s168 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s168 with pc := p}) (advanceAt (s := s168) H168.pc 4)
    · rfl
  obtain ⟨u172,f168,H172⟩ := branch (s := s168) H168 (by decide) (by unfold lengthOf;decide) (br 30 31 132 .BNE)
    (by cases shape a <;> decide) (decode168 _ _ H168.board)
    (retireBne _ s168 H168.agree H168.board 30 31 132 (by decide) (H168.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if left m a i 16 = right m a 16 then 172 else 300) = pc168 at f168 H172
  let s172 := {s168 with pc := pc168}
  change Ready e (shape a) (if left m a i 16 = right m a 16 then 172 else 300) u172 s172 at H172
  have rest : Runs e m a u172 s172 (if left m a i 16 = right m a 16 then test3Log e m a i tail else advanceLog e a i tail) := by
    by_cases p2 : left m a i 16 = right m a 16
    · simp only [ite_eq_left p2] at H172 ⊢
      exact compare3 ha he ok cap good hi cont _ H172 ⟨l.src,l.dst,l.num,l.cur,l.idx,l.len,l.root⟩ ptr h p0 p1 p2
    · simp only [ite_eq_right p2] at H172 ⊢
      have miss : targetMatch m a i = false := by simp [targetMatch,GetMatchingTargetAttestations.selected,p2]
      have skip : selected m a i = false := by simp [selected,miss]
      exact advance ha he ok cap good hi cont _ H172
        l.src l.dst l.num l.cur l.idx l.root ptr (h.skip skip (by simp [miss])) (by rw [usedSame skip];exact l.len)
  exact f160.pre (f164.pre (f168.pre (rest)))

private theorem compare1 (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 128 u s → Loop m a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s148 : CPU) (H148 : Ready e (shape a) 148 u s148) (l : Loop m a i s148)
    (ptr : s148.reg 7 = addr (cursor a i)) (h : Scanned m a i s148.mem) (p0 : left m a i 0 = right m a 0) :
    Runs e m a u s148 (test1Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have brange := blockRange he i
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  obtain ⟨u152,f148,H152⟩ := read (s := s148) ha H148 (by decide) (by unfold lengthOf;decide)
    7 (cursor a i+128) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 30 (by decide) 128 (by change s148.reg 7 + addr 128 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode148 _ _ H148.board)
  have val148 : u64At s148.mem (cursor a i+128+0) = left m a i 8 := by exact (h.fields he cap hi 8 (by decide)).1
  rw [val148] at f148 H152
  let s152 := cpuPut (cpuAdvance s148 4) 30 (addr (left m a i 8))
  obtain ⟨u156,f152,H156⟩ := read (s := s152) ha H152 (by decide) (by unfold lengthOf;decide)
    29 (rootAt a+8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 31 (by decide) 8 (by change s152.reg 29 + addr 8 = _;rw [show s152.reg 29 = addr (rootAt a) from l.root,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode152 _ _ H152.board)
  have val152 : u64At s152.mem (rootAt a+8+0) = right m a 8 := by exact (h.fields he cap hi 8 (by decide)).2
  rw [val152] at f152 H156
  let s156 := cpuPut (cpuAdvance s152 4) 31 (addr (right m a 8))
  have taken : s156.pc + (144 : BitVec 13).signExtend 64 = pcAt e 300 := by
    rw [show s156.pc = pcAt e 156 from H156.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s156 (br 30 31 144 .BNE) = {s156 with pc := pcAt e (if left m a i 8 = right m a 8 then 160 else 300)} := by
    have eq : (s156.reg 30 ≠ s156.reg 31) ↔ ¬left m a i 8 = right m a 8 := by
      change addr (left m a i 8) ≠ addr (right m a 8) ↔ _;exact not_congr (natEq _ _ (GetCurrentEpoch.u64At_lt ..) (GetCurrentEpoch.u64At_lt ..))
    change (if decide (s156.reg 30 ≠ s156.reg 31) then {s156 with pc := s156.pc + (144 : BitVec 13).signExtend 64} else cpuAdvance s156 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s156 with pc := p}) (advanceAt (s := s156) H156.pc 4)
    · rfl
  obtain ⟨u160,f156,H160⟩ := branch (s := s156) H156 (by decide) (by unfold lengthOf;decide) (br 30 31 144 .BNE)
    (by cases shape a <;> decide) (decode156 _ _ H156.board)
    (retireBne _ s156 H156.agree H156.board 30 31 144 (by decide) (H156.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if left m a i 8 = right m a 8 then 160 else 300) = pc156 at f156 H160
  let s160 := {s156 with pc := pc156}
  change Ready e (shape a) (if left m a i 8 = right m a 8 then 160 else 300) u160 s160 at H160
  have rest : Runs e m a u160 s160 (if left m a i 8 = right m a 8 then test2Log e m a i tail else advanceLog e a i tail) := by
    by_cases p1 : left m a i 8 = right m a 8
    · simp only [ite_eq_left p1] at H160 ⊢
      exact compare2 ha he ok cap good hi cont _ H160 ⟨l.src,l.dst,l.num,l.cur,l.idx,l.len,l.root⟩ ptr h p0 p1
    · simp only [ite_eq_right p1] at H160 ⊢
      have miss : targetMatch m a i = false := by simp [targetMatch,GetMatchingTargetAttestations.selected,p1]
      have skip : selected m a i = false := by simp [selected,miss]
      exact advance ha he ok cap good hi cont _ H160
        l.src l.dst l.num l.cur l.idx l.root ptr (h.skip skip (by simp [miss])) (by rw [usedSame skip];exact l.len)
  exact f148.pre (f152.pre (f156.pre (rest)))

private theorem compare0 (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 128 u s → Loop m a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s136 : CPU) (H136 : Ready e (shape a) 136 u s136) (l : Loop m a i s136)
    (ptr : s136.reg 7 = addr (cursor a i)) (h : Scanned m a i s136.mem) :
    Runs e m a u s136 (test0Log e m a i tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have brange := blockRange he i
  have hr := rootRange he
  have hn := he.num
  have hu := usedBound m a i
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  obtain ⟨u140,f136,H140⟩ := read (s := s136) ha H136 (by decide) (by unfold lengthOf;decide)
    7 (cursor a i+120) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 30 (by decide) 120 (by change s136.reg 7 + addr 120 = _;rw [ptr,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode136 _ _ H136.board)
  have val136 : u64At s136.mem (cursor a i+120+0) = left m a i 0 := by exact (h.fields he cap hi 0 (by decide)).1
  rw [val136] at f136 H140
  let s140 := cpuPut (cpuAdvance s136 4) 30 (addr (left m a i 0))
  obtain ⟨u144,f140,H144⟩ := read (s := s140) ha H140 (by decide) (by unfold lengthOf;decide)
    29 (rootAt a+0) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 31 (by decide) 0 (by change s140.reg 29 + addr 0 = _;rw [show s140.reg 29 = addr (rootAt a) from l.root,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode140 _ _ H140.board)
  have val140 : u64At s140.mem (rootAt a+0+0) = right m a 0 := by exact (h.fields he cap hi 0 (by decide)).2
  rw [val140] at f140 H144
  let s144 := cpuPut (cpuAdvance s140 4) 31 (addr (right m a 0))
  have taken : s144.pc + (156 : BitVec 13).signExtend 64 = pcAt e 300 := by
    rw [show s144.pc = pcAt e 144 from H144.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s144 (br 30 31 156 .BNE) = {s144 with pc := pcAt e (if left m a i 0 = right m a 0 then 148 else 300)} := by
    have eq : (s144.reg 30 ≠ s144.reg 31) ↔ ¬left m a i 0 = right m a 0 := by
      change addr (left m a i 0) ≠ addr (right m a 0) ↔ _;exact not_congr (natEq _ _ (GetCurrentEpoch.u64At_lt ..) (GetCurrentEpoch.u64At_lt ..))
    change (if decide (s144.reg 30 ≠ s144.reg 31) then {s144 with pc := s144.pc + (156 : BitVec 13).signExtend 64} else cpuAdvance s144 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s144 with pc := p}) (advanceAt (s := s144) H144.pc 4)
    · rfl
  obtain ⟨u148,f144,H148⟩ := branch (s := s144) H144 (by decide) (by unfold lengthOf;decide) (br 30 31 156 .BNE)
    (by cases shape a <;> decide) (decode144 _ _ H144.board)
    (retireBne _ s144 H144.agree H144.board 30 31 156 (by decide) (H144.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if left m a i 0 = right m a 0 then 148 else 300) = pc144 at f144 H148
  let s148 := {s144 with pc := pc144}
  change Ready e (shape a) (if left m a i 0 = right m a 0 then 148 else 300) u148 s148 at H148
  have rest : Runs e m a u148 s148 (if left m a i 0 = right m a 0 then test1Log e m a i tail else advanceLog e a i tail) := by
    by_cases p0 : left m a i 0 = right m a 0
    · simp only [ite_eq_left p0] at H148 ⊢
      exact compare1 ha he ok cap good hi cont _ H148 ⟨l.src,l.dst,l.num,l.cur,l.idx,l.len,l.root⟩ ptr h p0
    · simp only [ite_eq_right p0] at H148 ⊢
      have miss : targetMatch m a i = false := by simp [targetMatch,GetMatchingTargetAttestations.selected,p0]
      have skip : selected m a i = false := by simp [selected,miss]
      exact advance ha he ok cap good hi cont _ H148
        l.src l.dst l.num l.cur l.idx l.root ptr (h.skip skip (by simp [miss])) (by rw [usedSame skip];exact l.len)
  exact f136.pre (f140.pre (f144.pre (rest)))

private theorem scanLoop (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a)
    (n i : Nat) (count : i+n = a.count)
    (s128 : CPU) (H128 : Ready e (shape a) 128 u s128) (l : Loop m a i s128)
    (h : Scanned m a i s128.mem) : Runs e m a u s128 (loopLog e m a i n) := by
  induction n generalizing i u s128 with
  | zero =>
    have hn := he.num
    have taken : s128.pc + (188 : BitVec 13).signExtend 64 = pcAt e 316 := by
      rw [show s128.pc = pcAt e 128 from H128.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s128 (br 17 15 188 .BGEU) = {s128 with pc := pcAt e (if i < a.count then 132 else 316)} := by
      have eq : ((s128.reg 15).toNat ≤ (s128.reg 17).toNat) ↔ ¬i < a.count := by
        rw [l.idx,l.num,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.count < 2^64),Nat.mod_eq_of_lt (by omega)];omega
      change (if decide ((s128.reg 15).toNat ≤ (s128.reg 17).toNat) then {s128 with pc := s128.pc + (188 : BitVec 13).signExtend 64} else cpuAdvance s128 4) = _
      simp only [decide_eq_true_eq,eq,taken,ite_not]
      split
      · exact congrArg (fun p => {s128 with pc := p}) (advanceAt (s := s128) H128.pc 4)
      · rfl
    obtain ⟨u132,f128,H132⟩ := branch (s := s128) H128 (by decide) (by unfold lengthOf;decide) (br 17 15 188 .BGEU)
      (by cases shape a <;> decide) (decode128 _ _ H128.board)
      (retireBgeu _ s128 H128.agree H128.board 17 15 188 (by decide) (H128.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
    generalize pcAt e (if i < a.count then 132 else 316) = pc128 at f128 H132
    let s132 := {s128 with pc := pc128}
    change Ready e (shape a) (if i < a.count then 132 else 316) u132 s132 at H132
    rw [ite_eq_right (by omega)] at H132
    have eq : i = a.count := by omega
    subst i
    exact f128.pre (publishList ha he ok cap good _ H132 h l.dst l.len)
  | succ n ih =>
    have hn := he.num
    have taken : s128.pc + (188 : BitVec 13).signExtend 64 = pcAt e 316 := by
      rw [show s128.pc = pcAt e 128 from H128.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s128 (br 17 15 188 .BGEU) = {s128 with pc := pcAt e (if i < a.count then 132 else 316)} := by
      have eq : ((s128.reg 15).toNat ≤ (s128.reg 17).toNat) ↔ ¬i < a.count := by
        rw [l.idx,l.num,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.count < 2^64),Nat.mod_eq_of_lt (by omega)];omega
      change (if decide ((s128.reg 15).toNat ≤ (s128.reg 17).toNat) then {s128 with pc := s128.pc + (188 : BitVec 13).signExtend 64} else cpuAdvance s128 4) = _
      simp only [decide_eq_true_eq,eq,taken,ite_not]
      split
      · exact congrArg (fun p => {s128 with pc := p}) (advanceAt (s := s128) H128.pc 4)
      · rfl
    obtain ⟨u132,f128,H132⟩ := branch (s := s128) H128 (by decide) (by unfold lengthOf;decide) (br 17 15 188 .BGEU)
      (by cases shape a <;> decide) (decode128 _ _ H128.board)
      (retireBgeu _ s128 H128.agree H128.board 17 15 188 (by decide) (H128.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
    generalize pcAt e (if i < a.count then 132 else 316) = pc128 at f128 H132
    let s132 := {s128 with pc := pc128}
    change Ready e (shape a) (if i < a.count then 132 else 316) u132 s132 at H132
    have hi : i < a.count := by omega
    rw [ite_eq_left hi] at H132
    obtain ⟨u136,f132,H136⟩ := setReg (s := s132) H132 (by decide) (by unfold lengthOf;decide) (alu 7 10 16 .ADD)
      (by cases shape a <;> decide) (decode132 _ _ H132.board) (retireAdd _ _ H132.agree H132.board _ _ _) rfl
      7 (addr (cursor a i)) (by decide) (by
        change cpuPut _ 7 (s132.reg 10 + s132.reg 16) = _
        rw [show s132.reg 10 = addr a.state from l.src,show s132.reg 16 = addr (pos a i) from l.cur,← BitVec.ofNat_add];rfl)
      (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
    let s136 := cpuPut (cpuAdvance s132 4) 7 (addr (cursor a i))
    have rest := compare0 ha he ok cap good hi (fun _ s hs => ih (i+1) (by omega) s hs) _ H136 ⟨l.src,l.dst,l.num,l.cur,l.idx,l.len,l.root⟩ rfl h
    exact f128.pre (f132.pre (rest))

private theorem lookup (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (ne : a.count ≠ 0)
    (s72 : CPU) (H72 : Ready e (shape a) 72 u s72) (mem : s72.mem = m)
    (x10 : s72.reg 10 = addr a.state) (x12 : s72.reg 12 = addr a.out)
    (x14 : s72.reg 14 = addr (headAt a)) (x15 : s72.reg 15 = addr a.count)
    (x6 : s72.reg 6 = addr a.query.toNat) (x28 : s72.reg 28 = 0) :
    Runs e m a u s72 (lookupLog e m a) := by
  have hb := he.bounds
  have align := he.stateAligned
  have al := he.outAligned
  have hn := he.num
  have ha8 : headAt a % 8 = 0 := by
    have : curRef (shape a) % 8 = 0 := by cases shape a <;> decide
    unfold headAt curHead;split <;> omega
  have hf := recent ok
  have hs := a.slot.toNat_lt
  obtain ⟨u76,f72,H76⟩ := setReg (s := s72) H72 (by decide) (by unfold lengthOf;decide) (shift 6 6 (BitVec.ofNat 6 (log2SlotsPerEpoch (shape a))) .SLLI)
    (by cases shape a <;> decide) (decode72 _ _ H72.board) (retireSll _ _ H72.agree H72.board _ _ _) rfl
    6 (addr (first a)) (by decide) (by
      have eq : ∀ p, cpuStep s72 (shift 6 6 (BitVec.ofNat 6 (log2SlotsPerEpoch p)) .SLLI) =
          cpuPut (cpuAdvance s72 4) 6 (s72.reg 6 <<< log2SlotsPerEpoch p) := by intro p;cases p <;> rfl
      rw [eq,x6,scaledSlot])
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 6 (addr (first a))
  obtain ⟨u80,f76,H80⟩ := read (s := s76) ha H76 (by decide) (by unfold lengthOf;decide)
    10 (a.state+48) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 7 (by decide) 48 (by change s76.reg 10 + addr 48 = _;rw [show s76.reg 10 = addr a.state from x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode76 _ _ H76.board)
  have val76 : u64At s76.mem (a.state+48+0) = a.slot.toNat := by change u64At s72.mem _ = _;rw [mem];exact he.slotEq
  rw [val76] at f76 H80
  let s80 := cpuPut (cpuAdvance s76 4) 7 (addr (a.slot.toNat))
  have taken : s80.pc + (256 : BitVec 13).signExtend 64 = pcAt e 336 := by
    rw [show s80.pc = pcAt e 80 from H80.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s80 (br 6 7 256 .BGEU) = {s80 with pc := pcAt e (if first a < a.slot.toNat then 84 else 336)} := by
    have eq : ((s80.reg 7).toNat ≤ (s80.reg 6).toNat) ↔ ¬first a < a.slot.toNat := by
      change (addr a.slot.toNat).toNat ≤ (addr (first a)).toNat ↔ _;rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hf.2.2];omega
    change (if decide ((s80.reg 7).toNat ≤ (s80.reg 6).toNat) then {s80 with pc := s80.pc + (256 : BitVec 13).signExtend 64} else cpuAdvance s80 4) = _
    simp only [decide_eq_true_eq,eq,taken,ite_not]
    split
    · exact congrArg (fun p => {s80 with pc := p}) (advanceAt (s := s80) H80.pc 4)
    · rfl
  obtain ⟨u84,f80,H84⟩ := branch (s := s80) H80 (by decide) (by unfold lengthOf;decide) (br 6 7 256 .BGEU)
    (by cases shape a <;> decide) (decode80 _ _ H80.board)
    (retireBgeu _ s80 H80.agree H80.board 6 7 256 (by decide) (H80.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if first a < a.slot.toNat then 84 else 336) = pc80 at f80 H84
  let s84 := {s80 with pc := pc80}
  change Ready e (shape a) (if first a < a.slot.toNat then 84 else 336) u84 s84 at H84
  have rest : Runs e m a u84 s84 (if first a < a.slot.toNat then
      quiet e 84 :: quiet e 88 :: quiet e 92 :: quiet e 96 :: (if first a+hist a < 2^64 then quiet e 100 :: quiet e 104 :: quiet e 108 :: quiet e 112 :: quiet e 116 :: readLog e 120 (headAt a) :: quiet e 124 :: loopLog e m a 0 a.count
        else quiet e 344 :: quiet e 348 :: []) else quiet e 336 :: quiet e 340 :: []) := by
    by_cases earlier : first a < a.slot.toNat
    case neg =>
      simp only [ite_eq_right earlier] at H84 ⊢
      exact finish ha H84 (status := 2) (by decide) (by change Post m a 2 s72.mem;rw [mem];exact unavailable he ok cap ne earlier) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 2) rfl (decode336 _ _ H84.board) (decode340 _)
    simp only [ite_eq_left earlier] at H84 ⊢
    obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide) (by unfold lengthOf;decide) (addi 5 0 1)
      (by cases shape a <;> decide) (decode84 _ _ H84.board) (retireAddi _ _ H84.agree H84.board _ _ _) rfl
      5 (addr 1) (by decide) (rfl)
      (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
    let s88 := cpuPut (cpuAdvance s84 4) 5 (addr 1)
    obtain ⟨u92,f88,H92⟩ := setReg (s := s88) H88 (by decide) (by unfold lengthOf;decide) (shift 5 5 (BitVec.ofNat 6 (bits (shape a))) .SLLI)
      (by cases shape a <;> decide) (decode88 _ _ H88.board) (retireSll _ _ H88.agree H88.board _ _ _) rfl
      5 (addr (hist a)) (by decide) (by unfold hist;cases shape a <;> rfl)
      (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
    let s92 := cpuPut (cpuAdvance s88 4) 5 (addr (hist a))
    obtain ⟨u96,f92,H96⟩ := setReg (s := s92) H92 (by decide) (by unfold lengthOf;decide) (alu 5 6 5 .ADD)
      (by cases shape a <;> decide) (decode92 _ _ H92.board) (retireAdd _ _ H92.agree H92.board _ _ _) rfl
      5 (addr (sum a)) (by decide) (by change cpuPut _ 5 (addr (first a) + addr (hist a)) = _;rw [sum_eq])
      (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
    let s96 := cpuPut (cpuAdvance s92 4) 5 (addr (sum a))
    have taken : s96.pc + (248 : BitVec 13).signExtend 64 = pcAt e 344 := by
      rw [show s96.pc = pcAt e 96 from H96.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s96 (br 5 6 248 .BLTU) = {s96 with pc := pcAt e (if first a+hist a < 2^64 then 100 else 344)} := by
      have eq : ((s96.reg 5).toNat < (s96.reg 6).toNat) ↔ ¬first a+hist a < 2^64 := by
        change (addr (sum a)).toNat < (addr (first a)).toNat ↔ _;rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sum_lt a),Nat.mod_eq_of_lt hf.2.2];exact carry ok
      change (if decide ((s96.reg 5).toNat < (s96.reg 6).toNat) then {s96 with pc := s96.pc + (248 : BitVec 13).signExtend 64} else cpuAdvance s96 4) = _
      simp only [decide_eq_true_eq,eq,taken,ite_not]
      split
      · exact congrArg (fun p => {s96 with pc := p}) (advanceAt (s := s96) H96.pc 4)
      · rfl
    obtain ⟨u100,f96,H100⟩ := branch (s := s96) H96 (by decide) (by unfold lengthOf;decide) (br 5 6 248 .BLTU)
      (by cases shape a <;> decide) (decode96 _ _ H96.board)
      (retireBltu _ s96 H96.agree H96.board 5 6 248 (by
        change Sail.BitVec.access (s96.pc + (248 : BitVec 13).signExtend 64) 0 = 0#1
        rw [taken];apply access0_of_mod2
        have := H96.code.aligned
        unfold pcAt
        rw [BitVec.toNat_add,BitVec.toNat_ofNat]
        omega)) rfl _ cpu rfl
    generalize pcAt e (if first a+hist a < 2^64 then 100 else 344) = pc96 at f96 H100
    let s100 := {s96 with pc := pc96}
    change Ready e (shape a) (if first a+hist a < 2^64 then 100 else 344) u100 s100 at H100
    have rest : Runs e m a u100 s100 (if first a+hist a < 2^64 then
        quiet e 100 :: quiet e 104 :: quiet e 108 :: quiet e 112 :: quiet e 116 :: readLog e 120 (headAt a) :: quiet e 124 :: loopLog e m a 0 a.count else quiet e 344 :: quiet e 348 :: []) := by
      by_cases safe : first a+hist a < 2^64
      case neg =>
        simp only [ite_eq_right safe] at H100 ⊢
        exact finish ha H100 (status := 4) (by decide) (by change Post m a 4 s72.mem;rw [mem];exact overflow he ok cap ne earlier safe) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 4) rfl (decode344 _ _ H100.board) (decode348 _)
      simp only [ite_eq_left safe] at H100 ⊢
      obtain ⟨u104,f100,H104⟩ := setReg (s := s100) H100 (by decide) (by unfold lengthOf;decide) (shift 6 6 (BitVec.ofNat 6 (64-bits (shape a))) .SLLI)
        (by cases shape a <;> decide) (decode100 _ _ H100.board) (retireSll _ _ H100.agree H100.board _ _ _) rfl
        6 (addr (first a) <<< (64-GetMatchingHeadAttestations.bits (shape a))) (by decide) (by cases shape a <;> rfl)
        (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
      let s104 := cpuPut (cpuAdvance s100 4) 6 (addr (first a) <<< (64-GetMatchingHeadAttestations.bits (shape a)))
      obtain ⟨u108,f104,H108⟩ := setReg (s := s104) H104 (by decide) (by unfold lengthOf;decide) (shift 6 6 (BitVec.ofNat 6 (64-bits (shape a))) .SRLI)
        (by cases shape a <;> decide) (decode104 _ _ H104.board) (retireSrl _ _ H104.agree H104.board _ _ _) rfl
        6 (addr (first a % hist a)) (by decide) (by
          have eq : ∀ p, cpuStep s104 (shift 6 6 (BitVec.ofNat 6 (64-GetMatchingHeadAttestations.bits p)) .SRLI) =
              cpuPut (cpuAdvance s104 4) 6 (s104.reg 6 >>> (64-GetMatchingHeadAttestations.bits p)) := by intro p;cases p <;> rfl
          rw [eq,show s104.reg 6 = addr (first a) <<< (64-GetMatchingHeadAttestations.bits (shape a)) from rfl,truncMask,show slotsPerHistoricalRoot (shape a) = hist a from rfl,masked ok])
        (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
      let s108 := cpuPut (cpuAdvance s104 4) 6 (addr (first a % hist a))
      obtain ⟨u112,f108,H112⟩ := setReg (s := s108) H108 (by decide) (by unfold lengthOf;decide) (shift 6 6 5 .SLLI)
        (by cases shape a <;> decide) (decode108 _ _ H108.board) (retireSll _ _ H108.agree H108.board _ _ _) rfl
        6 (addr (32*(first a % hist a))) (by decide) (by change cpuPut _ 6 (addr (first a % hist a) <<< 5) = _;rw [rootShift])
        (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
      let s112 := cpuPut (cpuAdvance s108 4) 6 (addr (32*(first a % hist a)))
      obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf;decide) (addi 29 10 184)
        (by cases shape a <;> decide) (decode112 _ _ H112.board) (retireAddi _ _ H112.agree H112.board _ _ _) rfl
        29 (addr (a.state+184)) (by decide) (by change cpuPut _ 29 (s112.reg 10 + addr 184) = _;rw [show s112.reg 10 = addr a.state from x10,← BitVec.ofNat_add])
        (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
      let s116 := cpuPut (cpuAdvance s112 4) 29 (addr (a.state+184))
      obtain ⟨u120,f116,H120⟩ := setReg (s := s116) H116 (by decide) (by unfold lengthOf;decide) (alu 29 29 6 .ADD)
        (by cases shape a <;> decide) (decode116 _ _ H116.board) (retireAdd _ _ H116.agree H116.board _ _ _) rfl
        29 (addr (rootAt a)) (by decide) (by change cpuPut _ 29 (addr (a.state+184) + addr (32*(first a % hist a))) = _;rw [← BitVec.ofNat_add];rfl)
        (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
      let s120 := cpuPut (cpuAdvance s116 4) 29 (addr (rootAt a))
      obtain ⟨u124,f120,H124⟩ := read (s := s120) ha H120 (by decide) (by unfold lengthOf;decide)
        14 (headAt a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
        (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 16 (by decide) 0 (by change s120.reg 14 + addr 0 = _;rw [show s120.reg 14 = addr (headAt a) from x14,← BitVec.ofNat_add])
        (by decide) (by cases shape a <;> decide) (decode120 _ _ H120.board)
      have val120 : u64At s120.mem (headAt a+0) = pos a 0 := by change u64At s72.mem _ = _;rw [mem];exact he.layout.offsetEq
      rw [val120] at f120 H124
      let s124 := cpuPut (cpuAdvance s120 4) 16 (addr (pos a 0))
      obtain ⟨u128,f124,H128⟩ := setReg (s := s124) H124 (by decide) (by unfold lengthOf;decide) (addi 17 0 0)
        (by cases shape a <;> decide) (decode124 _ _ H124.board) (retireAddi _ _ H124.agree H124.board _ _ _) rfl
        17 (0) (by decide) (rfl)
        (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
      let s128 := cpuPut (cpuAdvance s124 4) 17 (0)
      have rest := scanLoop ha he ok cap (.inr ⟨earlier,safe⟩) a.count 0 (by omega) _ H128
        ⟨x10,x12,x15,rfl,rfl,x28,rfl⟩ (by change Scanned m a 0 s72.mem;rw [mem];exact start ..)
      exact f100.pre (f104.pre (f108.pre (f112.pre (f116.pre (f120.pre (f124.pre (rest)))))))
    exact f84.pre (f88.pre (f92.pre (f96.pre (rest))))
  exact f72.pre (f76.pre (f80.pre (rest)))

private theorem selectList (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (s44 : CPU) (H44 : Ready e (shape a) 44 u s44) (mem : s44.mem = m)
    (x10 : s44.reg 10 = addr a.state) (x12 : s44.reg 12 = addr a.out)
    (x14 : s44.reg 14 = addr (headAt a)) (x6 : s44.reg 6 = addr a.query.toNat) :
    Runs e m a u s44 (selectedLog e m a) := by
  have hb := he.bounds
  have align := he.stateAligned
  have al := he.outAligned
  have hn := he.num
  have ha8 : headAt a % 8 = 0 := by
    have : curRef (shape a) % 8 = 0 := by cases shape a <;> decide
    unfold headAt curHead;split <;> omega
  obtain ⟨u48,f44,H48⟩ := read (s := s44) ha H44 (by decide) (by unfold lengthOf;decide)
    14 (headAt a+8) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 15 (by decide) 8 (by change s44.reg 14 + addr 8 = _;rw [x14,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode44 _ _ H44.board)
  have val44 : u64At s44.mem (headAt a+8+0) = a.count := by change u64At s44.mem _ = _;rw [mem];exact he.layout.countEq
  rw [val44] at f44 H48
  let s48 := cpuPut (cpuAdvance s44 4) 15 (addr (a.count))
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;decide) (shift 5 15 3 .SLLI)
    (by cases shape a <;> decide) (decode48 _ _ H48.board) (retireSll _ _ H48.agree H48.board _ _ _) rfl
    5 (addr (8*(a.count))) (by decide) (by
      change cpuPut _ 5 (s48.reg 15 <<< 3) = _
      rw [show s48.reg 15 = addr (a.count) from rfl]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a.count < 2^64 by omega),Nat.shiftLeft_eq,Nat.mul_comm 8];rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 5 (addr (8*(a.count)))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;decide) (addi 5 5 24)
    (by cases shape a <;> decide) (decode52 _ _ H52.board) (retireAddi _ _ H52.agree H52.board _ _ _) rfl
    5 (addr (need a)) (by decide) (by change cpuPut _ 5 (addr (8*a.count) + addr 24) = _;rw [← BitVec.ofNat_add,Nat.add_comm];rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 5 (addr (need a))
  obtain ⟨u60,f56,H60⟩ := read (s := s56) ha H56 (by decide) (by unfold lengthOf;decide)
    12 (a.out) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
    (fun q hq => .inr <| .inr (by unfold Within at hq ⊢;omega)) 7 (by decide) 0 (by change s56.reg 12 + addr 0 = _;rw [show s56.reg 12 = addr a.out from x12,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode56 _ _ H56.board)
  have val56 : u64At s56.mem (a.out+0) = a.room := by change u64At s44.mem _ = _;rw [mem];exact he.sizeEq
  rw [val56] at f56 H60
  let s60 := cpuPut (cpuAdvance s56 4) 7 (addr (a.room))
  have taken : s60.pc + (300 : BitVec 13).signExtend 64 = pcAt e 360 := by
    rw [show s60.pc = pcAt e 60 from H60.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s60 (br 7 5 300 .BLTU) = {s60 with pc := pcAt e (if a.room < need a then 360 else 64)} := by
    have eq : ((s60.reg 7).toNat < (s60.reg 5).toNat) ↔ a.room < need a := by
      change (addr a.room).toNat < (addr (need a)).toNat ↔ _
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a.room < 2^64 by rw [← he.sizeEq];exact GetCurrentEpoch.u64At_lt ..),Nat.mod_eq_of_lt (by omega)]
    change (if decide ((s60.reg 7).toNat < (s60.reg 5).toNat) then {s60 with pc := s60.pc + (300 : BitVec 13).signExtend 64} else cpuAdvance s60 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
  obtain ⟨u64,f60,H64⟩ := branch (s := s60) H60 (by decide) (by unfold lengthOf;decide) (br 7 5 300 .BLTU)
    (by cases shape a <;> decide) (decode60 _ _ H60.board)
    (retireBltu _ s60 H60.agree H60.board 7 5 300 (by
      change Sail.BitVec.access (s60.pc + (300 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H60.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if a.room < need a then 360 else 64) = pc60 at f60 H64
  let s64 := {s60 with pc := pc60}
  change Ready e (shape a) (if a.room < need a then 360 else 64) u64 s64 at H64
  have rest : Runs e m a u64 s64 (if a.room < need a then quiet e 360 :: quiet e 364 :: [] else
      quiet e 64 :: quiet e 68 :: (if a.count = 0 then endLog e a else lookupLog e m a)) := by
    by_cases bad : a.room < need a
    · simp only [ite_eq_left bad] at H64 ⊢
      exact finish ha H64 (status := 1) (by decide) (by change Post m a 1 s44.mem;rw [mem];exact short m ok bad) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 1) rfl (decode360 _ _ H64.board) (decode364 _)
    simp only [ite_eq_right bad] at H64 ⊢
    have cap : need a ≤ a.room := by omega
    obtain ⟨u68,f64,H68⟩ := setReg (s := s64) H64 (by decide) (by unfold lengthOf;decide) (addi 28 0 0)
      (by cases shape a <;> decide) (decode64 _ _ H64.board) (retireAddi _ _ H64.agree H64.board _ _ _) rfl
      28 (0) (by decide) (rfl)
      (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
    let s68 := cpuPut (cpuAdvance s64 4) 28 (0)
    have taken : s68.pc + (248 : BitVec 13).signExtend 64 = pcAt e 316 := by
      rw [show s68.pc = pcAt e 68 from H68.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s68 (br 15 0 248 .BEQ) = {s68 with pc := pcAt e (if a.count = 0 then 316 else 72)} := by
      have eq : (s68.reg 15 = s68.reg 0) ↔ a.count = 0 := by
        change addr a.count = addr 0 ↔ _;exact natEq _ _ (by omega) (by decide)
      change (if decide (s68.reg 15 = s68.reg 0) then {s68 with pc := s68.pc + (248 : BitVec 13).signExtend 64} else cpuAdvance s68 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s68 with pc := p}) (advanceAt (s := s68) H68.pc 4)
    obtain ⟨u72,f68,H72⟩ := branch (s := s68) H68 (by decide) (by unfold lengthOf;decide) (br 15 0 248 .BEQ)
      (by cases shape a <;> decide) (decode68 _ _ H68.board)
      (NodeStreamList.retireBeq _ s68 H68.agree H68.board 15 0 248 (by decide) (H68.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
    generalize pcAt e (if a.count = 0 then 316 else 72) = pc68 at f68 H72
    let s72 := {s68 with pc := pc68}
    change Ready e (shape a) (if a.count = 0 then 316 else 72) u72 s72 at H72
    have rest : Runs e m a u72 s72 (if a.count = 0 then endLog e a else lookupLog e m a) := by
      by_cases hz : a.count = 0
      · simp only [ite_eq_left hz] at H72 ⊢
        exact publishList ha he ok cap (.inl hz) _ H72
          (by change Scanned m a a.count s44.mem;rw [hz,mem];exact start ..) x12 (by rw [hz];rfl)
      · simp only [ite_eq_right hz] at H72 ⊢
        exact lookup ha he ok cap hz _ H72 mem x10 x12 x14 rfl x6 rfl
    exact f64.pre (f68.pre (rest))
  exact f44.pre (f48.pre (f52.pre (f56.pre (f60.pre (rest)))))
theorem run (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (x10 : s0.reg 10 = addr a.state) (x11 : s0.reg 11 = addr a.epoch) (x12 : s0.reg 12 = addr a.out) :
    Runs e m a u s0 (footprint e m a) := by



  have hb := he.bounds
  have align := he.stateAligned
  have al := he.outAligned
  have hn := he.num
  have ha8 : headAt a % 8 = 0 := by
    have : curRef (shape a) % 8 = 0 := by cases shape a <;> decide
    unfold headAt curHead;split <;> omega
  have ae := he.epochAligned
  have bq := a.query.toNat_lt
  have be := EpochBounds a
  obtain ⟨u4,f0,H4⟩ := read (s := s0) ha H0 (by decide) (by unfold lengthOf;decide)
    10 (a.state+48) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 13 (by decide) 48 (by change s0.reg 10 + addr 48 = _;rw [x10,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode0 _ _ H0.board)
  have val0 : u64At s0.mem (a.state+48+0) = a.slot.toNat := by change u64At s0.mem _ = _;rw [mem];exact he.slotEq
  rw [val0] at f0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 13 (addr (a.slot.toNat))
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold lengthOf;decide) (shift 13 13 (BitVec.ofNat 6 (log2SlotsPerEpoch (shape a))) .SRLI)
    (by cases shape a <;> decide) (decode4 _ _ H4.board) (retireSrl _ _ H4.agree H4.board _ _ _) rfl
    13 (addr (current a)) (by decide) (by
      have eq : ∀ p, cpuStep s4 (shift 13 13 (BitVec.ofNat 6 (log2SlotsPerEpoch p)) .SRLI) =
          cpuPut (cpuAdvance s4 4) 13 (s4.reg 13 >>> log2SlotsPerEpoch p) := by intro p;cases p <;> rfl
      rw [eq,show s4.reg 13 = addr a.slot.toNat from rfl]
      congr 1;apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt a.slot.toNat_lt,Nat.mod_eq_of_lt (EpochBounds a).1];rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 13 (addr (current a))
  obtain ⟨u12,f8,H12⟩ := read (s := s8) ha H8 (by decide) (by unfold lengthOf;decide)
    11 (a.epoch) 8 0 (by unfold Fits;omega) (by omega) (ha.2.2.2.2)
    (fun q hq => .inr (.inl (by unfold Within at hq ⊢;omega))) 6 (by decide) 0 (by change s8.reg 11 + addr 0 = _;rw [show s8.reg 11 = addr a.epoch from x11,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode8 _ _ H8.board)
  have val8 : u64At s8.mem (a.epoch+0) = a.query.toNat := by change u64At s0.mem _ = _;rw [mem];exact he.epochEq
  rw [val8] at f8 H12
  let s12 := cpuPut (cpuAdvance s8 4) 6 (addr (a.query.toNat))
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold lengthOf;decide) (high 14 (curRef (shape a)))
    (by cases shape a <;> decide) (decode12 _ _ H12.board) (retireHigh _ _ _ _ H12.agree H12.board) rfl
    14 (addr (((curRef (shape a)+2048)/4096)*4096)) (by decide) (by cases shape a <;> rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 14 (addr (((curRef (shape a)+2048)/4096)*4096))
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold lengthOf;decide) (addi 14 14 (lower (curRef (shape a))))
    (by cases shape a <;> decide) (decode16 _ _ H16.board) (retireAddi _ _ H16.agree H16.board _ _ _) rfl
    14 (addr (curRef (shape a))) (by decide) (by
      change cpuPut _ 14 (addr (((curRef (shape a)+2048)/4096)*4096) + (lower (curRef (shape a))).signExtend 64) = _
      cases shape a <;> rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 14 (addr (curRef (shape a)))
  obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by decide) (by unfold lengthOf;decide) (alu 14 10 14 .ADD)
    (by cases shape a <;> decide) (decode20 _ _ H20.board) (retireAdd _ _ H20.agree H20.board _ _ _) rfl
    14 (addr (curHead a)) (by decide) (by change cpuPut _ 14 (s20.reg 10 + s20.reg 14) = _;rw [show s20.reg 10 = addr a.state from x10,show s20.reg 14 = addr (curRef (shape a)) from rfl,← BitVec.ofNat_add];rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 14 (addr (curHead a))
  have taken : s24.pc + (20 : BitVec 13).signExtend 64 = pcAt e 44 := by
    rw [show s24.pc = pcAt e 24 from H24.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s24 (br 6 13 20 .BEQ) = {s24 with pc := pcAt e (if a.query.toNat = current a then 44 else 28)} := by
    have eq : (s24.reg 6 = s24.reg 13) ↔ a.query.toNat = current a := by
      change addr a.query.toNat = addr (current a) ↔ _;exact natEq _ _ bq be.1
    change (if decide (s24.reg 6 = s24.reg 13) then {s24 with pc := s24.pc + (20 : BitVec 13).signExtend 64} else cpuAdvance s24 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s24 with pc := p}) (advanceAt (s := s24) H24.pc 4)
  obtain ⟨u28,f24,H28⟩ := branch (s := s24) H24 (by decide) (by unfold lengthOf;decide) (br 6 13 20 .BEQ)
    (by cases shape a <;> decide) (decode24 _ _ H24.board)
    (NodeStreamList.retireBeq _ s24 H24.agree H24.board 6 13 20 (by decide) (H24.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e (if a.query.toNat = current a then 44 else 28) = pc24 at f24 H28
  let s28 := {s24 with pc := pc24}
  change Ready e (shape a) (if a.query.toNat = current a then 44 else 28) u28 s28 at H28
  have rest : Runs e m a u28 s28 (if a.query.toNat = current a then selectedLog e m a else olderLog e m a) := by
    by_cases now : a.query.toNat = current a
    · simp only [ite_eq_left now] at H28 ⊢
      exact selectList ha he (.inr now) _ H28 mem x10 x12 (by unfold headAt;rw [ite_eq_left now];rfl) rfl
    simp only [ite_eq_right now,olderLog] at H28 ⊢
    have taken : s28.pc + (324 : BitVec 13).signExtend 64 = pcAt e 352 := by
      rw [show s28.pc = pcAt e 28 from H28.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s28 (br 13 6 324 .BLTU) = {s28 with pc := pcAt e (if current a < a.query.toNat then 352 else 32)} := by
      have eq : ((s28.reg 13).toNat < (s28.reg 6).toNat) ↔ current a < a.query.toNat := by
        change (addr (current a)).toNat < (addr a.query.toNat).toNat ↔ _;rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bq,Nat.mod_eq_of_lt be.1]
      change (if decide ((s28.reg 13).toNat < (s28.reg 6).toNat) then {s28 with pc := s28.pc + (324 : BitVec 13).signExtend 64} else cpuAdvance s28 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s28 with pc := p}) (advanceAt (s := s28) H28.pc 4)
    obtain ⟨u32,f28,H32⟩ := branch (s := s28) H28 (by decide) (by unfold lengthOf;decide) (br 13 6 324 .BLTU)
      (by cases shape a <;> decide) (decode28 _ _ H28.board)
      (retireBltu _ s28 H28.agree H28.board 13 6 324 (by
        change Sail.BitVec.access (s28.pc + (324 : BitVec 13).signExtend 64) 0 = 0#1
        rw [taken];apply access0_of_mod2
        have := H28.code.aligned
        unfold pcAt
        rw [BitVec.toNat_add,BitVec.toNat_ofNat]
        omega)) rfl _ cpu rfl
    generalize pcAt e (if current a < a.query.toNat then 352 else 32) = pc28 at f28 H32
    let s32 := {s28 with pc := pc28}
    change Ready e (shape a) (if current a < a.query.toNat then 352 else 32) u32 s32 at H32
    have rest : Runs e m a u32 s32 (if current a < a.query.toNat then invalidLog e else
        quiet e 32 :: quiet e 36 :: (if a.query.toNat = prev a then quiet e 40 :: selectedLog e m a else invalidLog e)) := by
      by_cases future : current a < a.query.toNat
      · simp only [ite_eq_left future] at H32 ⊢
        exact finish ha H32 (status := 3) (by decide) (by change Post m a 3 s0.mem;rw [mem];exact invalid m (by unfold Recent prev;omega)) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 3) rfl (decode352 _ _ H32.board) (decode356 _)
      simp only [ite_eq_right future] at H32 ⊢
      obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;decide) (addi 13 13 (-1))
        (by cases shape a <;> decide) (decode32 _ _ H32.board) (retireAddi _ _ H32.agree H32.board _ _ _) rfl
        13 (addr (prev a)) (by decide) (by
          change cpuPut _ 13 (addr (current a) + (-1)) = _
          rw [show current a = prev a+1 by unfold prev;omega]
          unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
        (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
      let s36 := cpuPut (cpuAdvance s32 4) 13 (addr (prev a))
      have taken : s36.pc + (316 : BitVec 13).signExtend 64 = pcAt e 352 := by
        rw [show s36.pc = pcAt e 36 from H36.pc,pcAt,BitVec.add_assoc];rfl
      have cpu : cpuStep s36 (br 6 13 316 .BNE) = {s36 with pc := pcAt e (if a.query.toNat = prev a then 40 else 352)} := by
        have eq : (s36.reg 6 ≠ s36.reg 13) ↔ ¬a.query.toNat = prev a := by
          change addr a.query.toNat ≠ addr (prev a) ↔ _;exact not_congr (natEq _ _ bq (by omega))
        change (if decide (s36.reg 6 ≠ s36.reg 13) then {s36 with pc := s36.pc + (316 : BitVec 13).signExtend 64} else cpuAdvance s36 4) = _
        simp only [decide_eq_true_eq,eq,taken,ite_not]
        split
        · exact congrArg (fun p => {s36 with pc := p}) (advanceAt (s := s36) H36.pc 4)
        · rfl
      obtain ⟨u40,f36,H40⟩ := branch (s := s36) H36 (by decide) (by unfold lengthOf;decide) (br 6 13 316 .BNE)
        (by cases shape a <;> decide) (decode36 _ _ H36.board)
        (retireBne _ s36 H36.agree H36.board 6 13 316 (by decide) (H36.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
      generalize pcAt e (if a.query.toNat = prev a then 40 else 352) = pc36 at f36 H40
      let s40 := {s36 with pc := pc36}
      change Ready e (shape a) (if a.query.toNat = prev a then 40 else 352) u40 s40 at H40
      have rest : Runs e m a u40 s40 (if a.query.toNat = prev a then quiet e 40 :: selectedLog e m a else invalidLog e) := by
        by_cases old : a.query.toNat = prev a
        · simp only [ite_eq_left old] at H40 ⊢
          obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold lengthOf;decide) (addi 14 14 (-16))
            (by cases shape a <;> decide) (decode40 _ _ H40.board) (retireAddi _ _ H40.agree H40.board _ _ _) rfl
            14 (addr (headAt a)) (by decide) (by
              change cpuPut _ 14 (addr (curHead a) + (-16)) = _
              rw [show curHead a = headAt a+16 by unfold headAt;rw [ite_eq_right now];omega]
              unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
            (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
          let s44 := cpuPut (cpuAdvance s40 4) 14 (addr (headAt a))
          exact f40.pre (selectList ha he (.inl old) _ H44 mem x10 x12 rfl rfl)
        · simp only [ite_eq_right old] at H40 ⊢
          exact finish ha H40 (status := 3) (by decide) (by change Post m a 3 s0.mem;rw [mem];exact invalid m (by unfold Recent;omega)) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 3) rfl (decode352 _ _ H40.board) (decode356 _)
      exact f32.pre (f36.pre (rest))
    exact f28.pre (rest)
  exact f0.pre (f4.pre (f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (rest)))))))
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
  have code : Placed (shape a) e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e (shape a) 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.state := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.epoch := h.argRegs 1 (by simp [argsList])

  have arg2 : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  have runOK := run ha he s0 H0 mem arg0 arg1 arg2
  obtain ⟨out,walk,ret,sys,post⟩ := runOK
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_get_matching_head_attestations
