import LanternProofs.RISCV64.lantern_rlp_uint256.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_get_matching_source_attestations.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_matching_source_attestations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetMatchingSourceAttestations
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 := by decide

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
  saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 12 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17 ∧ r ≠ 6 ∧ r ≠ 11) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 12 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → r ≠ 6 → r ≠ 11 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 12 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17 ∨ dst = 6 ∨ dst = 11)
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
    (small : rd = 5 ∨ rd = 12 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17 ∨ rd = 6 ∨ rd = 11)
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
private theorem listRAM (ha : admitted e m a) {x : Nat} (h : a.out ≤ x) (hi : x+8 ≤ a.out+a.room) :
    RAMWindow (addr x) 8 := by
  rw [show addr x = addr a.out + addr (x-a.out) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h]]
  exact ha.2.2.2.1.offset (by omega)
private theorem regMem (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut (cpuAdvance s 4) r v).mem = s.mem := by unfold cpuPut writeRegCpu;split <;> rfl

def loopLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 84 :: quiet e 120 :: quiet e 124 :: []
  | n+1 => quiet e 84 :: quiet e 88 :: quiet e 92 :: writeLog e 96 (cell a i) :: quiet e 100 :: readLog e 104 (cursor a i) :: quiet e 108 :: quiet e 112 :: quiet e 116 :: loopLog e a (i+1) n
def selectedLog (e : Env) (a : Args) :=
  readLog e 44 (headAt a+8) :: quiet e 48 :: quiet e 52 :: readLog e 56 (a.out) :: quiet e 60 :: (if a.room < need a then quiet e 136 :: quiet e 140 :: [] else
    readLog e 64 (headAt a) :: quiet e 68 :: writeLog e 72 (a.out+8) :: writeLog e 76 (a.out+16) :: quiet e 80 :: loopLog e a 0 a.count)
def invalidLog (e : Env) := quiet e 128 :: quiet e 132 :: []
def olderLog (e : Env) (a : Args) :=
  quiet e 28 :: (if current a < a.query.toNat then invalidLog e else
    quiet e 32 :: quiet e 36 :: (if a.query.toNat = prev a then quiet e 40 :: selectedLog e a else invalidLog e))
def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.state+48) :: quiet e 4 :: readLog e 8 (a.epoch) :: quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: (if a.query.toNat = current a then selectedLog e a else olderLog e a)

private structure Loop (a : Args) (i : Nat) (s : CPU) : Prop where
  src : s.reg 10 = addr a.state
  dst : s.reg 12 = addr a.out
  num : s.reg 15 = addr a.count
  cur : s.reg 16 = addr (pos a i)
  idx : s.reg 17 = addr i

private theorem recordStep (ha : admitted e m a) (he : Entry m a) (ok : Recent a) (cap : need a ≤ a.room)
    {i : Nat} (hi : i < a.count) {tail : List Event}
    (cont : ∀ u s, Ready e (shape a) 84 u s → Loop a (i+1) s → Scanned m a (i+1) s.mem → Runs e m a u s tail)
    (s88 : CPU) (H88 : Ready e (shape a) 88 u s88) (l : Loop a i s88) (h : Scanned m a i s88.mem) :
    Runs e m a u s88 (quiet e 88 :: quiet e 92 :: writeLog e 96 (cell a i) :: quiet e 100 :: readLog e 104 (cursor a i) :: quiet e 108 :: quiet e 112 :: quiet e 116 :: tail) := by
  have hb := he.bounds
  have hc := he.range hi
  have hn := he.num
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  have ps : pos a i < 2^64 := by unfold cursor at hc;omega
  have align : cursor a i % 8 = 0 := by
    have : pos a i % 8 = 0 := (he.layout.records i hi).2.1
    have := he.stateAligned;unfold cursor;omega
  obtain ⟨u92,f88,H92⟩ := setReg (s := s88) H88 (by decide) (by unfold lengthOf;decide) (shift 7 17 3 .SLLI)
    (by cases shape a <;> decide) (decode88 _ _ H88.board) (retireSll _ _ H88.agree H88.board _ _ _) rfl
    7 (addr (8*(i))) (by decide) (by
      change cpuPut _ 7 (s88.reg 17 <<< 3) = _
      rw [show s88.reg 17 = addr (i) from l.idx]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.shiftLeft_eq,Nat.mul_comm 8];rfl)
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 7 (addr (8*(i)))
  obtain ⟨u96,f92,H96⟩ := setReg (s := s92) H92 (by decide) (by unfold lengthOf;decide) (alu 7 12 7 .ADD)
    (by cases shape a <;> decide) (decode92 _ _ H92.board) (retireAdd _ _ H92.agree H92.board _ _ _) rfl
    7 (addr (a.out+8 * i)) (by decide) (by
      change cpuPut _ 7 (s92.reg 12 + s92.reg 7) = _
      rw [show s92.reg 12 = addr a.out from l.dst,show s92.reg 7 = addr (8 * i) from rfl,← BitVec.ofNat_add])
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 7 (addr (a.out+8 * i))
  have cellFit : cell a i+8 ≤ a.out+a.room := by unfold need at cap;unfold cell;omega
  obtain ⟨u100,f96,H100,wr⟩ := write (s := s96) ha H96 (by decide) (by unfold lengthOf;decide)
    16 7 24 (cell a i) (pos a i)
    (by change addr (a.out+8 * i) + addr 24 = _;rw [← BitVec.ofNat_add];unfold cell;congr 1;omega) l.cur
    (by unfold Fits;omega) (by have := he.outAligned;unfold cell;omega)
    (listRAM ha (by unfold cell;omega) cellFit) ps
    (fun _ hq => writableCell ok cap hi hq) (by cases shape a <;> decide) (decode96 _ _ H96.board)
  let s100 := {cpuAdvance s96 4 with mem := store64Mem s96.mem (addr (cell a i)) (addr (pos a i))}
  have hs := h.push he cap hi wr
  obtain ⟨u104,f100,H104⟩ := setReg (s := s100) H100 (by decide) (by unfold lengthOf;decide) (alu 7 10 16 .ADD)
    (by cases shape a <;> decide) (decode100 _ _ H100.board) (retireAdd _ _ H100.agree H100.board _ _ _) rfl
    7 (addr (cursor a i)) (by decide) (by
      change cpuPut _ 7 (s100.reg 10 + s100.reg 16) = _
      rw [show s100.reg 10 = addr a.state from l.src,show s100.reg 16 = addr (pos a i) from l.cur,← BitVec.ofNat_add];rfl)
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 7 (addr (cursor a i))
  obtain ⟨u108,f104,H108⟩ := read (s := s104) ha H104 (by decide) (by unfold lengthOf;decide)
    7 (cursor a i) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
    (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 6 (by decide) 0 (by change addr (cursor a i)+addr 0 = _;rw [← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode104 _ _ H104.board)
  have val104 : u64At s104.mem (cursor a i+0) = u64At m (cursor a i) := by exact hs.read he cap hi
  rw [val104] at f104 H108
  let s108 := cpuPut (cpuAdvance s104 4) 6 (addr (u64At m (cursor a i)))
  obtain ⟨u112,f108,H112⟩ := setReg (s := s108) H108 (by decide) (by unfold lengthOf;decide) (alu 16 16 6 .ADD)
    (by cases shape a <;> decide) (decode108 _ _ H108.board) (retireAdd _ _ H108.agree H108.board _ _ _) rfl
    16 (addr (pos a (i+1))) (by decide) (by
      change cpuPut _ 16 (s108.reg 16 + addr (u64At m (cursor a i))) = _
      rw [show s108.reg 16 = addr (pos a i) from l.cur,← BitVec.ofNat_add,hc.2.2])
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 16 (addr (pos a (i+1)))
  obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf;decide) (addi 17 17 1)
    (by cases shape a <;> decide) (decode112 _ _ H112.board) (retireAddi _ _ H112.agree H112.board _ _ _) rfl
    17 (addr (i+1)) (by decide) (by change cpuPut _ 17 (s112.reg 17 + addr 1) = _;rw [show s112.reg 17 = addr i from l.idx,← BitVec.ofNat_add])
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 17 (addr (i+1))
  have taken : s116.pc + ((-32) : BitVec 13).signExtend 64 = pcAt e 84 := by
    rw [show s116.pc = pcAt e 116 from H116.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s116 (br 0 0 (-32) .BGEU) = {s116 with pc := pcAt e 84} := by
    have eq : ((s116.reg 0).toNat ≤ (s116.reg 0).toNat)  := by
      exact Nat.le_refl _
    change (if decide ((s116.reg 0).toNat ≤ (s116.reg 0).toNat) then {s116 with pc := s116.pc + ((-32) : BitVec 13).signExtend 64} else cpuAdvance s116 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    rfl
  obtain ⟨u120,f116,H120⟩ := branch (s := s116) H116 (by decide) (by unfold lengthOf;decide) (br 0 0 (-32) .BGEU)
    (by cases shape a <;> decide) (decode116 _ _ H116.board)
    (retireBgeu _ s116 H116.agree H116.board 0 0 (-32) (by decide) (H116.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
  generalize pcAt e 84 = pc116 at f116 H120
  let s120 := {s116 with pc := pc116}
  change Ready e (shape a) 84 u120 s120 at H120
  have rest := cont _ s120 H120 ⟨l.src,l.dst,l.num,rfl,rfl⟩ hs
  exact f88.pre (f92.pre (f96.pre (f100.pre (f104.pre (f108.pre (f112.pre (f116.pre (rest))))))))

private theorem scanLoop (ha : admitted e m a) (he : Entry m a) (ok : Recent a) (cap : need a ≤ a.room)
    (n i : Nat) (count : i+n = a.count)
    (s84 : CPU) (H84 : Ready e (shape a) 84 u s84) (l : Loop a i s84)
    (h : Scanned m a i s84.mem) : Runs e m a u s84 (loopLog e a i n) := by
  induction n generalizing i u s84 with
  | zero =>
    have hn := he.num
    have taken : s84.pc + (36 : BitVec 13).signExtend 64 = pcAt e 120 := by
      rw [show s84.pc = pcAt e 84 from H84.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s84 (br 17 15 36 .BGEU) = {s84 with pc := pcAt e (if i < a.count then 88 else 120)} := by
      have eq : ((s84.reg 15).toNat ≤ (s84.reg 17).toNat) ↔ ¬i < a.count := by
        rw [l.idx,l.num,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.count < 2^64),Nat.mod_eq_of_lt (by omega)];omega
      change (if decide ((s84.reg 15).toNat ≤ (s84.reg 17).toNat) then {s84 with pc := s84.pc + (36 : BitVec 13).signExtend 64} else cpuAdvance s84 4) = _
      simp only [decide_eq_true_eq,eq,taken,ite_not]
      split
      · exact congrArg (fun p => {s84 with pc := p}) (advanceAt (s := s84) H84.pc 4)
      · rfl
    obtain ⟨u88,f84,H88⟩ := branch (s := s84) H84 (by decide) (by unfold lengthOf;decide) (br 17 15 36 .BGEU)
      (by cases shape a <;> decide) (decode84 _ _ H84.board)
      (retireBgeu _ s84 H84.agree H84.board 17 15 36 (by decide) (H84.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
    generalize pcAt e (if i < a.count then 88 else 120) = pc84 at f84 H88
    let s88 := {s84 with pc := pc84}
    change Ready e (shape a) (if i < a.count then 88 else 120) u88 s88 at H88
    rw [ite_eq_right (by omega)] at H88
    have eq : i = a.count := by omega
    subst i
    exact f84.pre (finish ha H88 (status := 0) (by decide) (h.finish ok cap) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 0) rfl (decode120 _ _ H88.board) (decode124 _))
  | succ n ih =>
    have hn := he.num
    have taken : s84.pc + (36 : BitVec 13).signExtend 64 = pcAt e 120 := by
      rw [show s84.pc = pcAt e 84 from H84.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s84 (br 17 15 36 .BGEU) = {s84 with pc := pcAt e (if i < a.count then 88 else 120)} := by
      have eq : ((s84.reg 15).toNat ≤ (s84.reg 17).toNat) ↔ ¬i < a.count := by
        rw [l.idx,l.num,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.count < 2^64),Nat.mod_eq_of_lt (by omega)];omega
      change (if decide ((s84.reg 15).toNat ≤ (s84.reg 17).toNat) then {s84 with pc := s84.pc + (36 : BitVec 13).signExtend 64} else cpuAdvance s84 4) = _
      simp only [decide_eq_true_eq,eq,taken,ite_not]
      split
      · exact congrArg (fun p => {s84 with pc := p}) (advanceAt (s := s84) H84.pc 4)
      · rfl
    obtain ⟨u88,f84,H88⟩ := branch (s := s84) H84 (by decide) (by unfold lengthOf;decide) (br 17 15 36 .BGEU)
      (by cases shape a <;> decide) (decode84 _ _ H84.board)
      (retireBgeu _ s84 H84.agree H84.board 17 15 36 (by decide) (H84.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
    generalize pcAt e (if i < a.count then 88 else 120) = pc84 at f84 H88
    let s88 := {s84 with pc := pc84}
    change Ready e (shape a) (if i < a.count then 88 else 120) u88 s88 at H88
    have hi : i < a.count := by omega
    rw [ite_eq_left hi] at H88
    exact f84.pre (recordStep ha he ok cap hi (fun _ s hs => ih (i+1) (by omega) s hs) _ H88 ⟨l.src,l.dst,l.num,l.cur,l.idx⟩ h)

private theorem selectList (ha : admitted e m a) (he : Entry m a) (ok : Recent a)
    (s44 : CPU) (H44 : Ready e (shape a) 44 u s44) (mem : s44.mem = m)
    (x10 : s44.reg 10 = addr a.state) (x12 : s44.reg 12 = addr a.out)
    (x14 : s44.reg 14 = addr (headAt a)) :
    Runs e m a u s44 (selectedLog e a) := by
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
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold lengthOf;decide) (shift 6 15 3 .SLLI)
    (by cases shape a <;> decide) (decode48 _ _ H48.board) (retireSll _ _ H48.agree H48.board _ _ _) rfl
    6 (addr (8*(a.count))) (by decide) (by
      change cpuPut _ 6 (s48.reg 15 <<< 3) = _
      rw [show s48.reg 15 = addr (a.count) from rfl]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a.count < 2^64 by omega),Nat.shiftLeft_eq,Nat.mul_comm 8];rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 6 (addr (8*(a.count)))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by unfold lengthOf;decide) (addi 6 6 24)
    (by cases shape a <;> decide) (decode52 _ _ H52.board) (retireAddi _ _ H52.agree H52.board _ _ _) rfl
    6 (addr (need a)) (by decide) (by change cpuPut _ 6 (addr (8*a.count) + addr 24) = _;rw [← BitVec.ofNat_add,Nat.add_comm];rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 6 (addr (need a))
  obtain ⟨u60,f56,H60⟩ := read (s := s56) ha H56 (by decide) (by unfold lengthOf;decide)
    12 (a.out) 8 0 (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega))
    (fun q hq => .inr <| .inr (by unfold Within at hq ⊢;omega)) 7 (by decide) 0 (by change s56.reg 12 + addr 0 = _;rw [show s56.reg 12 = addr a.out from x12,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode56 _ _ H56.board)
  have val56 : u64At s56.mem (a.out+0) = a.room := by change u64At s44.mem _ = _;rw [mem];exact he.sizeEq
  rw [val56] at f56 H60
  let s60 := cpuPut (cpuAdvance s56 4) 7 (addr (a.room))
  have taken : s60.pc + (76 : BitVec 13).signExtend 64 = pcAt e 136 := by
    rw [show s60.pc = pcAt e 60 from H60.pc,pcAt,BitVec.add_assoc];rfl
  have cpu : cpuStep s60 (br 7 6 76 .BLTU) = {s60 with pc := pcAt e (if a.room < need a then 136 else 64)} := by
    have eq : ((s60.reg 7).toNat < (s60.reg 6).toNat) ↔ a.room < need a := by
      change (addr a.room).toNat < (addr (need a)).toNat ↔ _
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a.room < 2^64 by rw [← he.sizeEq];exact GetCurrentEpoch.u64At_lt ..),Nat.mod_eq_of_lt (by omega)]
    change (if decide ((s60.reg 7).toNat < (s60.reg 6).toNat) then {s60 with pc := s60.pc + (76 : BitVec 13).signExtend 64} else cpuAdvance s60 4) = _
    simp only [decide_eq_true_eq,eq,taken]
    split
    · rfl
    · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
  obtain ⟨u64,f60,H64⟩ := branch (s := s60) H60 (by decide) (by unfold lengthOf;decide) (br 7 6 76 .BLTU)
    (by cases shape a <;> decide) (decode60 _ _ H60.board)
    (retireBltu _ s60 H60.agree H60.board 7 6 76 (by
      change Sail.BitVec.access (s60.pc + (76 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := H60.code.aligned
      unfold pcAt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)) rfl _ cpu rfl
  generalize pcAt e (if a.room < need a then 136 else 64) = pc60 at f60 H64
  let s64 := {s60 with pc := pc60}
  change Ready e (shape a) (if a.room < need a then 136 else 64) u64 s64 at H64
  have rest : Runs e m a u64 s64 (if a.room < need a then quiet e 136 :: quiet e 140 :: [] else
      readLog e 64 (headAt a) :: quiet e 68 :: writeLog e 72 (a.out+8) :: writeLog e 76 (a.out+16) :: quiet e 80 :: loopLog e a 0 a.count) := by
    by_cases bad : a.room < need a
    · simp only [ite_eq_left bad] at H64 ⊢
      exact finish ha H64 (status := 1) (by decide) (by change Post m a 1 s44.mem;rw [mem];exact short m ok bad) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 1) rfl (decode136 _ _ H64.board) (decode140 _)
    simp only [ite_eq_right bad] at H64 ⊢
    have cap : need a ≤ a.room := by omega
    have room : 24+8*a.count ≤ a.room := cap
    obtain ⟨u68,f64,H68⟩ := read (s := s64) ha H64 (by decide) (by unfold lengthOf;decide)
      14 (headAt a) 8 0 (by unfold Fits;omega) (by omega) (stateRAM ha (by omega) (by omega))
      (fun q hq => .inl (by unfold Within at hq ⊢;omega)) 16 (by decide) 0 (by change s64.reg 14 + addr 0 = _;rw [show s64.reg 14 = addr (headAt a) from x14,← BitVec.ofNat_add])
      (by decide) (by cases shape a <;> decide) (decode64 _ _ H64.board)
    have val64 : u64At s64.mem (headAt a+0) = pos a 0 := by change u64At s44.mem _ = _;rw [mem];exact he.layout.offsetEq
    rw [val64] at f64 H68
    let s68 := cpuPut (cpuAdvance s64 4) 16 (addr (pos a 0))
    obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide) (by unfold lengthOf;decide) (addi 5 0 24)
      (by cases shape a <;> decide) (decode68 _ _ H68.board) (retireAddi _ _ H68.agree H68.board _ _ _) rfl
      5 (addr 24) (by decide) (rfl)
      (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
    let s72 := cpuPut (cpuAdvance s68 4) 5 (addr 24)
    obtain ⟨u76,f72,H76,w72⟩ := write (s := s72) ha H72 (by decide) (by unfold lengthOf;decide)
      5 12 8 (a.out+8) (24)
      (by change s72.reg 12 + addr 8 = _;rw [show s72.reg 12 = addr a.out from x12,← BitVec.ofNat_add]) rfl
      (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega)) (by omega)
      (by intro q hq; refine ⟨⟨ok,cap⟩,?_⟩;unfold Within at hq ⊢;omega) (by cases shape a <;> decide) (decode72 _ _ H72.board)
    let s76 := {cpuAdvance s72 4 with mem := store64Mem s72.mem (addr (a.out+8)) (addr (24))}
    obtain ⟨u80,f76,H80,w76⟩ := write (s := s76) ha H76 (by decide) (by unfold lengthOf;decide)
      15 12 16 (a.out+16) (a.count)
      (by change s76.reg 12 + addr 16 = _;rw [show s76.reg 12 = addr a.out from x12,← BitVec.ofNat_add]) rfl
      (by unfold Fits;omega) (by omega) (listRAM ha (by omega) (by omega)) (by omega)
      (by intro q hq; refine ⟨⟨ok,cap⟩,?_⟩;unfold Within at hq ⊢;omega) (by cases shape a <;> decide) (decode76 _ _ H76.board)
    let s80 := {cpuAdvance s76 4 with mem := store64Mem s76.mem (addr (a.out+16)) (addr (a.count))}
    obtain ⟨u84,f80,H84⟩ := setReg (s := s80) H80 (by decide) (by unfold lengthOf;decide) (addi 17 0 0)
      (by cases shape a <;> decide) (decode80 _ _ H80.board) (retireAddi _ _ H80.agree H80.board _ _ _) rfl
      17 (0) (by decide) (rfl)
      (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
    let s84 := cpuPut (cpuAdvance s80 4) 17 (0)
    have mem' : s72.mem = m := mem
    change Write s72.mem (a.out+8) 24 s76.mem at w72
    rw [mem'] at w72
    have rest := scanLoop ha he ok cap a.count 0 (by omega) _ H84 ⟨x10,x12,rfl,rfl,rfl⟩ (start he cap w72 w76)
    exact f64.pre (f68.pre (f72.pre (f76.pre (f80.pre (rest)))))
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
  have rest : Runs e m a u28 s28 (if a.query.toNat = current a then selectedLog e a else olderLog e a) := by
    by_cases now : a.query.toNat = current a
    · simp only [ite_eq_left now] at H28 ⊢
      exact selectList ha he (.inr now) _ H28 mem x10 x12 (by unfold headAt;rw [ite_eq_left now];rfl)
    simp only [ite_eq_right now,olderLog] at H28 ⊢
    have taken : s28.pc + (100 : BitVec 13).signExtend 64 = pcAt e 128 := by
      rw [show s28.pc = pcAt e 28 from H28.pc,pcAt,BitVec.add_assoc];rfl
    have cpu : cpuStep s28 (br 13 6 100 .BLTU) = {s28 with pc := pcAt e (if current a < a.query.toNat then 128 else 32)} := by
      have eq : ((s28.reg 13).toNat < (s28.reg 6).toNat) ↔ current a < a.query.toNat := by
        change (addr (current a)).toNat < (addr a.query.toNat).toNat ↔ _;rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bq,Nat.mod_eq_of_lt be.1]
      change (if decide ((s28.reg 13).toNat < (s28.reg 6).toNat) then {s28 with pc := s28.pc + (100 : BitVec 13).signExtend 64} else cpuAdvance s28 4) = _
      simp only [decide_eq_true_eq,eq,taken]
      split
      · rfl
      · exact congrArg (fun p => {s28 with pc := p}) (advanceAt (s := s28) H28.pc 4)
    obtain ⟨u32,f28,H32⟩ := branch (s := s28) H28 (by decide) (by unfold lengthOf;decide) (br 13 6 100 .BLTU)
      (by cases shape a <;> decide) (decode28 _ _ H28.board)
      (retireBltu _ s28 H28.agree H28.board 13 6 100 (by
        change Sail.BitVec.access (s28.pc + (100 : BitVec 13).signExtend 64) 0 = 0#1
        rw [taken];apply access0_of_mod2
        have := H28.code.aligned
        unfold pcAt
        rw [BitVec.toNat_add,BitVec.toNat_ofNat]
        omega)) rfl _ cpu rfl
    generalize pcAt e (if current a < a.query.toNat then 128 else 32) = pc28 at f28 H32
    let s32 := {s28 with pc := pc28}
    change Ready e (shape a) (if current a < a.query.toNat then 128 else 32) u32 s32 at H32
    have rest : Runs e m a u32 s32 (if current a < a.query.toNat then invalidLog e else
        quiet e 32 :: quiet e 36 :: (if a.query.toNat = prev a then quiet e 40 :: selectedLog e a else invalidLog e)) := by
      by_cases future : current a < a.query.toNat
      · simp only [ite_eq_left future] at H32 ⊢
        exact finish ha H32 (status := 3) (by decide) (by change Post m a 3 s0.mem;rw [mem];exact invalid m (by unfold Recent prev;omega)) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 3) rfl (decode128 _ _ H32.board) (decode132 _)
      simp only [ite_eq_right future] at H32 ⊢
      obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold lengthOf;decide) (addi 13 13 (-1))
        (by cases shape a <;> decide) (decode32 _ _ H32.board) (retireAddi _ _ H32.agree H32.board _ _ _) rfl
        13 (addr (prev a)) (by decide) (by
          change cpuPut _ 13 (addr (current a) + (-1)) = _
          rw [show current a = prev a+1 by unfold prev;omega]
          unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp)
        (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
      let s36 := cpuPut (cpuAdvance s32 4) 13 (addr (prev a))
      have taken : s36.pc + (92 : BitVec 13).signExtend 64 = pcAt e 128 := by
        rw [show s36.pc = pcAt e 36 from H36.pc,pcAt,BitVec.add_assoc];rfl
      have cpu : cpuStep s36 (br 6 13 92 .BNE) = {s36 with pc := pcAt e (if a.query.toNat = prev a then 40 else 128)} := by
        have eq : (s36.reg 6 ≠ s36.reg 13) ↔ ¬a.query.toNat = prev a := by
          change addr a.query.toNat ≠ addr (prev a) ↔ _;exact not_congr (natEq _ _ bq (by omega))
        change (if decide (s36.reg 6 ≠ s36.reg 13) then {s36 with pc := s36.pc + (92 : BitVec 13).signExtend 64} else cpuAdvance s36 4) = _
        simp only [decide_eq_true_eq,eq,taken,ite_not]
        split
        · exact congrArg (fun p => {s36 with pc := p}) (advanceAt (s := s36) H36.pc 4)
        · rfl
      obtain ⟨u40,f36,H40⟩ := branch (s := s36) H36 (by decide) (by unfold lengthOf;decide) (br 6 13 92 .BNE)
        (by cases shape a <;> decide) (decode36 _ _ H36.board)
        (retireBne _ s36 H36.agree H36.board 6 13 92 (by decide) (H36.even (by decide) (by unfold lengthOf;decide))) rfl _ cpu rfl
      generalize pcAt e (if a.query.toNat = prev a then 40 else 128) = pc36 at f36 H40
      let s40 := {s36 with pc := pc36}
      change Ready e (shape a) (if a.query.toNat = prev a then 40 else 128) u40 s40 at H40
      have rest : Runs e m a u40 s40 (if a.query.toNat = prev a then quiet e 40 :: selectedLog e a else invalidLog e) := by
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
          exact f40.pre (selectList ha he (.inl old) _ H44 mem x10 x12 rfl)
        · simp only [ite_eq_right old] at H40 ⊢
          exact finish ha H40 (status := 3) (by decide) (by change Post m a 3 s0.mem;rw [mem];exact invalid m (by unfold Recent;omega)) (by decide) (by unfold lengthOf;decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (imm := 3) rfl (decode128 _ _ H40.board) (decode132 _)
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

end Lantern.Proofs.RISCV64.lantern_get_matching_source_attestations
