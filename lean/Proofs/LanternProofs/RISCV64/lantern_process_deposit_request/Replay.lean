import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_process_deposit_request.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_process_deposit_request

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessDepositRequest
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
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


private structure Ready (e : Env) (p : Shape) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Shape}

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ lengthOf p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17)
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

private theorem read (ha : admitted e m a) (h : Ready e (shape a) k u s)
    (even : k%2 = 0) (lim : k+4 ≤ lengthOf (shape a))
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17)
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



def endLog (e : Env) (a : Args) :=
  let k := finishAt (shape a)
  [writeLog e k a.out, quiet e (k+4), quiet e (k+8)]

def indexLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if (shape a).first then
    readLog e 108 (indexPtr a) ::
    quiet e 112 :: quiet e 116 :: (if prior m a = 2^64-1 then readLog e 120 (a.deposit+184) :: writeLog e 124 (indexPtr a) ::
    endLog e a else endLog e a)
  else endLog e a

def slotLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 100 (a.state+48) :: writeLog e 104 (prev a+184) :: indexLog e m a

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) : Nat → List Event
  | 0 => slotLog e m a
  | n+1 => readLog e 76 (a.deposit+j) ::
    writeLog e 80 (prev a+j) :: quiet e 84 :: quiet e 88 :: quiet e 92 ::
    quiet e 96 :: loopLog e m a (j+8) n

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 56 :: writeLog e 60 (prevCount a) ::
    quiet e 64 :: quiet e 68 :: quiet e 72 :: loopLog e m a 0 23

def missLog (e : Env) := [quiet e 48,quiet e 52]

def roomLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 28 ::
    quiet e 32 :: quiet e 36 :: quiet e 40 :: quiet e 44 ::
    if 192 ≤ room a then copyLog e m a else missLog e

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 4 :: readLog e 8 (base a) :: readLog e 12 (prevCount a) ::
    readLog e 16 (base a+16) :: quiet e 20 :: quiet e 24 :: if a.count >>> (shape a).bits = 0 then roomLog e m a else missLog e
private theorem finish1 (ha : admitted e m a)
    (s48 : CPU) (H48 : Ready e (shape a) 48 u s48)
    (ok : Post m a 1 s48.mem) : Runs e m a u s48 [quiet e 48,quiet e 52] := by
  obtain ⟨u48,step48,H52⟩ := setReg (s := s48) H48 (by decide) (by cases shape a <;> decide) (addi 10 0 1)
    (by cases (shape a) <;> decide) (decode48 _ _ H48.board) (retireAddi _ _ H48.agree H48.board _ _ _) rfl
    10 (1) (by decide) (rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 10 (1)
  exact step48.pre (closeWide ha H52 ok
    (by decide) (by cases shape a <;> decide) (by cases (shape a) <;> decide) (decode52 _ _ H52.board))

private theorem predecessor (n : Nat) : addr (n+1) - 1 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel ..

private theorem nz {n : Nat} (h : n < 2^64) : addr n ≠ 0 ↔ n ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,show (0 : Addr).toNat = 0 from rfl]

private theorem keep (s : CPU) (b : Lantern.Reference.Memory) (r : Reg) :
    ({cpuAdvance s 4 with mem := b} : CPU).reg r = s.reg r := rfl


private theorem stateRAM (ha : admitted e m a) {x : Nat} (h : Mutable a x 8) :
    RAMWindow (addr x) 8 := by
  unfold Mutable at h
  rw [show addr x = addr a.state + addr (x-a.state) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h.1]]
  exact ha.2.2.1.offset (by omega)

private theorem dataRAM (ha : admitted e m a) {x : Nat} (h : Inside a x 8) :
    RAMWindow (addr x) 8 := by
  rcases h with h|h
  · exact stateRAM ha h
  rw [show addr x = addr a.deposit + addr (x-a.deposit) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h.1]]
  exact ha.2.2.2.1.offset (by omega)

private theorem combine (p : Shape) (d : Nat)
    (hd : d = 0 ∨ d = 8 ∨ d = 16 ∨ d = 24 ∨ d = 160) :
    ((upper (head p) +++ 0#12).signExtend 64) + (lower (head p+d)).signExtend 64 =
      addr (head p+d) := by
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> cases p <;> rfl


private theorem done (ha : admitted e m a) (he : Entry m a) (hit : sufficient a)
    (s : CPU) (h : Ready e (shape a) (finishAt (shape a)) u s)
    (pref : Filled m a (expected m a) s.mem) (out : s.reg 14 = addr a.out) :
    Runs e m a u s (endLog e a) := by
  obtain ⟨v,w,h',written⟩ := write (s := s) ha h
    (by cases shape a <;> decide) (by cases shape a <;> decide)
    0 14 0 a.out 0 (by change s.reg 14 + 0#64 = _;rw [out,BitVec.add_zero]) rfl
    he.outFits he.outAligned ha.2.2.2.2 (by decide) (fun _ hq => Or.inl hq)
    (by cases shape a <;> decide) (decode128 _ _ h.board)
  obtain ⟨_,t,h''⟩ := setReg h' (by cases shape a <;> decide) (by cases shape a <;> decide) (addi 10 0 0)
    (by cases shape a <;> decide) (decode132 _ _ h'.board) (retireAddi _ _ h'.agree h'.board _ _ _) rfl
    10 0 (by decide) rfl
    (ev := quiet e (finishAt (shape a)+4)) (Event.mk.injEq .. |>.mpr ⟨h'.pc,h'.sp,rfl,rfl⟩)
  exact w.pre (t.pre (closeWide ha h'' (pref.finish he hit written)
    (by cases shape a <;> decide) (by cases shape a <;> decide)
    (by cases shape a <;> decide) (decode136 _ _ h''.board)))

private theorem indexStep (ha : admitted e m a) (he : Entry m a) (hit : sufficient a)
    (s108 : CPU) (H108 : Ready e (shape a) 108 u s108)
    (pref : Filled m a (prior m a) s108.mem)
    (out : s108.reg 14 = addr a.out) (ptr : s108.reg 28 = addr a.state + (upper (head (shape a)) +++ 0#12).signExtend 64)
    (src : s108.reg 5 = addr (a.deposit+184)) :
    Runs e m a u s108 (indexLog e m a) := by
  unfold indexLog
  by_cases early : (shape a).first = true
  case neg =>
    rw [ite_eq_right early]
    apply done ha he hit s108 _ (pref.skipIndex (fun z => early z.1)) out
    rwa [finishAt,ite_eq_right early]
  rw [ite_eq_left early]
  have hb := bounds he hit
  have lim := limits he
  have al := he.input.stateAligned
  have idx : Mutable a (indexPtr a) 8 := fixedInside he (by unfold indexPtr base;omega)
  have aligned : indexPtr a % 8 = 0 := by unfold indexPtr;omega
  have addrEq : s108.reg 28 + (lower (head (shape a)-48)).signExtend 64 = addr (indexPtr a) := by
    rw [ptr,BitVec.add_assoc,show (upper (head (shape a)) +++ 0#12).signExtend 64 +
      (lower (head (shape a)-48)).signExtend 64 = addr (head (shape a)-48) by cases shape a <;> rfl,
      ← BitVec.ofNat_add];rfl
  have eq108 : u64At s108.mem (indexPtr a+0) = prior m a := pref.idx.2
  obtain ⟨u108,step108,H112⟩ := read (s := s108) ha H108 (by decide) (by unfold lengthOf finishAt;rw [ite_eq_left early];decide)
    28 (indexPtr a) 8 0 (idx.inside.fits he) (aligned) (dataRAM ha idx.inside) idx.inside.rd
    7 (by decide) (lower (head (shape a)-48)) (addrEq)
    (by decide) (by cases eq : shape a <;> rw [eq] at early <;> first | contradiction | decide) (decode108 _ _ H108.board early)
  rw [eq108] at step108 H112
  let s112 := cpuPut (cpuAdvance s108 4) 7 (addr (prior m a))
  obtain ⟨u112,step112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold lengthOf finishAt;rw [ite_eq_left early];decide) (addi 7 7 1)
    (by cases (shape a) <;> decide) (decode112 _ _ H112.board early) (retireAddi _ _ H112.agree H112.board _ _ _) rfl
    7 (addr (prior m a) + 1#64) (by decide) (rfl)
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 7 (addr (prior m a) + 1#64)
  have flag116 : s116.reg 7 ≠ s116.reg 0 ↔ prior m a ≠ 2^64-1 := by
    change addr (prior m a) + 1#64 ≠ 0 ↔ _;exact not_congr (wrap _ (ProcessDepositRequest.u64At_lt ..))
  have taken116 : s116.pc + (12#13).signExtend 64 = pcAt e 128 := by
    rw [show s116.pc = pcAt e 116 from H116.pc,pcAt,BitVec.add_assoc];rfl
  have cpu116 : cpuStep s116 (br 7 0 12 .BNE) = {s116 with pc := pcAt e (if prior m a ≠ 2^64-1 then 128 else 120)} := by
    change (if decide (s116.reg 7 ≠ s116.reg 0) then {s116 with pc := s116.pc + (12#13).signExtend 64} else cpuAdvance s116 4) = _
    simp only [decide_eq_true_eq,flag116,taken116]
    split
    · rfl
    · exact congrArg (fun p => {s116 with pc := p}) (advanceAt (s := s116) H116.pc 4)
  obtain ⟨u116,step116,H120⟩ := branch (s := s116) H116 (by decide) (by unfold lengthOf finishAt;rw [ite_eq_left early];decide) (br 7 0 12 .BNE)
    (by cases (shape a) <;> decide) (decode116 _ _ H116.board early)
    (retireBne _ s116 H116.agree H116.board 7 0 12 (by decide) (H116.even (by decide) (by unfold lengthOf finishAt;rw [ite_eq_left early];decide))) rfl _ cpu116 rfl
  generalize pcAt e (if prior m a ≠ 2^64-1 then 128 else 120) = pc116 at step116 H120
  let s120 := {s116 with pc := pc116}
  change Ready e (shape a) (if prior m a ≠ 2^64-1 then 128 else 120) u116 s120 at H120
  have fin : finishAt (shape a) = 128 := by simp [finishAt,early]
  by_cases no : prior m a ≠ 2^64-1
  · rw [ite_eq_left no,← fin] at H120
    rw [ite_eq_right no]
    have rest := done ha he hit s120 H120 (pref.skipIndex (fun z => no z.2)) (by simp (config := {decide := true}) only [s120, s116, s112, putOther, putSelf, regPC, out] <;> rfl)
    exact step108.pre (step112.pre (step116.pre (rest)))
  rw [ite_eq_right no] at H120
  rw [ite_eq_left (Classical.byContradiction no)]
  have dep := currInside a (i := 184) (n := 8) (by decide)
  have eq120 : u64At s120.mem (a.deposit+184+0) = index m a := pref.source he hb
  obtain ⟨u120,step120,H124⟩ := read (s := s120) ha H120 (by decide) (by unfold lengthOf finishAt;rw [ite_eq_left early];decide)
    5 (a.deposit+184) 8 0 (dep.fits he) (by have := he.input.depositAligned;omega) (dataRAM ha dep) dep.rd
    7 (by decide) (0) (by change s120.reg 5 + 0#64 = _;simp (config := {decide := true}) only [s120, s116, s112, putOther, putSelf, regPC, src, BitVec.add_zero] <;> rfl)
    (by decide) (by cases eq : shape a <;> rw [eq] at early <;> first | contradiction | decide) (decode120 _ _ H120.board early)
  rw [eq120] at step120 H124
  let s124 := cpuPut (cpuAdvance s120 4) 7 (addr (index m a))
  obtain ⟨u124,step124,H128,w124⟩ := write (s := s124) ha H124 (by decide) (by unfold lengthOf finishAt;rw [ite_eq_left early];decide)
    7 28 (lower (head (shape a)-48)) (indexPtr a) (index m a) (by simp (config := {decide := true}) only [s124, s120, s116, s112, putOther, putSelf, regPC, addrEq] <;> rfl) (rfl) (idx.fits he)
    (aligned) (stateRAM ha idx) (ProcessDepositRequest.u64At_lt ..)
    idx.wr (by cases eq : shape a <;> rw [eq] at early <;> first | contradiction | decide) (decode124 _ _ H124.board early)
  let s128 := {cpuAdvance s124 4 with mem := store64Mem s124.mem (addr (indexPtr a)) (addr (index m a))}
  change Ready e (shape a) 128 u124 s128 at H128
  rw [← fin] at H128
  have rest := done ha he hit s128 H128 (pref.updateIndex hb ⟨early,Classical.byContradiction no⟩ w124)
    (by simp (config := {decide := true}) only [s128, s124, s120, s116, s112, putOther, putSelf, regPC, out, keep] <;> rfl)
  exact step108.pre (step112.pre (step116.pre (step120.pre (step124.pre (rest)))))

private theorem slotStep (ha : admitted e m a) (he : Entry m a) (hit : sufficient a)
    (s100 : CPU) (H100 : Ready e (shape a) 100 u s100)
    (pref : Prefix m a 184 (prior m a) s100.mem)
    (st : s100.reg 10 = addr a.state) (out : s100.reg 14 = addr a.out) (ptr : s100.reg 28 = addr a.state + (upper (head (shape a)) +++ 0#12).signExtend 64)
    (src : s100.reg 5 = addr (a.deposit+184))
    (dst : s100.reg 15 = addr (prev a+184)) :
    Runs e m a u s100 (slotLog e m a) := by
  have hb := bounds he hit
  have lim := limits he
  have al := he.input.stateAligned
  have inside : Inside a (a.state+48) 8 := (fixedInside he (by unfold base;omega)).inside
  have dest := prevInside hb (i := 184) (n := 8) (by decide)
  have eq100 : u64At s100.mem (a.state+48+0) = slot m a := pref.slotWord hb (by decide)
  obtain ⟨u100,step100,H104⟩ := read (s := s100) ha H100 (by decide) (by cases shape a <;> decide)
    10 (a.state+48) 8 0 (inside.fits he) (by omega) (dataRAM ha inside) inside.rd
    7 (by decide) (48) (by change s100.reg 10 + addr 48 = _;rw [st,← BitVec.ofNat_add])
    (by decide) (by cases shape a <;> decide) (decode100 _ _ H100.board)
  rw [eq100] at step100 H104
  let s104 := cpuPut (cpuAdvance s100 4) 7 (addr (slot m a))
  obtain ⟨u104,step104,H108,w104⟩ := write (s := s104) ha H104 (by decide) (by cases shape a <;> decide)
    7 15 (0) (prev a+184) (slot m a) (by change s104.reg 15 + 0#64 = _;simp (config := {decide := true}) only [s104, putOther, putSelf, regPC, dst, BitVec.add_zero] <;> rfl) (rfl) (dest.fits he)
    (by have := he.input.aligned;unfold prev destOff;omega) (stateRAM ha dest) (ProcessDepositRequest.u64At_lt ..)
    dest.wr (by cases (shape a) <;> decide) (decode104 _ _ H104.board)
  let s108 := {cpuAdvance s104 4 with mem := store64Mem s104.mem (addr (prev a+184)) (addr (slot m a))}
  have rest : Runs e m a u104 s108 (indexLog e m a) := by
    apply indexStep ha he hit _ H108 (pref.putSlot hb w104)
    · simp (config := {decide := true}) only [s108, s104, putOther, putSelf, regPC, keep, out] <;> rfl
    · simp (config := {decide := true}) only [s108, s104, putOther, putSelf, regPC, keep, ptr] <;> rfl
    · simp (config := {decide := true}) only [s108, s104, putOther, putSelf, regPC, keep, src] <;> rfl
  exact step100.pre (step104.pre (rest))

private theorem copyLoop (ha : admitted e m a) (he : Entry m a) (hit : sufficient a)
    (n j : Nat) (lim : j+8*(n+1) = 184)
    (s76 : CPU) (H76 : Ready e (shape a) 76 u s76)
    (pref : Prefix m a j (prior m a) s76.mem)
    (st : s76.reg 10 = addr a.state) (out : s76.reg 14 = addr a.out) (ptr : s76.reg 28 = addr a.state + (upper (head (shape a)) +++ 0#12).signExtend 64)
    (src : s76.reg 5 = addr (a.deposit+j))
    (dst : s76.reg 15 = addr (prev a+j))
    (cnt : s76.reg 17 = addr (n+1)) :
    Runs e m a u s76 (loopLog e m a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j u s76 with
  | ind n ih =>
  rw [loopLog]
  have h := bounds he hit
  have inside : Inside a (a.deposit+j) 8 := currInside a (by omega)
  have dest : Mutable a (prev a+j) 8 := prevInside h (by omega)
  have al : (a.deposit+j)%8 = 0 ∧ (prev a+j)%8 = 0 := by
    have := he.input.stateAligned
    have := he.input.depositAligned
    have := he.input.aligned
    unfold prev destOff
    omega
  obtain ⟨u76,step76,H80⟩ := read (s := s76) ha H76 (by decide) (by cases shape a <;> decide)
    5 (a.deposit+j) 8 0 (inside.fits he) al.1 (dataRAM ha inside) inside.rd 7 (by decide) 0
    (by change s76.reg 5 + 0#64 = _;rw [src,BitVec.add_zero];rfl)
    (by decide) (by cases shape a <;> decide) (decode76 _ _ H76.board)
  let s80 := cpuPut (cpuAdvance s76 4) 7 (addr (u64At s76.mem (a.deposit+j)))
  obtain ⟨u80,step80,H84,w80⟩ := write (s := s80) ha H80 (by decide) (by cases shape a <;> decide)
    7 15 (0) (prev a+j) (u64At s76.mem (a.deposit+j)) (by change s80.reg 15 + 0#64 = _;simp (config := {decide := true}) only [s80, putOther, putSelf, regPC, dst, BitVec.add_zero] <;> rfl) (rfl) (dest.fits he)
    (al.2) (stateRAM ha dest) (ProcessDepositRequest.u64At_lt ..)
    dest.wr (by cases (shape a) <;> decide) (decode80 _ _ H80.board)
  let s84 := {cpuAdvance s80 4 with mem := store64Mem s80.mem (addr (prev a+j)) (addr (u64At s76.mem (a.deposit+j)))}
  have next := pref.copyWord h (by omega) w80
  obtain ⟨u84,step84,H88⟩ := setReg (s := s84) H84 (by decide) (by cases shape a <;> decide) (addi 15 15 8)
    (by cases (shape a) <;> decide) (decode84 _ _ H84.board) (retireAddi _ _ H84.agree H84.board _ _ _) rfl
    15 (addr (prev a+j+8)) (by decide) (by
      have h : s84.reg 15 = addr (prev a+j) := by simp (config := {decide := true}) only [s84, s80, putOther, putSelf, regPC, keep, dst] <;> rfl
      change cpuPut _ 15 (s84.reg 15 + addr 8) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 15 (addr (prev a+j+8))
  obtain ⟨u88,step88,H92⟩ := setReg (s := s88) H88 (by decide) (by cases shape a <;> decide) (addi 5 5 8)
    (by cases (shape a) <;> decide) (decode88 _ _ H88.board) (retireAddi _ _ H88.agree H88.board _ _ _) rfl
    5 (addr (a.deposit+j+8)) (by decide) (by
      have h : s88.reg 5 = addr (a.deposit+j) := by simp (config := {decide := true}) only [s88, s84, s80, putOther, putSelf, regPC, keep, src] <;> rfl
      change cpuPut _ 5 (s88.reg 5 + addr 8) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 5 (addr (a.deposit+j+8))
  obtain ⟨u92,step92,H96⟩ := setReg (s := s92) H92 (by decide) (by cases shape a <;> decide) (addi 17 17 (-1))
    (by cases (shape a) <;> decide) (decode92 _ _ H92.board) (retireAddi _ _ H92.agree H92.board _ _ _) rfl
    17 (addr n) (by decide) (by change cpuPut _ 17 (s92.reg 17 + (-1 : Addr)) = _;rw [← predecessor n,BitVec.sub_eq_add_neg];simp (config := {decide := true}) only [s92, s88, s84, s80, putOther, putSelf, regPC, cnt, keep] <;> rfl)
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 17 (addr n)
  have flag96 : s96.reg 17 ≠ s96.reg 0 ↔ addr n ≠ 0 := by
    simp (config := {decide := true}) only [s96, putOther, putSelf, regPC, CPU.reg] <;> rfl
  have taken96 : s96.pc + (8172#13).signExtend 64 = pcAt e 76 := by
    rw [show s96.pc = pcAt e 96 from H96.pc,pcAt,BitVec.add_assoc];rfl
  have cpu96 : cpuStep s96 (br 17 0 8172 .BNE) = {s96 with pc := pcAt e (if addr n ≠ 0 then 76 else 100)} := by
    change (if decide (s96.reg 17 ≠ s96.reg 0) then {s96 with pc := s96.pc + (8172#13).signExtend 64} else cpuAdvance s96 4) = _
    simp only [decide_eq_true_eq,flag96,taken96]
    split
    · rfl
    · exact congrArg (fun p => {s96 with pc := p}) (advanceAt (s := s96) H96.pc 4)
  obtain ⟨u96,step96,H100⟩ := branch (s := s96) H96 (by decide) (by cases shape a <;> decide) (br 17 0 8172 .BNE)
    (by cases (shape a) <;> decide) (decode96 _ _ H96.board)
    (retireBne _ s96 H96.agree H96.board 17 0 8172 (by decide) (H96.even (by decide) (by cases shape a <;> decide))) rfl _ cpu96 rfl
  generalize pcAt e (if addr n ≠ 0 then 76 else 100) = pc96 at step96 H100
  let s100 := {s96 with pc := pc96}
  change Ready e (shape a) (if addr n ≠ 0 then 76 else 100) u96 s100 at H100
  have rest : Runs e m a u96 s100 (loopLog e m a (j+8) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)] at H100
      rw [loopLog]
      have eq : j+8 = 184 := by omega
      apply slotStep ha he hit _ H100 (by rw [← eq];exact next)
      · simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, st] <;> rfl
      · simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, out] <;> rfl
      · simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, ptr] <;> rfl
      · simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, ← Nat.add_assoc,← eq] <;> rfl
      · simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, ← Nat.add_assoc,← eq] <;> rfl
    | succ k =>
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))] at H100
      apply ih k (by omega) (j+8) (by omega) s100 H100 next
      · simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, st] <;> rfl
      · simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, out] <;> rfl
      · simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, ptr] <;> rfl
      · simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, cnt] <;> rfl
  exact step76.pre (step80.pre (step84.pre (step88.pre (step92.pre (step96.pre (rest))))))

private theorem copy (ha : admitted e m a) (he : Entry m a) (hit : sufficient a)
    (s56 : CPU) (H56 : Ready e (shape a) 56 u s56) (mem : s56.mem = m)
    (st : s56.reg 10 = addr a.state) (out : s56.reg 14 = addr a.out) (ptr : s56.reg 28 = addr a.state + (upper (head (shape a)) +++ 0#12).signExtend 64)
    (src : s56.reg 11 = addr a.deposit)
    (dest : s56.reg 15 = addr (destOff a))
    (nc : s56.reg 6 = addr a.count) : Runs e m a u s56 (copyLog e m a) := by
  have pi : Mutable a (prevCount a) 8 := fixedInside he (by unfold prevCount base;omega)
  have lim := limits he
  have al := he.input.stateAligned
  obtain ⟨u56,step56,H60⟩ := setReg (s := s56) H56 (by decide) (by cases shape a <;> decide) (addi 6 6 1)
    (by cases (shape a) <;> decide) (decode56 _ _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
    6 (addr (a.count+1)) (by decide) (by change cpuPut _ 6 (s56.reg 6 + addr 1) = _;rw [nc,← BitVec.ofNat_add])
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 6 (addr (a.count+1))
  obtain ⟨u60,step60,H64,w60⟩ := write (s := s60) ha H60 (by decide) (by cases shape a <;> decide)
    6 28 (lower (head (shape a)+8)) (prevCount a) (a.count+1) (by change s56.reg 28 + _ = _;rw [ptr,BitVec.add_assoc,combine _ 8 (by decide),← BitVec.ofNat_add];unfold prevCount base;rw [Nat.add_assoc]) (rfl) (pi.fits he)
    (by unfold prevCount base;omega) (stateRAM ha pi) (by omega)
    pi.wr (by cases (shape a) <;> decide) (decode60 _ _ H60.board)
  let s64 := {cpuAdvance s60 4 with mem := store64Mem s60.mem (addr (prevCount a)) (addr (a.count+1))}
  change Write s56.mem (prevCount a) (a.count+1) s64.mem at w60
  rw [mem] at w60
  have pref := start (bounds he hit) w60
  obtain ⟨u64,step64,H68⟩ := setReg (s := s64) H64 (by decide) (by cases shape a <;> decide) (alu 15 10 15 .ADD)
    (by cases (shape a) <;> decide) (decode64 _ _ H64.board) (retireAdd _ _ H64.agree H64.board _ _ _) rfl
    15 (addr (prev a)) (by decide) (by change cpuPut _ 15 (s64.reg 10 + s64.reg 15) = _;simp (config := {decide := true}) only [s64, s60, putOther, putSelf, regPC, keep, st, dest, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 15 (addr (prev a))
  obtain ⟨u68,step68,H72⟩ := setReg (s := s68) H68 (by decide) (by cases shape a <;> decide) (addi 5 11 0)
    (by cases (shape a) <;> decide) (decode68 _ _ H68.board) (retireAddi _ _ H68.agree H68.board _ _ _) rfl
    5 (addr a.deposit) (by decide) (by change cpuPut _ 5 (s68.reg 11 + 0#64) = _;simp (config := {decide := true}) only [s68, s64, s60, putOther, putSelf, regPC, keep, src, BitVec.add_zero] <;> rfl)
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 5 (addr a.deposit)
  obtain ⟨u72,step72,H76⟩ := setReg (s := s72) H72 (by decide) (by cases shape a <;> decide) (addi 17 0 23)
    (by cases (shape a) <;> decide) (decode72 _ _ H72.board) (retireAddi _ _ H72.agree H72.board _ _ _) rfl
    17 (addr 23) (by decide) (rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 17 (addr 23)
  have rest : Runs e m a u72 s76 (loopLog e m a 0 23) := by
    apply copyLoop ha he hit 22 0 (by decide) _ H76 pref
    · simp (config := {decide := true}) only [s76, s72, s68, s64, s60, putOther, putSelf, regPC, keep, st] <;> rfl
    · simp (config := {decide := true}) only [s76, s72, s68, s64, s60, putOther, putSelf, regPC, keep, out] <;> rfl
    · simp (config := {decide := true}) only [s76, s72, s68, s64, s60, putOther, putSelf, regPC, keep, ptr] <;> rfl
    · simp (config := {decide := true}) only [s76, s72, s68, s64, s60, putOther, putSelf, regPC, keep, src] <;> rfl
    · simp (config := {decide := true}) only [s76, s72, s68, s64, s60, putOther, putSelf, regPC, keep, dest] <;> rfl
    · simp (config := {decide := true}) only [s76, s72, s68, s64, s60, putOther, putSelf, regPC, keep, nc] <;> rfl
  exact step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (rest)))))
private theorem subNat {x y : Nat} (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq : addr (x-y) + addr y = addr x := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (fun v => v - addr y) eq.symm).trans (BitVec.add_sub_cancel ..)


private theorem checkRoom (ha : admitted e m a) (he : Entry m a)
    (ok : a.count >>> (shape a).bits = 0)
    (s28 : CPU) (H28 : Ready e (shape a) 28 u s28) (mem : s28.mem = m)
    (st : s28.reg 10 = addr a.state) (out : s28.reg 14 = addr a.out) (ptr : s28.reg 28 = addr a.state + (upper (head (shape a)) +++ 0#12).signExtend 64)
    (src : s28.reg 11 = addr a.deposit)
    (startOff : s28.reg 15 = addr a.start)
    (nc : s28.reg 6 = addr a.count)
    (nxt : s28.reg 16 = addr a.next) : Runs e m a u s28 (roomLog e m a) := by
  unfold roomLog
  have lim := limits he
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by cases shape a <;> decide) (addi 17 0 192)
    (by cases (shape a) <;> decide) (decode28 _ _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    17 (addr 192) (by decide) (rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 17 (addr 192)
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by cases shape a <;> decide) (mulInst)
    (by cases (shape a) <;> decide) (decode32 _ _ H32.board) (retireMul _ _ H32.agree H32.board ) rfl
    5 (addr (a.count*192)) (by decide) (by
      change cpuPut (cpuAdvance s32 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed (s32.reg 6) (s32.reg 17) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact]
      simp (config := {decide := true}) only [s32, putOther, putSelf, regPC, nc, ← BitVec.ofNat_mul] <;> rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 5 (addr (a.count*192))
  obtain ⟨u36,step36,H40⟩ := setReg (s := s36) H36 (by decide) (by cases shape a <;> decide) (alu 15 15 5 .ADD)
    (by cases (shape a) <;> decide) (decode36 _ _ H36.board) (retireAdd _ _ H36.agree H36.board _ _ _) rfl
    15 (addr (destOff a)) (by decide) (by change cpuPut _ 15 (s36.reg 15 + s36.reg 5) = _;simp (config := {decide := true}) only [s36, s32, putOther, putSelf, regPC, startOff, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 15 (addr (destOff a))
  obtain ⟨u40,step40,H44⟩ := setReg (s := s40) H40 (by decide) (by cases shape a <;> decide) (alu 16 16 15 .SUB)
    (by cases (shape a) <;> decide) (decode40 _ _ H40.board) (retireSub _ _ H40.agree H40.board _ _ _) rfl
    16 (addr (room a)) (by decide) (by change cpuPut _ 16 (s40.reg 16 - s40.reg 15) = _;simp (config := {decide := true}) only [s40, s36, s32, putOther, putSelf, regPC, nxt, subNat lim.2.2.2.1] <;> rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 16 (addr (room a))
  have flag44 : (s44.reg 17).toNat ≤ (s44.reg 16).toNat ↔ 192 ≤ room a := by
    have rt : s44.reg 16 = addr (room a) := by simp (config := {decide := true}) only [s44, s40, s36, s32, putOther, putSelf, regPC] <;> rfl
    have req : s44.reg 17 = addr 192 := by simp (config := {decide := true}) only [s44, s40, s36, s32, putOther, putSelf, regPC] <;> rfl
    have ub : room a < 2^64 := by unfold room;unfold destOff at *;omega
    rw [rt,req,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 192 < 2^64),Nat.mod_eq_of_lt ub]
  have taken44 : s44.pc + (12#13).signExtend 64 = pcAt e 56 := by
    rw [show s44.pc = pcAt e 44 from H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu44 : cpuStep s44 (br 16 17 12 .BGEU) = {s44 with pc := pcAt e (if 192 ≤ room a then 56 else 48)} := by
    change (if decide ((s44.reg 17).toNat ≤ (s44.reg 16).toNat) then {s44 with pc := s44.pc + (12#13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,flag44,taken44]
    split
    · rfl
    · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u44,step44,H48⟩ := branch (s := s44) H44 (by decide) (by cases shape a <;> decide) (br 16 17 12 .BGEU)
    (by cases (shape a) <;> decide) (decode44 _ _ H44.board)
    (retireBgeu _ s44 H44.agree H44.board 16 17 12 (by decide) (H44.even (by decide) (by cases shape a <;> decide))) rfl _ cpu44 rfl
  generalize pcAt e (if 192 ≤ room a then 56 else 48) = pc44 at step44 H48
  let s48 := {s44 with pc := pc44}
  change Ready e (shape a) (if 192 ≤ room a then 56 else 48) u44 s48 at H48
  by_cases fit : 192 ≤ room a
  · rw [ite_eq_left fit] at H48 ⊢
    have rest : Runs e m a u44 s48 (copyLog e m a) := by
      apply copy ha he ((enough he).mpr ⟨ok,fit⟩) _ H48 mem
      · simp (config := {decide := true}) only [s48, s44, s40, s36, s32, putOther, putSelf, regPC, st] <;> rfl
      · simp (config := {decide := true}) only [s48, s44, s40, s36, s32, putOther, putSelf, regPC, out] <;> rfl
      · simp (config := {decide := true}) only [s48, s44, s40, s36, s32, putOther, putSelf, regPC, ptr] <;> rfl
      · simp (config := {decide := true}) only [s48, s44, s40, s36, s32, putOther, putSelf, regPC, src] <;> rfl
      · simp (config := {decide := true}) only [s48, s44, s40, s36, s32, putOther, putSelf, regPC, nxt] <;> rfl
      · simp (config := {decide := true}) only [s48, s44, s40, s36, s32, putOther, putSelf, regPC, nc] <;> rfl
    exact step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (rest)))))
  rw [ite_eq_right fit] at H48 ⊢
  have bad : Post m a 1 s48.mem := by
    change Post m a 1 s28.mem
    rw [mem];exact postError (fun h => fit ((enough he).mp h).2)
  have rest := finish1 ha _ H48 bad
  exact step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (rest)))))

private theorem startBody (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e (shape a) 0 u s0) (mem : s0.mem = m)
    (st : s0.reg 10 = addr a.state) (src : s0.reg 11 = addr a.deposit)
    (out : s0.reg 14 = addr a.out) : Runs e m a u s0 (footprint e m a) := by
  have lim := limits he
  have al := he.input.stateAligned
  unfold footprint
  obtain ⟨u0,step0,H4⟩ := setReg (s := s0) H0 (by decide) (by cases shape a <;> decide) (high 28 (head (shape a)))
    (by cases (shape a) <;> decide) (decode0 _ _ H0.board) (retireHigh 28 (head (shape a)) _ _ H0.agree H0.board ) rfl
    28 ((upper (head (shape a)) +++ 0#12).signExtend 64) (by decide) (rfl)
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s0 4) 28 ((upper (head (shape a)) +++ 0#12).signExtend 64)
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by cases shape a <;> decide) (alu 28 10 28 .ADD)
    (by cases (shape a) <;> decide) (decode4 _ _ H4.board) (retireAdd _ _ H4.agree H4.board _ _ _) rfl
    28 (addr a.state + (upper (head (shape a)) +++ 0#12).signExtend 64) (by decide) (by change cpuPut _ 28 (s4.reg 10 + s4.reg 28) = _;simp (config := {decide := true}) only [s4, putOther, putSelf, regPC, st] <;> rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 28 (addr a.state + (upper (head (shape a)) +++ 0#12).signExtend 64)
  have inside8 : Inside a (base a) 8 := (fixedInside he (by simp only [prevCount,base];omega)).inside
  have eq8 : u64At s8.mem (base a+0) = a.start := by change u64At s0.mem _ = _;rw [mem];exact (headerEq he).1
  obtain ⟨u8,step8,H12⟩ := read (s := s8) ha H8 (by decide) (by cases shape a <;> decide)
    28 (base a) 8 0 (inside8.fits he) (by simp only [prevCount,base];omega) (dataRAM ha inside8) inside8.rd
    15 (by decide) (lower (head (shape a)+0)) (by
      have t : s8.reg 28 = addr a.state + (upper (head (shape a)) +++ 0#12).signExtend 64 := by simp (config := {decide := true}) only [s8, s4, putOther, putSelf, regPC] <;> rfl
      rw [t,BitVec.add_assoc,combine _ 0 (by decide),← BitVec.ofNat_add]
      simp only [prevCount,base,Nat.add_assoc,Nat.add_zero])
    (by decide) (by cases shape a <;> decide) (decode8 _ _ H8.board)
  rw [eq8] at step8 H12
  let s12 := cpuPut (cpuAdvance s8 4) 15 (addr (a.start))
  have inside12 : Inside a (prevCount a) 8 := (fixedInside he (by simp only [prevCount,base];omega)).inside
  have eq12 : u64At s12.mem (prevCount a+0) = a.count := by change u64At s0.mem _ = _;rw [mem];exact (headerEq he).2.1
  obtain ⟨u12,step12,H16⟩ := read (s := s12) ha H12 (by decide) (by cases shape a <;> decide)
    28 (prevCount a) 8 0 (inside12.fits he) (by simp only [prevCount,base];omega) (dataRAM ha inside12) inside12.rd
    6 (by decide) (lower (head (shape a)+8)) (by
      have t : s12.reg 28 = addr a.state + (upper (head (shape a)) +++ 0#12).signExtend 64 := by simp (config := {decide := true}) only [s12, s8, s4, putOther, putSelf, regPC] <;> rfl
      rw [t,BitVec.add_assoc,combine _ 8 (by decide),← BitVec.ofNat_add]
      simp only [prevCount,base,Nat.add_assoc,Nat.add_zero])
    (by decide) (by cases shape a <;> decide) (decode12 _ _ H12.board)
  rw [eq12] at step12 H16
  let s16 := cpuPut (cpuAdvance s12 4) 6 (addr (a.count))
  have inside16 : Inside a (base a+16) 8 := (fixedInside he (by simp only [prevCount,base];omega)).inside
  have eq16 : u64At s16.mem (base a+16+0) = a.next := by change u64At s0.mem _ = _;rw [mem];exact (headerEq he).2.2
  obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by cases shape a <;> decide)
    28 (base a+16) 8 0 (inside16.fits he) (by simp only [prevCount,base];omega) (dataRAM ha inside16) inside16.rd
    16 (by decide) (lower (head (shape a)+16)) (by
      have t : s16.reg 28 = addr a.state + (upper (head (shape a)) +++ 0#12).signExtend 64 := by simp (config := {decide := true}) only [s16, s12, s8, s4, putOther, putSelf, regPC] <;> rfl
      rw [t,BitVec.add_assoc,combine _ 16 (by decide),← BitVec.ofNat_add]
      simp only [prevCount,base,Nat.add_assoc,Nat.add_zero])
    (by decide) (by cases shape a <;> decide) (decode16 _ _ H16.board)
  rw [eq16] at step16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 16 (addr (a.next))
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by cases shape a <;> decide) (lantern_store_size.shift 5 6 (BitVec.ofNat 6 (shape a).bits) .SRLI)
    (by cases (shape a) <;> decide) (decode20 _ _ H20.board) (retireSrl _ _ H20.agree H20.board _ _ _) rfl
    5 (addr (a.count >>> (shape a).bits)) (by decide) (by
      have t : s20.reg 6 = addr a.count := by simp (config := {decide := true}) only [s20, s16, s12, s8, s4, putOther, putSelf, regPC] <;> rfl
      change cpuPut _ 5 (s20.reg 6 >>> (BitVec.ofNat 6 (shape a).bits).toNat) = _
      rw [t,show (BitVec.ofNat 6 (shape a).bits).toNat = (shape a).bits by cases shape a <;> decide,shiftNat he])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 5 (addr (a.count >>> (shape a).bits))
  have flag24 : s24.reg 5 ≠ s24.reg 0 ↔ a.count >>> (shape a).bits ≠ 0 := by
    change addr (a.count >>> (shape a).bits) ≠ 0 ↔ _;exact not_congr (shifted he)
  have taken24 : s24.pc + (24#13).signExtend 64 = pcAt e 48 := by
    rw [show s24.pc = pcAt e 24 from H24.pc,pcAt,BitVec.add_assoc];rfl
  have cpu24 : cpuStep s24 (br 5 0 24 .BNE) = {s24 with pc := pcAt e (if a.count >>> (shape a).bits ≠ 0 then 48 else 28)} := by
    change (if decide (s24.reg 5 ≠ s24.reg 0) then {s24 with pc := s24.pc + (24#13).signExtend 64} else cpuAdvance s24 4) = _
    simp only [decide_eq_true_eq,flag24,taken24]
    split
    · rfl
    · exact congrArg (fun p => {s24 with pc := p}) (advanceAt (s := s24) H24.pc 4)
  obtain ⟨u24,step24,H28⟩ := branch (s := s24) H24 (by decide) (by cases shape a <;> decide) (br 5 0 24 .BNE)
    (by cases (shape a) <;> decide) (decode24 _ _ H24.board)
    (retireBne _ s24 H24.agree H24.board 5 0 24 (by decide) (H24.even (by decide) (by cases shape a <;> decide))) rfl _ cpu24 rfl
  generalize pcAt e (if a.count >>> (shape a).bits ≠ 0 then 48 else 28) = pc24 at step24 H28
  let s28 := {s24 with pc := pc24}
  change Ready e (shape a) (if a.count >>> (shape a).bits ≠ 0 then 48 else 28) u24 s28 at H28
  by_cases ok : a.count >>> (shape a).bits = 0
  · rw [ite_eq_right (by exact fun h => h ok)] at H28
    rw [ite_eq_left ok]
    have rest : Runs e m a u24 s28 (roomLog e m a) := by
      apply checkRoom ha he ok _ H28 mem
      · simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, st] <;> rfl
      · simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, out] <;> rfl
      · simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, st] <;> rfl
      · simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, src] <;> rfl
      · simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, st] <;> rfl
      · simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, st] <;> rfl
      · simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, st] <;> rfl
    exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (rest)))))))
  rw [ite_eq_left ok] at H28
  rw [ite_eq_right ok]
  have bad : Post m a 1 s28.mem := by
    change Post m a 1 s0.mem
    rw [mem];exact postError (fun h => ok ((enough he).mp h).1)
  have rest := finish1 ha _ H28 bad
  exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (rest)))))))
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

  have H0 : Ready e (shape a) 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.state := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.deposit := h.argRegs 1 (by simp [argsList])
  have arg4 : s0.reg 14 = addr a.out := h.argRegs 4 (by simp [argsList])
  have run := startBody ha he s0 H0 mem arg0 arg1 arg4
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_process_deposit_request
