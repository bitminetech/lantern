import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_checkpoint_is.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_checkpoint_is

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CheckpointIs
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n off : Nat) (mem : s.mem = m)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off)) :
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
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
  have val : read64Mem s.mem (s.reg base + imm.signExtend 64) = addr (u64At m (p + off)) := by
    rw [ptr, mem, read64Mem_eq_ofNat_u64At m _ fit]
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 28 → r ≠ 29 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 28 ∧ r ≠ 29) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 148) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 148)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 28 → r ≠ 29 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 148)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 11 ∨ dst = 12 ∨ dst = 28 ∨ dst = 29)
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

private theorem read (ha : admitted e m a) (h : Ready e a.shape k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 148)
    (base : Reg) (p n off : Nat) (mem : s.mem = m)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 11 ∨ rd = 12 ∨ rd = 28 ∨ rd = 29)
    (wide : isRVC (half a.shape k) = false) (dec : Dec32 a.shape u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.shape (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off mem hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e a.shape k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 148)
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half a.shape k) = false) (dec : Dec32 a.shape u k (publish src base off)) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e k p) ∧ Ready e a.shape (k+4) v dest ∧ Write s.mem p val post := by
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
  have code : Placed a.shape e.canRead e.base post := by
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


private theorem close (ha : admitted e m a) (h : Ready e p k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+2 ≤ 148) (room : k+4 ≤ 148 ∨ k%4 = 2)
    (wide : isRVC (half p k) = true) (dec : Dec16 p u k returnInst) :
    Runs e m a u s [quiet e k] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code k evenK lim h.pc room returnInst wide dec rt
  let final : Final := ⟨v,cpuStep s returnInst⟩
  have obs : (⟨s.pc,s.reg 2,accesses s returnInst,none⟩ : Event) = quiet e k := by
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 148)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



set_option maxHeartbeats 1800000
private theorem finish (ha : admitted e m a) (h : Ready e p 144 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 144,quiet e 146] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 144 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode144 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 146 v b := by
    refine ⟨advanceAt (s := s) (i := 144) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5)
  have frag : Fragment e u s v b (quiet e 144) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode146 _ _ bd))


private theorem closeWide (ha : admitted e m a) (h : Ready e p k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+4 ≤ 148)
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


def finishLog (e : Env) (a : Args) (i : Nat) :=
  [readLog e 76 (row a i), readLog e 80 (a.slot+8), quiet e 84,
   readLog e 88 (row a i+8),readLog e 92 (a.slot+16),quiet e 96,quiet e 100,
   readLog e 104 (row a i+16),readLog e 108 (a.slot+24),quiet e 112,quiet e 116,
   readLog e 120 (row a i+24),readLog e 124 (a.slot+32),quiet e 128,quiet e 132,
   quiet e 136,writeLog e 140 a.out,quiet e 144,quiet e 146]

private theorem commit (ha : admitted e m a) (he : Entry m a)
    {s76 : CPU} (H76 : Ready e a.shape 76 u s76) (mem76 : s76.mem = m) (i : Nat)
    (live : i < a.size) (ptr : s76.reg 15 = addr (row a i)) (cp : s76.reg 12 = addr a.slot)
    (hit : ref m a = (0,some (matchesRoot m a i))) :
    Runs e m a u s76 (finishLog e a i) := by
  have fit := bounds he live
  obtain ⟨u76,step76,H80⟩ := read (s := s76) ha H76 (by decide) (by decide)
    15 a.store a.extent (offset a i+0) mem76 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    14 (by omega) 0 (by
      rw [ptr,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode76 _ _ H76.board)
  rw [← Nat.add_assoc] at step76 H80
  let s80 := cpuPut (cpuAdvance s76 4) 14 (addr (u64At m (row a i+0)))
  have mem80 : s80.mem = m := by simp only [s80,cpuPut_mem,cpuAdvance_mem,mem76]
  have v80_14 : s80.reg 14 = addr (u64At m (row a i+0)) := putSelf _ _ _ _ (by decide)
  have v80_15 : s80.reg 15 = addr (row a i) := (putOther s76 4 14 15 _ (by decide)).trans ptr
  have v80_12 : s80.reg 12 = addr a.slot := (putOther s76 4 14 12 _ (by decide)).trans cp
  obtain ⟨u80,step80,H84⟩ := read (s := s80) ha H80 (by decide) (by decide)
    12 a.slot 40 8 mem80 he.slotFit
    (by have := he.slotAligned;omega) ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr h))
    6 (by omega) 8 (by
      rw [v80_12];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode80 _ _ H80.board)
  let s84 := cpuPut (cpuAdvance s80 4) 6 (addr (u64At m (a.slot+8)))
  have mem84 : s84.mem = m := by simp only [s84,cpuPut_mem,cpuAdvance_mem,mem80]
  have v84_6 : s84.reg 6 = addr (u64At m (a.slot+8)) := putSelf _ _ _ _ (by decide)
  have v84_14 : s84.reg 14 = addr (u64At m (row a i+0)) := (putOther s80 4 6 14 _ (by decide)).trans v80_14
  have v84_15 : s84.reg 15 = addr (row a i) := (putOther s80 4 6 15 _ (by decide)).trans v80_15
  have v84_12 : s84.reg 12 = addr a.slot := (putOther s80 4 6 12 _ (by decide)).trans v80_12
  obtain ⟨u84,step84,H88⟩ := setReg (s := s84) H84 (by decide) (by decide) (alu 14 14 6 .XOR)
    (by cases a.shape <;> decide) (decode84 _ _ H84.board) (retireXor _ _ H84.agree H84.board 14) rfl
    14 (diff m a i 0) (by decide) (by
      change cpuPut _ 14 (s84.reg 14 ^^^ s84.reg 6) = _
      rw [v84_14,v84_6];rfl)
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 14 (diff m a i 0)
  have mem88 : s88.mem = m := by simp only [s88,cpuPut_mem,cpuAdvance_mem,mem84]
  have v88_14 : s88.reg 14 = diff m a i 0 := putSelf _ _ _ _ (by decide)
  have v88_15 : s88.reg 15 = addr (row a i) := (putOther s84 4 14 15 _ (by decide)).trans v84_15
  have v88_12 : s88.reg 12 = addr a.slot := (putOther s84 4 14 12 _ (by decide)).trans v84_12
  obtain ⟨u88,step88,H92⟩ := read (s := s88) ha H88 (by decide) (by decide)
    15 a.store a.extent (offset a i+8) mem88 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 8 (by
      rw [v88_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode88 _ _ H88.board)
  rw [← Nat.add_assoc] at step88 H92
  let s92 := cpuPut (cpuAdvance s88 4) 7 (addr (u64At m (row a i+8)))
  have mem92 : s92.mem = m := by simp only [s92,cpuPut_mem,cpuAdvance_mem,mem88]
  have v92_7 : s92.reg 7 = addr (u64At m (row a i+8)) := putSelf _ _ _ _ (by decide)
  have v92_14 : s92.reg 14 = diff m a i 0 := (putOther s88 4 7 14 _ (by decide)).trans v88_14
  have v92_15 : s92.reg 15 = addr (row a i) := (putOther s88 4 7 15 _ (by decide)).trans v88_15
  have v92_12 : s92.reg 12 = addr a.slot := (putOther s88 4 7 12 _ (by decide)).trans v88_12
  obtain ⟨u92,step92,H96⟩ := read (s := s92) ha H92 (by decide) (by decide)
    12 a.slot 40 16 mem92 he.slotFit
    (by have := he.slotAligned;omega) ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr h))
    6 (by omega) 16 (by
      rw [v92_12];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode92 _ _ H92.board)
  let s96 := cpuPut (cpuAdvance s92 4) 6 (addr (u64At m (a.slot+16)))
  have mem96 : s96.mem = m := by simp only [s96,cpuPut_mem,cpuAdvance_mem,mem92]
  have v96_6 : s96.reg 6 = addr (u64At m (a.slot+16)) := putSelf _ _ _ _ (by decide)
  have v96_14 : s96.reg 14 = diff m a i 0 := (putOther s92 4 6 14 _ (by decide)).trans v92_14
  have v96_7 : s96.reg 7 = addr (u64At m (row a i+8)) := (putOther s92 4 6 7 _ (by decide)).trans v92_7
  have v96_15 : s96.reg 15 = addr (row a i) := (putOther s92 4 6 15 _ (by decide)).trans v92_15
  have v96_12 : s96.reg 12 = addr a.slot := (putOther s92 4 6 12 _ (by decide)).trans v92_12
  obtain ⟨u96,step96,H100⟩ := setReg (s := s96) H96 (by decide) (by decide) (alu 7 7 6 .XOR)
    (by cases a.shape <;> decide) (decode96 _ _ H96.board) (retireXor _ _ H96.agree H96.board 7) rfl
    7 (diff m a i 8) (by decide) (by
      change cpuPut _ 7 (s96.reg 7 ^^^ s96.reg 6) = _
      rw [v96_7,v96_6];rfl)
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 7 (diff m a i 8)
  have mem100 : s100.mem = m := by simp only [s100,cpuPut_mem,cpuAdvance_mem,mem96]
  have v100_7 : s100.reg 7 = diff m a i 8 := putSelf _ _ _ _ (by decide)
  have v100_14 : s100.reg 14 = diff m a i 0 := (putOther s96 4 7 14 _ (by decide)).trans v96_14
  have v100_15 : s100.reg 15 = addr (row a i) := (putOther s96 4 7 15 _ (by decide)).trans v96_15
  have v100_12 : s100.reg 12 = addr a.slot := (putOther s96 4 7 12 _ (by decide)).trans v96_12
  obtain ⟨u100,step100,H104⟩ := setReg (s := s100) H100 (by decide) (by decide) (alu 14 14 7 .OR)
    (by cases a.shape <;> decide) (decode100 _ _ H100.board) (retireOr _ _ H100.agree H100.board) rfl
    14 ((diff m a i 0 ||| diff m a i 8)) (by decide) (by
      change cpuPut _ 14 (s100.reg 14 ||| s100.reg 7) = _
      rw [v100_14,v100_7])
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 14 ((diff m a i 0 ||| diff m a i 8))
  have mem104 : s104.mem = m := by simp only [s104,cpuPut_mem,cpuAdvance_mem,mem100]
  have v104_14 : s104.reg 14 = (diff m a i 0 ||| diff m a i 8) := putSelf _ _ _ _ (by decide)
  have v104_15 : s104.reg 15 = addr (row a i) := (putOther s100 4 14 15 _ (by decide)).trans v100_15
  have v104_12 : s104.reg 12 = addr a.slot := (putOther s100 4 14 12 _ (by decide)).trans v100_12
  obtain ⟨u104,step104,H108⟩ := read (s := s104) ha H104 (by decide) (by decide)
    15 a.store a.extent (offset a i+16) mem104 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 16 (by
      rw [v104_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode104 _ _ H104.board)
  rw [← Nat.add_assoc] at step104 H108
  let s108 := cpuPut (cpuAdvance s104 4) 7 (addr (u64At m (row a i+16)))
  have mem108 : s108.mem = m := by simp only [s108,cpuPut_mem,cpuAdvance_mem,mem104]
  have v108_7 : s108.reg 7 = addr (u64At m (row a i+16)) := putSelf _ _ _ _ (by decide)
  have v108_14 : s108.reg 14 = (diff m a i 0 ||| diff m a i 8) := (putOther s104 4 7 14 _ (by decide)).trans v104_14
  have v108_15 : s108.reg 15 = addr (row a i) := (putOther s104 4 7 15 _ (by decide)).trans v104_15
  have v108_12 : s108.reg 12 = addr a.slot := (putOther s104 4 7 12 _ (by decide)).trans v104_12
  obtain ⟨u108,step108,H112⟩ := read (s := s108) ha H108 (by decide) (by decide)
    12 a.slot 40 24 mem108 he.slotFit
    (by have := he.slotAligned;omega) ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr h))
    6 (by omega) 24 (by
      rw [v108_12];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode108 _ _ H108.board)
  let s112 := cpuPut (cpuAdvance s108 4) 6 (addr (u64At m (a.slot+24)))
  have mem112 : s112.mem = m := by simp only [s112,cpuPut_mem,cpuAdvance_mem,mem108]
  have v112_6 : s112.reg 6 = addr (u64At m (a.slot+24)) := putSelf _ _ _ _ (by decide)
  have v112_14 : s112.reg 14 = (diff m a i 0 ||| diff m a i 8) := (putOther s108 4 6 14 _ (by decide)).trans v108_14
  have v112_7 : s112.reg 7 = addr (u64At m (row a i+16)) := (putOther s108 4 6 7 _ (by decide)).trans v108_7
  have v112_15 : s112.reg 15 = addr (row a i) := (putOther s108 4 6 15 _ (by decide)).trans v108_15
  have v112_12 : s112.reg 12 = addr a.slot := (putOther s108 4 6 12 _ (by decide)).trans v108_12
  obtain ⟨u112,step112,H116⟩ := setReg (s := s112) H112 (by decide) (by decide) (alu 7 7 6 .XOR)
    (by cases a.shape <;> decide) (decode112 _ _ H112.board) (retireXor _ _ H112.agree H112.board 7) rfl
    7 (diff m a i 16) (by decide) (by
      change cpuPut _ 7 (s112.reg 7 ^^^ s112.reg 6) = _
      rw [v112_7,v112_6];rfl)
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 7 (diff m a i 16)
  have mem116 : s116.mem = m := by simp only [s116,cpuPut_mem,cpuAdvance_mem,mem112]
  have v116_7 : s116.reg 7 = diff m a i 16 := putSelf _ _ _ _ (by decide)
  have v116_14 : s116.reg 14 = (diff m a i 0 ||| diff m a i 8) := (putOther s112 4 7 14 _ (by decide)).trans v112_14
  have v116_15 : s116.reg 15 = addr (row a i) := (putOther s112 4 7 15 _ (by decide)).trans v112_15
  have v116_12 : s116.reg 12 = addr a.slot := (putOther s112 4 7 12 _ (by decide)).trans v112_12
  obtain ⟨u116,step116,H120⟩ := setReg (s := s116) H116 (by decide) (by decide) (alu 14 14 7 .OR)
    (by cases a.shape <;> decide) (decode116 _ _ H116.board) (retireOr _ _ H116.agree H116.board) rfl
    14 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16)) (by decide) (by
      change cpuPut _ 14 (s116.reg 14 ||| s116.reg 7) = _
      rw [v116_14,v116_7])
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  let s120 := cpuPut (cpuAdvance s116 4) 14 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16))
  have mem120 : s120.mem = m := by simp only [s120,cpuPut_mem,cpuAdvance_mem,mem116]
  have v120_14 : s120.reg 14 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := putSelf _ _ _ _ (by decide)
  have v120_15 : s120.reg 15 = addr (row a i) := (putOther s116 4 14 15 _ (by decide)).trans v116_15
  have v120_12 : s120.reg 12 = addr a.slot := (putOther s116 4 14 12 _ (by decide)).trans v116_12
  obtain ⟨u120,step120,H124⟩ := read (s := s120) ha H120 (by decide) (by decide)
    15 a.store a.extent (offset a i+24) mem120 he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by omega) 24 (by
      rw [v120_15,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode120 _ _ H120.board)
  rw [← Nat.add_assoc] at step120 H124
  let s124 := cpuPut (cpuAdvance s120 4) 7 (addr (u64At m (row a i+24)))
  have mem124 : s124.mem = m := by simp only [s124,cpuPut_mem,cpuAdvance_mem,mem120]
  have v124_7 : s124.reg 7 = addr (u64At m (row a i+24)) := putSelf _ _ _ _ (by decide)
  have v124_14 : s124.reg 14 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := (putOther s120 4 7 14 _ (by decide)).trans v120_14
  have v124_12 : s124.reg 12 = addr a.slot := (putOther s120 4 7 12 _ (by decide)).trans v120_12
  obtain ⟨u124,step124,H128⟩ := read (s := s124) ha H124 (by decide) (by decide)
    12 a.slot 40 32 mem124 he.slotFit
    (by have := he.slotAligned;omega) ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr h))
    6 (by omega) 32 (by
      rw [v124_12];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode124 _ _ H124.board)
  let s128 := cpuPut (cpuAdvance s124 4) 6 (addr (u64At m (a.slot+32)))
  have mem128 : s128.mem = m := by simp only [s128,cpuPut_mem,cpuAdvance_mem,mem124]
  have v128_6 : s128.reg 6 = addr (u64At m (a.slot+32)) := putSelf _ _ _ _ (by decide)
  have v128_14 : s128.reg 14 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := (putOther s124 4 6 14 _ (by decide)).trans v124_14
  have v128_7 : s128.reg 7 = addr (u64At m (row a i+24)) := (putOther s124 4 6 7 _ (by decide)).trans v124_7
  obtain ⟨u128,step128,H132⟩ := setReg (s := s128) H128 (by decide) (by decide) (alu 7 7 6 .XOR)
    (by cases a.shape <;> decide) (decode128 _ _ H128.board) (retireXor _ _ H128.agree H128.board 7) rfl
    7 (diff m a i 24) (by decide) (by
      change cpuPut _ 7 (s128.reg 7 ^^^ s128.reg 6) = _
      rw [v128_7,v128_6];rfl)
    (ev := quiet e 128) (Event.mk.injEq .. |>.mpr ⟨H128.pc,H128.sp,rfl,rfl⟩)
  let s132 := cpuPut (cpuAdvance s128 4) 7 (diff m a i 24)
  have mem132 : s132.mem = m := by simp only [s132,cpuPut_mem,cpuAdvance_mem,mem128]
  have v132_7 : s132.reg 7 = diff m a i 24 := putSelf _ _ _ _ (by decide)
  have v132_14 : s132.reg 14 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := (putOther s128 4 7 14 _ (by decide)).trans v128_14
  obtain ⟨u132,step132,H136⟩ := setReg (s := s132) H132 (by decide) (by decide) (alu 14 14 7 .OR)
    (by cases a.shape <;> decide) (decode132 _ _ H132.board) (retireOr _ _ H132.agree H132.board) rfl
    14 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24)) (by decide) (by
      change cpuPut _ 14 (s132.reg 14 ||| s132.reg 7) = _
      rw [v132_14,v132_7])
    (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
  let s136 := cpuPut (cpuAdvance s132 4) 14 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24))
  have mem136 : s136.mem = m := by simp only [s136,cpuPut_mem,cpuAdvance_mem,mem132]
  have v136_14 : s136.reg 14 = (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24) := putSelf _ _ _ _ (by decide)

  have isZero : (s136.reg 14).toNat < (1#64).toNat ↔ mask m a i = 0 := by
    rw [show s136.reg 14 = mask m a i from v136_14,← BitVec.toNat_inj]
    change _ < 1 ↔ _ = 0
    omega
  obtain ⟨u136,step136,H140⟩ := setReg (s := s136) H136 (by decide) (by decide) (flagOp)
    (by cases a.shape <;> decide) (decode136 _ _ H136.board) (retireFlag _ _ H136.agree H136.board) rfl
    14 (addr (matchesRoot m a i)) (by decide) (by
      change cpuPut _ 14 (if (s136.reg 14).toNat < (1#64).toNat then 1 else 0) = _
      simp only [isZero]; exact congrArg (cpuPut (cpuAdvance s136 4) 14) (flag ..))
    (ev := quiet e 136) (Event.mk.injEq .. |>.mpr ⟨H136.pc,H136.sp,rfl,rfl⟩)
  let s140 := cpuPut (cpuAdvance s136 4) 14 (addr (matchesRoot m a i))
  have mem140 : s140.mem = m := by simp only [s140,cpuPut_mem,cpuAdvance_mem,mem136]
  have v140_14 : s140.reg 14 = addr (matchesRoot m a i) := putSelf _ _ _ _ (by decide)

  have out : s140.reg 13 = addr a.out :=
    (H140.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList]))
  obtain ⟨v,st140,B,w⟩ := write ha H140 (by decide) (by decide) 14 13 0 a.out (matchesRoot m a i)
    ((BitVec.add_zero _).trans out) v140_14 he.outFits he.outAligned ha.2.2.2.2.2
    (by have := flagBound m a i;omega) (fun _ h => h)
    (by cases a.shape <;> decide) (decode140 _ _ H140.board)
  have transport {p n f} (w : Write s140.mem p n f) : Write m p n f := mem140 ▸ w
  have done := st140.pre (finish ha B (postHit he hit (transport w)))
  exact step76.pre (step80.pre (step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (step104.pre (step108.pre (step112.pre (step116.pre (step120.pre (step124.pre (step128.pre (step132.pre (step136.pre (done))))))))))))))))

def missLog (e : Env) := [quiet e 60, quiet e 64]

def walkLogRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 52 (row a i+80) :: quiet e 56 :: (if parent m a i = missing then missLog e else tail)


def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | fuel+1, i => quiet e 36 :: quiet e 40 :: readLog e 44 (row a i+64) ::
      quiet e 48 :: (if height m a i ≤ scaled m a then finishLog e a i
      else walkLogRest e m a i (walkLog e m a fuel (parent m a i)))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.slot :: quiet e 4 :: quiet e 8 :: quiet e 12 ::
    (if high m a ≠ 0 then [quiet e 68, quiet e 72] else
     readLog e 16 (a.store+264) :: quiet e 20 :: readLog e 24 a.node ::
       quiet e 28 :: quiet e 32 :: walkLog e m a a.size (index m a))

private theorem readNat (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem parentEq (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    addr (parent m a i) = -1#64 ↔ parent m a i = missing := by
  rw [← BitVec.toNat_inj,parent,readNat]
  rfl

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (fuel i : Nat) :=
  ∀ {u : SailMachine} {s : CPU}, Ready e a.shape 36 u s → s.mem = m →
    s.reg 11 = addr i → s.reg 12 = addr a.slot → s.reg 29 = addr (scaled m a) →
    s.reg 16 = addr (a.store+start) → s.reg 14 = addr a.shape.bytes → s.reg 5 = -1#64 →
    Runs e m a u s (walkLog e m a fuel i)

private theorem descend (ha : admitted e m a) (he : Entry m a) (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i))
    (bad : parent m a i = missing → ref m a = (33,none))
    {s52 : CPU} (H52 : Ready e a.shape 52 u s52) (mem : s52.mem = m) (ptr : s52.reg 15 = addr (row a i))
    (slot : s52.reg 29 = addr (scaled m a)) (base : s52.reg 16 = addr (a.store+start))
    (strideReg : s52.reg 14 = addr a.shape.bytes) (sentinel : s52.reg 5 = -1#64)
    (status : s52.reg 12 = addr a.slot) :
    Runs e m a u s52 (walkLogRest e m a i (walkLog e m a fuel (parent m a i))) := by
  have fit := bounds he live
  unfold walkLogRest
  obtain ⟨u52,step52,H56⟩ := read (s := s52) ha H52 (by decide) (by decide)
    15 a.store a.extent (offset a i+80) mem he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    11 (by omega) 80 (by
      rw [ptr,← Nat.add_assoc];exact (show addr (row a i) + addr 80 = addr (row a i + 80) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode52 _ _ H52.board)
  let s56 := cpuPut (cpuAdvance s52 4) 11 (addr (u64At m (a.store+(offset a i+80))))
  have val : s56.reg 11 = addr (parent m a i) := by
    simp only [s56,putSelf _ _ _ _ (by decide : (11 : Reg) ≠ 0),parent,row,Nat.add_assoc]
  have far : s56.reg 5 = -1#64 := by simp (config := {decide := true}) only [s56, putSelf, putOther, regPC, sentinel]
  have flag56 : s56.reg 11 ≠ s56.reg 5 ↔ parent m a i ≠ missing := by
    rw [val,far];simp only [ne_eq,parentEq]
  have taken56 : s56.pc + (8172#13).signExtend 64 = pcAt e 36 := by
    rw [H56.pc,pcAt,BitVec.add_assoc];rfl
  have cpu56 : cpuStep s56 (br 11 5 8172 .BNE) = {s56 with pc := pcAt e (if parent m a i ≠ missing then 36 else 60)} := by
    change (if decide (s56.reg 11 ≠ s56.reg 5) then {s56 with pc := s56.pc + (8172#13).signExtend 64} else cpuAdvance s56 4) = _
    simp only [decide_eq_true_eq,flag56,taken56]
    split
    · rfl
    · exact congrArg (fun p => {s56 with pc := p}) (advanceAt (s := s56) H56.pc 4)
  obtain ⟨u56,step56,H60⟩ := branch (s := s56) H56 (by decide) (by decide) (br 11 5 8172 .BNE) (by cases a.shape <;> decide) (decode56 _ _ H56.board)
    (retireBne _ s56 H56.agree H56.board 11 5 8172 (by decide) (H56.even (by decide) (by decide))) rfl
    _ cpu56 rfl
  generalize pcAt e (if parent m a i ≠ missing then 36 else 60) = pc56 at step56 H60
  let s60 := {s56 with pc := pc56}
  change Ready e a.shape (if parent m a i ≠ missing then 36 else 60) u56 s60 at H60
  by_cases lost : parent m a i = missing
  case neg =>
    rw [ite_eq_left lost] at H60
    simp only [ite_eq_right lost]
    have rest := go lost H60 mem
      (by simp (config := {decide := true}) only [s60, s56, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
    exact step52.pre (step56.pre (rest))

  rw [ite_eq_right (fun h => h lost)] at H60
  simp only [ite_eq_left lost]
  obtain ⟨u60,step60,H64⟩ := setReg (s := s60) H60 (by decide) (by decide) (addi 10 0 33)
    (by cases a.shape <;> decide) (decode60 _ _ H60.board) (retireAddi _ _ H60.agree H60.board _ _ _) rfl
    10 (33#64) (by decide) rfl
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 10 (33#64)
  have rest := closeWide ha H64 (by
    rw [show s64.reg 10 = 33#64 from putSelf _ _ _ _ (by decide),show s64.mem = m from mem]
    exact postError he (bad lost)) (by decide) (by decide) (by cases a.shape <;> decide) (decode64 _ _ H64.board)
  exact step52.pre (step56.pre (step60.pre (rest)))

private theorem inspect (ok : high m a = 0) (ha : admitted e m a) (he : Entry m a) (fuel i : Nat) (live : i < a.size)
    (correct : answer m a = walk m a (fuel+1) i)
    (go : ¬ height m a i ≤ scaled m a → parent m a i ≠ missing →
      Chain e m a fuel (parent m a i)) : Chain e m a (fuel+1) i := by
  intro u36 s36 H36 mem idx status slot base strideReg sentinel
  have fit := bounds he live
  rw [walk] at correct
  rw [walkLog]
  obtain ⟨u36,step36,H40⟩ := setReg (s := s36) H36 (by decide) (by decide) (mulInst)
    (by cases a.shape <;> decide) (decode36 _ _ H36.board) (retireMul _ _ H36.agree H36.board) rfl
    15 (addr i * addr a.shape.bytes) (by decide) (by
      change cpuPut (cpuAdvance s36 4) 15 (mult_to_bits_half (l := 64) .Signed .Signed (s36.reg 11) (s36.reg 14) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,idx,strideReg])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 15 (addr i * addr a.shape.bytes)
  obtain ⟨u40,step40,H44⟩ := setReg (s := s40) H40 (by decide) (by decide) (alu 15 16 15 .ADD)
    (by cases a.shape <;> decide) (decode40 _ _ H40.board) (retireAdd _ _ H40.agree H40.board _ _ _) rfl
    15 (addr (row a i)) (by decide) (by
      change cpuPut _ 15 (s40.reg 16 + s40.reg 15) = _
      simp (config := {decide := true}) only [s40,putSelf,putOther,base,rowAddr])
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 15 (addr (row a i))
  have ptr : s44.reg 15 = addr (row a i) := putSelf _ _ _ _ (by decide)
  obtain ⟨u44,step44,H48⟩ := read (s := s44) ha H44 (by decide) (by decide)
    15 a.store a.extent (offset a i+64) mem he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    6 (by omega) 64 (by
      rw [ptr,← Nat.add_assoc];exact (show addr (row a i) + addr 64 = addr (row a i + 64) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode44 _ _ H44.board)
  let s48 := cpuPut (cpuAdvance s44 4) 6 (addr (u64At m (a.store+(offset a i+64))))
  have val : s48.reg 6 = addr (height m a i) := by
    simp only [s48,putSelf _ _ _ _ (by decide : (6 : Reg) ≠ 0),height,row,Nat.add_assoc]
  have sl : s48.reg 29 = addr (scaled m a) := by simp (config := {decide := true}) only [s48, s44, s40, putSelf, putOther, regPC, slot]
  have flag48 : (s48.reg 6).toNat ≤ (s48.reg 29).toNat ↔ height m a i ≤ scaled m a := by
    rw [val,sl,height,readNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (CheckpointBlock.lowLt ok)]
  have taken48 : s48.pc + (28#13).signExtend 64 = pcAt e 76 := by
    rw [H48.pc,pcAt,BitVec.add_assoc];rfl
  have cpu48 : cpuStep s48 (br 29 6 28 .BGEU) = {s48 with pc := pcAt e (if height m a i ≤ scaled m a then 76 else 52)} := by
    change (if decide ((s48.reg 6).toNat ≤ (s48.reg 29).toNat) then {s48 with pc := s48.pc + (28#13).signExtend 64} else cpuAdvance s48 4) = _
    simp only [decide_eq_true_eq,flag48,taken48]
    split
    · rfl
    · exact congrArg (fun p => {s48 with pc := p}) (advanceAt (s := s48) H48.pc 4)
  obtain ⟨u48,step48,H52⟩ := branch (s := s48) H48 (by decide) (by decide) (br 29 6 28 .BGEU) (by cases a.shape <;> decide) (decode48 _ _ H48.board)
    (retireBgeu _ s48 H48.agree H48.board 29 6 28 (by decide) (H48.even (by decide) (by decide))) rfl
    _ cpu48 rfl
  generalize pcAt e (if height m a i ≤ scaled m a then 76 else 52) = pc48 at step48 H52
  let s52 := {s48 with pc := pc48}
  change Ready e a.shape (if height m a i ≤ scaled m a then 76 else 52) u48 s52 at H52
  by_cases stop : height m a i ≤ scaled m a
  case pos =>
    rw [ite_eq_left stop] at H52
    simp only [ite_eq_left stop] at correct ⊢
    have rest := commit ha he H52 mem i live
      (by simp (config := {decide := true}) only [s52, s48, s44, s40, putSelf, putOther, regPC, ptr]) (by simp (config := {decide := true}) only [s52, s48, s44, s40, putSelf, putOther, regPC, status]) (by rw [success ok,correct])
    rw [row,Nat.add_assoc]
    exact step36.pre (step40.pre (step44.pre (step48.pre (rest))))

  rw [ite_eq_right stop] at H52
  simp only [ite_eq_right stop] at correct ⊢
  have rest := descend ha he fuel i live (go stop) (fun h => by rw [success ok,correct,ite_eq_left h]) H52 mem
      (by simp (config := {decide := true}) only [s52, s48, s44, s40, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s52, s48, s44, s40, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s52, s48, s44, s40, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s52, s48, s44, s40, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s52, s48, s44, s40, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s52,s48,s44,s40,putSelf,putOther,regPC,status])
  rw [row,Nat.add_assoc]
  exact step36.pre (step40.pre (step44.pre (step48.pre (rest))))

private theorem loop (ok : high m a = 0) (ha : admitted e m a) (he : Entry m a) (fuel i : Nat) (live : i < a.size) (enough : i < fuel)
    (correct : answer m a = walk m a fuel i) :
    Chain e m a fuel i := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    apply inspect ok ha he fuel i live correct
    intro stop present
    have lt := (he.order i live).resolve_left present
    intro u s h
    exact ih (parent m a i) (by omega) (by omega)
      (by rw [correct,walk,ite_eq_right stop,ite_eq_right present]) h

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
  have code : Placed a.shape e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e a.shape 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have fit := bounds he he.current
  unfold offset start at fit
  have arg0 : s0.reg 10 = addr a.store := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.node := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.slot := h.argRegs 2 (by simp [argsList])

  obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by decide)
    12 a.slot 40 0 mem he.slotFit he.slotAligned ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr h))
    28 (by decide) 0 ((BitVec.add_zero _).trans arg2)
    (by decide) (by cases a.shape <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 28 (addr (target m a))
  have hi : high m a < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (SeenSize.u64At_lt m a.slot)
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by decide)
    (shift 29 28 (BitVec.ofNat 6 (amount a.shape)) .SLLI)
    (by cases a.shape <;> decide) (decode4 _ _ H4.board) (retireSll _ _ H4.agree H4.board _ _ _) rfl
    29 (addr (scaled m a)) (by decide) (by
      change cpuPut _ 29 (s4.reg 28 <<< (BitVec.ofNat 6 (amount a.shape)).toNat) = _
      apply congrArg (cpuPut (cpuAdvance s4 4) 29)
      rw [show s4.reg 28 = addr (target m a) from putSelf _ _ _ _ (by decide),
        show (BitVec.ofNat 6 (amount a.shape)).toNat = amount a.shape by cases a.shape <;> rfl,amountEq]
      apply BitVec.eq_of_toNat_eq
      simp only [CheckpointBlock.scaled,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,target,
        Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)])
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 29 (addr (scaled m a))
  obtain ⟨u8,step8,H12⟩ := setReg (s := s8) H8 (by decide) (by decide)
    (shift 28 28 (BitVec.ofNat 6 (64 - amount a.shape)) .SRLI)
    (by cases a.shape <;> decide) (decode8 _ _ H8.board) (retireSrl _ _ H8.agree H8.board _ _ _) rfl
    28 (addr (high m a)) (by decide) (by
      change cpuPut _ 28 (s8.reg 28 >>> (BitVec.ofNat 6 (64 - amount a.shape)).toNat) = _
      apply congrArg (cpuPut (cpuAdvance s8 4) 28)
      have eq : s8.reg 28 = addr (target m a) := by
        simp (config := {decide := true}) only [s8,s4,putSelf,putOther]
      rw [eq,show (BitVec.ofNat 6 (64 - amount a.shape)).toNat = 64 - amount a.shape by cases a.shape <;> rfl,
        amountEq,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hi,target,Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)]
      rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 28 (addr (high m a))
  have flag12 : s12.reg 28 ≠ s12.reg 0 ↔ high m a ≠ 0 := by
    rw [show s12.reg 28 = addr (high m a) from putSelf _ _ _ _ (by decide),
        show s12.reg 0 = 0#64 from rfl, ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
    rfl
  have taken12 : s12.pc + (56#13).signExtend 64 = pcAt e 68 := by
    rw [H12.pc,pcAt,BitVec.add_assoc];rfl
  have cpu12 : cpuStep s12 (br 28 0 56 .BNE) = {s12 with pc := pcAt e (if high m a ≠ 0 then 68 else 16)} := by
    change (if decide (s12.reg 28 ≠ s12.reg 0) then {s12 with pc := s12.pc + (56#13).signExtend 64} else cpuAdvance s12 4) = _
    simp only [decide_eq_true_eq,flag12,taken12]
    split
    · rfl
    · exact congrArg (fun p => {s12 with pc := p}) (advanceAt (s := s12) H12.pc 4)
  obtain ⟨u12,step12,H16⟩ := branch (s := s12) H12 (by decide) (by decide) (br 28 0 56 .BNE)
    (by cases a.shape <;> decide) (decode12 _ _ H12.board)
    (retireBne _ s12 H12.agree H12.board 28 0 56 (by decide) (H12.even (by decide) (by decide))) rfl _ cpu12 rfl
  generalize pcAt e (if high m a ≠ 0 then 68 else 16) = pc12 at step12 H16
  let s16 := {s12 with pc := pc12}
  change Ready e a.shape (if high m a ≠ 0 then 68 else 16) u12 s16 at H16
  by_cases ok : high m a = 0
  case neg =>
    rw [ite_eq_left ok] at H16
    obtain ⟨u68,step68,H72⟩ := setReg (s := s16) H16 (by decide) (by decide) (addi 10 0 4)
      (by cases a.shape <;> decide) (decode68 _ _ H16.board) (retireAddi _ _ H16.agree H16.board _ _ _) rfl
      10 (4#64) (by decide) rfl
      (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
    let s72 := cpuPut (cpuAdvance s16 4) 10 (4#64)
    have rest := closeWide ha H72 (by
      rw [show s72.reg 10 = 4#64 from putSelf _ _ _ _ (by decide),show s72.mem = m from mem]
      exact postError he (overflow ok)) (by decide) (by decide) (by cases a.shape <;> decide) (decode72 _ _ H72.board)
    have whole := step0.pre (step4.pre (step8.pre (step12.pre (step68.pre rest))))
    obtain ⟨out,walk,ret,sys,post⟩ := whole
    exact ⟨⟨out,by rw [footprint,ite_eq_left ok];exact walk,⟨ret,sys⟩,post.1,post.2⟩⟩
  rw [ite_eq_right (fun h => h ok)] at H16
  obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by decide)
    10 a.store a.extent 264 mem he.storeFit
    (by have := he.storeAligned;omega) ha.2.2.1 (fun _ h => Or.inl h)
    16 (by omega) 264 (by
      rw [show s16.reg 10 = addr a.store by simp (config := {decide := true}) only [s16,s12,s8,s4,regPC,putOther,arg0]];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode16 _ _ H16.board)
  let s20 := cpuPut (cpuAdvance s16 4) 16 (addr (u64At m (a.store+264)))
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (alu 16 10 16 .ADD)
    (by cases a.shape <;> decide) (decode20 _ _ H20.board) (retireAdd _ _ H20.agree H20.board _ _ _) rfl
    16 (addr (a.store + start)) (by decide) (by
      change cpuPut _ 16 (s20.reg 10 + s20.reg 16) = _
      simp (config := {decide := true}) only [s20,s16,s12,s8,s4,regPC,putSelf,putOther,arg0,he.blocks,BitVec.ofNat_add])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 16 (addr (a.store + start))
  obtain ⟨u24,step24,H28⟩ := read (s := s24) ha H24 (by decide) (by decide)
    11 a.node 8 0 mem he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    11 (by omega) 0 (by
      simp (config := {decide := true}) only [s24, s20, s16, s12,s8,s4,putSelf, putOther, regPC, arg1]
      exact BitVec.add_zero _)
    (by decide) (by cases a.shape <;> decide) (decode24 _ _ H24.board)
  let s28 := cpuPut (cpuAdvance s24 4) 11 (addr (u64At m (a.node+0)))
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (addi 14 0 (BitVec.ofNat 12 a.shape.bytes))
    (by cases a.shape <;> decide) (decode28 _ _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    14 (addr a.shape.bytes) (by decide) (by
      change cpuPut _ 14 (s28.reg 0 + _) = _
      rw [show s28.reg 0 = 0#64 from rfl,BitVec.zero_add]
      cases a.shape <;> rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 14 (addr a.shape.bytes)
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (addi 5 0 4095)
    (by cases a.shape <;> decide) (decode32 _ _ H32.board) (retireAddi _ _ H32.agree H32.board _ _ _) rfl
    5 (-1#64) (by decide) (by
      change cpuPut _ 5 (s32.reg 0 + _) = _
      rw [show s32.reg 0 = 0#64 from rfl,BitVec.zero_add]
      rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 5 (-1#64)
  have rest := loop ok ha he a.size _ he.current he.current rfl H36 mem
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg2,index] <;> rfl)
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg2,index] <;> rfl)
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg2,index] <;> rfl)
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg2,index] <;> rfl)
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg2,index] <;> rfl)
      (by simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,putSelf,putOther,regPC,arg2,index] <;> rfl)
  have whole := step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (rest)))))))))
  obtain ⟨out,walk,ret,sys,post⟩ := whole
  exact ⟨⟨out,by rw [footprint,ite_eq_right (fun h => h ok)];exact walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_checkpoint_is
