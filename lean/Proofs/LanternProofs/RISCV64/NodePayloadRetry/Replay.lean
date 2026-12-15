import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.NodePayloadRetry.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodePayloadRetry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePayloadRetry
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 15 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 15 ∧ r ≠ 17 ∧ r ≠ 16 ∧ r ≠ 12 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 15 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ length p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst  = 28 ∨ dst = 15 ∨ dst = 17 ∨ dst  = 16 ∨ dst = 12 ∨ dst = 30 ∨ dst = 31)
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
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd  = 28 ∨ rd = 15 ∨ rd = 17 ∨ rd  = 16 ∨ rd = 12 ∨ rd = 30 ∨ rd = 31)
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

def checkLog (e : Env) (a : Args) (i d : Nat) :=
  [readLog e i (a.block+d),quiet e (i+4),quiet e (i+8)]

def updateLog (e : Env) (a : Args) (i d : Nat) :=
  [quiet e (i+12),writeLog e (i+16) (a.block+d),readLog e (i+20) a.slot,
   quiet e (i+24),writeLog e (i+28) (a.block+128),quiet e (i+32),quiet e (i+36)]

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  checkLog e a 0 88 ++ (if a.status = 8 then updateLog e a 0 88 else
    checkLog e a 40 224 ++ (if a.envelope = 4 then updateLog e a 40 224 else [quiet e 72,quiet e 76]))

private theorem publish0 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 12 u s) (mem : s.mem = m)
    (slot : s.reg 10 = addr a.slot) (ptr : s.reg 11 = addr a.block)
    (chosen : ref m a = some (88,7,nextSlot m a)) :
    Runs e m a u s (updateLog e a 0 88) := by
  obtain ⟨u1,f0,h1⟩ := setReg h (by decide) (by unfold length;decide)
    (addi 5 0 7) (by cases a.preset <;> decide) (decode12 _ _ h.board)
    (retireAddi _ _ h.agree h.board _ _ _) rfl 5 (addr 7) (by decide) rfl
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let t := cpuPut (cpuAdvance s 4) 5 (addr 7)
  obtain ⟨u2,f1,h2,w⟩ := write (s := t) ha h1 (by decide) (by unfold length;decide)
    5 11 88 (a.block+88) 7
    (by rw [show t.reg 11 = s.reg 11 from putOther _ _ _ _ _ (by decide),ptr]
        exact (BitVec.ofNat_add a.block 88).symm) (putSelf _ _ _ _ (by decide))
    (fitAt he (by decide)) (by have := he.aligned;omega)
    (window ha.2.2.2 (by omega) (by omega)) (by decide) (allow (by decide))
    (by cases a.preset <;> decide) (decode16 _ _ h1.board)
  let b := { cpuAdvance t 4 with mem := store64Mem t.mem (addr (a.block+88)) (addr 7) }
  have w' : Write m (a.block+88) 7 b.mem := by rw [← mem];exact w
  obtain ⟨u3,f2,h3⟩ := read (s := b) ha h2 (by decide) (by unfold length;decide)
    10 a.slot 8 0 (u64At m a.slot) (slotPreserved he (by decide) w') he.slotFit he.slotAligned
    ha.2.2.1 (fun _ hq => .inl hq) 5 (by decide) 0
    (by change t.reg 10 + _ = _
        rw [show t.reg 10 = s.reg 10 from putOther _ _ _ _ _ (by decide),slot]
        exact (BitVec.ofNat_add a.slot 0).symm) (by decide)
    (by cases a.preset <;> decide) (decode20 _ _ h2.board)
  let c := cpuPut (cpuAdvance b 4) 5 (addr (u64At m a.slot))
  obtain ⟨u4,f3,h4⟩ := setReg (s := c) h3 (by decide) (by unfold length;decide)
    (addi 5 5 1) (by cases a.preset <;> decide) (decode24 _ _ h3.board)
    (retireAddi _ _ h3.agree h3.board _ _ _) rfl 5 (addr (nextSlot m a).toNat) (by decide) (by
      change cpuPut _ 5 (c.reg 5 + 1#64) = _
      rw [show c.reg 5 = addr (u64At m a.slot) from putSelf _ _ _ _ (by decide),retryEq])
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  let z := cpuPut (cpuAdvance c 4) 5 (addr (nextSlot m a).toNat)
  obtain ⟨u5,f4,h5,w5⟩ := write (s := z) ha h4 (by decide) (by unfold length;decide)
    5 11 128 (a.block+128) (nextSlot m a).toNat
    (by have pb : b.reg 11 = addr a.block := by
          change t.reg 11 = _
          rw [show t.reg 11 = s.reg 11 from putOther _ _ _ _ _ (by decide),ptr]
        simp (config := {decide := true}) only [z,c,putOther,pb]
        exact (BitVec.ofNat_add a.block 128).symm) (putSelf _ _ _ _ (by decide))
    (fitAt he (by decide)) (by have := he.aligned;omega)
    (window ha.2.2.2 (by omega) (by omega)) (nextSlot m a).toBitVec.isLt (allow (by decide))
    (by cases a.preset <;> decide) (decode28 _ _ h4.board)
  apply f0.pre;apply f1.pre;apply f2.pre;apply f3.pre;apply f4.pre
  exact finish ha h5 (updated he (by decide) chosen w' w5) (by decide) (by unfold length;decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode32 _ _ h5.board) (decode36 _)

private theorem publish40 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 52 u s) (mem : s.mem = m)
    (slot : s.reg 10 = addr a.slot) (ptr : s.reg 11 = addr a.block)
    (chosen : ref m a = some (224,3,nextSlot m a)) :
    Runs e m a u s (updateLog e a 40 224) := by
  obtain ⟨u1,f0,h1⟩ := setReg h (by decide) (by unfold length;decide)
    (addi 5 0 3) (by cases a.preset <;> decide) (decode52 _ _ h.board)
    (retireAddi _ _ h.agree h.board _ _ _) rfl 5 (addr 3) (by decide) rfl
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let t := cpuPut (cpuAdvance s 4) 5 (addr 3)
  obtain ⟨u2,f1,h2,w⟩ := write (s := t) ha h1 (by decide) (by unfold length;decide)
    5 11 224 (a.block+224) 3
    (by rw [show t.reg 11 = s.reg 11 from putOther _ _ _ _ _ (by decide),ptr]
        exact (BitVec.ofNat_add a.block 224).symm) (putSelf _ _ _ _ (by decide))
    (fitAt he (by decide)) (by have := he.aligned;omega)
    (window ha.2.2.2 (by omega) (by omega)) (by decide) (allow (by decide))
    (by cases a.preset <;> decide) (decode56 _ _ h1.board)
  let b := { cpuAdvance t 4 with mem := store64Mem t.mem (addr (a.block+224)) (addr 3) }
  have w' : Write m (a.block+224) 3 b.mem := by rw [← mem];exact w
  obtain ⟨u3,f2,h3⟩ := read (s := b) ha h2 (by decide) (by unfold length;decide)
    10 a.slot 8 0 (u64At m a.slot) (slotPreserved he (by decide) w') he.slotFit he.slotAligned
    ha.2.2.1 (fun _ hq => .inl hq) 5 (by decide) 0
    (by change t.reg 10 + _ = _
        rw [show t.reg 10 = s.reg 10 from putOther _ _ _ _ _ (by decide),slot]
        exact (BitVec.ofNat_add a.slot 0).symm) (by decide)
    (by cases a.preset <;> decide) (decode60 _ _ h2.board)
  let c := cpuPut (cpuAdvance b 4) 5 (addr (u64At m a.slot))
  obtain ⟨u4,f3,h4⟩ := setReg (s := c) h3 (by decide) (by unfold length;decide)
    (addi 5 5 1) (by cases a.preset <;> decide) (decode64 _ _ h3.board)
    (retireAddi _ _ h3.agree h3.board _ _ _) rfl 5 (addr (nextSlot m a).toNat) (by decide) (by
      change cpuPut _ 5 (c.reg 5 + 1#64) = _
      rw [show c.reg 5 = addr (u64At m a.slot) from putSelf _ _ _ _ (by decide),retryEq])
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  let z := cpuPut (cpuAdvance c 4) 5 (addr (nextSlot m a).toNat)
  obtain ⟨u5,f4,h5,w5⟩ := write (s := z) ha h4 (by decide) (by unfold length;decide)
    5 11 128 (a.block+128) (nextSlot m a).toNat
    (by have pb : b.reg 11 = addr a.block := by
          change t.reg 11 = _
          rw [show t.reg 11 = s.reg 11 from putOther _ _ _ _ _ (by decide),ptr]
        simp (config := {decide := true}) only [z,c,putOther,pb]
        exact (BitVec.ofNat_add a.block 128).symm) (putSelf _ _ _ _ (by decide))
    (fitAt he (by decide)) (by have := he.aligned;omega)
    (window ha.2.2.2 (by omega) (by omega)) (nextSlot m a).toBitVec.isLt (allow (by decide))
    (by cases a.preset <;> decide) (decode68 _ _ h4.board)
  apply f0.pre;apply f1.pre;apply f2.pre;apply f3.pre;apply f4.pre
  exact finish ha h5 (updated he (by decide) chosen w' w5) (by decide) (by unfold length;decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode72 _ _ h5.board) (decode76 _)

private theorem stage40 (ha : admitted e m a) (he : Entry m a) (hb : a.status ≠ 8)
    (h : Ready e a.preset 40 u s) (mem : s.mem = m)
    (slot : s.reg 10 = addr a.slot) (ptr : s.reg 11 = addr a.block) :
    Runs e m a u s (checkLog e a 40 224 ++ if a.envelope = 4 then updateLog e a 40 224 else [quiet e 72,quiet e 76]) := by
  obtain ⟨u1,f0,h1⟩ := read ha h (by decide) (by unfold length;decide)
    11 a.block 248 224 a.envelope (by rw [mem,he.envelopeEq]) he.blockFit (by have := he.aligned;omega)
    ha.2.2.2 (fun _ hq => Or.inr hq) 5 (by decide) 224
    (by rw [ptr];exact (BitVec.ofNat_add a.block 224).symm) (by decide)
    (by cases a.preset <;> decide) (decode40 _ _ h.board)
  let t := cpuPut (cpuAdvance s 4) 5 (addr a.envelope)
  obtain ⟨u2,f1,h2⟩ := setReg (s := t) h1 (by decide) (by unfold length;decide)
    (addi 5 5 4092) (by cases a.preset <;> decide) (decode44 _ _ h1.board)
    (retireAddi _ _ h1.agree h1.board _ _ _) rfl 5 (addr a.envelope - 4#64) (by decide) (by
      change cpuPut _ 5 (t.reg 5 + (4092 : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [t,putSelf]
      rw [show (4092 : BitVec 12).signExtend 64 = -4#64 by decide,BitVec.sub_eq_add_neg])
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  let c := cpuPut (cpuAdvance t 4) 5 (addr a.envelope - 4#64)
  let next := if a.envelope = 4 then 52 else 72
  have nz : c.reg 5 ≠ c.reg 0 ↔ a.envelope ≠ 4 := by
    rw [show c.reg 5 = addr a.envelope - 4#64 from putSelf _ _ _ _ (by decide)]
    exact not_congr (envelopeEq he)
  have cpu : cpuStep c (br 5 0 24 .BNE) = {c with pc := pcAt e next} := by
    change (if decide (c.reg 5 ≠ c.reg 0) then {c with pc := c.pc + (24 : BitVec 13).signExtend 64}
      else cpuAdvance c 4) = _
    simp only [decide_eq_true_eq,nz,next,ne_eq,ite_not]
    split
    · exact congrArg (fun pc => {c with pc := pc}) (advanceAt (s := c) h2.pc 4)
    · have dest : c.pc + (24 : BitVec 13).signExtend 64 = pcAt e 72 := by
        rw [h2.pc,pcAt,BitVec.add_assoc];rfl
      rw [dest]
  obtain ⟨u3,f2,h3⟩ := branch (s := c) h2 (by decide) (by unfold length;decide) (br 5 0 24 .BNE)
    (by cases a.preset <;> decide) (decode48 _ _ h2.board)
    (retireBne _ _ h2.agree h2.board 5 0 24 (by decide)
      (h2.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  have arg : c.reg 10 = addr a.slot := by simp (config := {decide := true}) only [c,t,putOther,slot]
  have arg' : c.reg 11 = addr a.block := by simp (config := {decide := true}) only [c,t,putOther,ptr]
  apply f0.pre;apply f1.pre;apply f2.pre
  by_cases hit : a.envelope = 4
  · simp only [next,ite_eq_left hit] at h3 ⊢
    exact publish40 ha he h3 mem arg arg' (by rw [casesEq he,ite_eq_right hb,ite_eq_left hit])
  · simp only [next,ite_eq_right hit] at h3 ⊢

    have ok : Post m a 0 s.mem := by rw [mem];exact unchanged he hb hit
    exact finish ha h3 ok (by decide) (by unfold length;decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode72 _ _ h3.board) (decode76 _)

private theorem stage0 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 0 u s) (mem : s.mem = m)
    (slot : s.reg 10 = addr a.slot) (ptr : s.reg 11 = addr a.block) :
    Runs e m a u s (footprint e m a) := by
  obtain ⟨u1,f0,h1⟩ := read ha h (by decide) (by unfold length;decide)
    11 a.block 248 88 a.status (by rw [mem,he.statusEq]) he.blockFit (by have := he.aligned;omega)
    ha.2.2.2 (fun _ hq => Or.inr hq) 5 (by decide) 88
    (by rw [ptr];exact (BitVec.ofNat_add a.block 88).symm) (by decide)
    (by cases a.preset <;> decide) (decode0 _ _ h.board)
  let t := cpuPut (cpuAdvance s 4) 5 (addr a.status)
  obtain ⟨u2,f1,h2⟩ := setReg (s := t) h1 (by decide) (by unfold length;decide)
    (addi 5 5 4088) (by cases a.preset <;> decide) (decode4 _ _ h1.board)
    (retireAddi _ _ h1.agree h1.board _ _ _) rfl 5 (addr a.status - 8#64) (by decide) (by
      change cpuPut _ 5 (t.reg 5 + (4088 : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [t,putSelf]
      rw [show (4088 : BitVec 12).signExtend 64 = -8#64 by decide,BitVec.sub_eq_add_neg])
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  let c := cpuPut (cpuAdvance t 4) 5 (addr a.status - 8#64)
  let next := if a.status = 8 then 12 else 40
  have nz : c.reg 5 ≠ c.reg 0 ↔ a.status ≠ 8 := by
    rw [show c.reg 5 = addr a.status - 8#64 from putSelf _ _ _ _ (by decide)]
    exact not_congr (blockEq he)
  have cpu : cpuStep c (br 5 0 32 .BNE) = {c with pc := pcAt e next} := by
    change (if decide (c.reg 5 ≠ c.reg 0) then {c with pc := c.pc + (32 : BitVec 13).signExtend 64}
      else cpuAdvance c 4) = _
    simp only [decide_eq_true_eq,nz,next,ne_eq,ite_not]
    split
    · exact congrArg (fun pc => {c with pc := pc}) (advanceAt (s := c) h2.pc 4)
    · have dest : c.pc + (32 : BitVec 13).signExtend 64 = pcAt e 40 := by
        rw [h2.pc,pcAt,BitVec.add_assoc];rfl
      rw [dest]
  obtain ⟨u3,f2,h3⟩ := branch (s := c) h2 (by decide) (by unfold length;decide) (br 5 0 32 .BNE)
    (by cases a.preset <;> decide) (decode8 _ _ h2.board)
    (retireBne _ _ h2.agree h2.board 5 0 32 (by decide)
      (h2.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  have arg : c.reg 10 = addr a.slot := by simp (config := {decide := true}) only [c,t,putOther,slot]
  have arg' : c.reg 11 = addr a.block := by simp (config := {decide := true}) only [c,t,putOther,ptr]
  apply f0.pre;apply f1.pre;apply f2.pre
  by_cases hit : a.status = 8
  · simp only [next,ite_eq_left hit] at h3 ⊢
    exact publish0 ha he h3 mem arg arg' (by rw [casesEq he,ite_eq_left hit])
  · simp only [next,ite_eq_right hit] at h3 ⊢

    exact stage40 ha he hit h3 mem arg arg'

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
  have arg0 : s0.reg 10 = addr a.slot := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.block := h.argRegs 1 (by simp [argsList])

  have run := stage0 ha he H0 mem arg0 arg1
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.NodePayloadRetry
