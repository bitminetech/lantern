import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.DbFind.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.DbFind

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbFind
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl retireSll)
open lantern_store_size (accesses retireBne retireBltu retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 16) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have ptr : s.reg base + imm.signExtend 64 = addr (p + off) := by
    rw [input, immEq, ← BitVec.ofNat_add]
  have fit : Fits (p + off) 8 := by
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg base + imm.signExtend 64) 8 := by
    rw [input, immEq]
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


private structure Ready (e : Env) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 13 → r ≠ 14 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u



private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ contract.result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬contract.writable m a q → f.cpu.mem q = m q) ∧
    ScalarBoard f.sail ∧ StateAgrees e.canRead f.sail f.cpu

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

private theorem Ready.unchanged (h : Ready e k u s) (r : Reg)
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 29 ∧ r ≠ 28 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 144) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 144)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 13 → r ≠ 14 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 144)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 29 ∨ dst = 28 ∨ dst = 13 ∨ dst = 14 ∨ dst = 30 ∨ dst = 31)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h13 h28 hnew h14 h30 h31
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h13 h28 hnew h14 h30 h31)

private theorem read (ha : admitted e m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 144)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 16)
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 14 ∨ rd = 30 ∨ rd = 31)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (readAt rd base (BitVec.ofNat 12 off))) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n input mem hf al ram allowed
    rd off ok (by rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have ret : Retired e.canRead u s 4 (readAt rd base (BitVec.ofNat 12 off)) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ (by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem close (ha : admitted e m a) (h : Ready e k u s)
    (ok : contract.result m a (s.reg 10).toNat s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q))
    (evenK : k%2 = 0) (lim : k+2 ≤ 144) (room : k+4 ≤ 144 ∨ k%4 = 2)
    (wide : isRVC (half k) = true) (dec : Dec16 u k returnInst) :
    Runs e m a u s [quiet e k] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,bd,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code k evenK lim h.pc room returnInst wide dec rt
  let final : Final := ⟨v,cpuStep s returnInst⟩
  have obs : (⟨s.pc,s.reg 2,accesses s returnInst,none⟩ : Event) = quiet e k := by
    rw [h.pc,h.sp];rfl
  refine ⟨final,?_,⟨?_,?_⟩,sys,ok.1,ok.2,bd,ag⟩
  · rw [← obs]
    exact .last rfl step rfl ag
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,h.unchanged 1 (by decide)]
  · intro r hr
    apply h.unchanged
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

private theorem branch (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 144)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved


private theorem finish136 (ha : admitted e m a) (h : Ready e 140 u s) (ok : contract.result m a 0 s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q)) :
    Runs e m a u s [quiet e 140,quiet e 142] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 140 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by decide) (decode140 _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e 142 v b := by
    refine ⟨advanceAt (s := s) (i := 140) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y d f g z
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y d f g z)
  have frag : Fragment e u s v b (quiet e 140) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by decide) (decode142 _ bd))


private theorem commit136 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 136 u s) (mem : s.mem = m) (value : s.reg 14 = addr (ref m a))
    (hv : ref m a < 2^64) :
    Runs e m a u s [writeLog e 136 a.out,quiet e 140,quiet e 142] := by
  have ptr : s.reg 12 + (0#12).signExtend 64 = addr a.out :=
    (BitVec.add_zero _).trans ((h.unchanged 12 (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList])))
  let post := store64Mem s.mem (addr a.out) (addr (ref m a))
  let dest := { cpuAdvance s 4 with mem := post }
  have hf := he.outFits
  have aligned : (addr a.out).toNat % 8 = 0 := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    exact he.outAligned
  have rt : Retired e.canRead u s 4 publish :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 14 12 0
      (ptr.symm ▸ ha.2.2.2.2) (ptr.symm ▸ aligned)
  have cpu : cpuStep s publish = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12 + (0#12).signExtend 64) (s.reg 14) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s publish,none⟩ : Event) = writeLog e 136 a.out :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 8]) ptr,rfl⟩
  have frame : ∀ q, ¬Within a.out 8 q → post q = s.mem q := store64Mem_outside _ _ _ hf
  have code : Placed e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have hw := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun w => ha.2.1.dataApart _ w hi)).trans (h.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 h (by decide) (by decide) publish (by decide) (decode136 _ h.board)
    rt rfl cpu obs (j := 140) (advanceAt (s := s) (i := 136) h.pc 4) code h.saved
  exact frag.pre (finish136 ha rdy ⟨⟨rfl,hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,
    fun x hx => (frame x hx).trans (congrFun mem x)⟩)


def finishLog (e : Env) (a : Args) := [writeLog e 136 a.out,quiet e 140,quiet e 142]


def scanAdvance (e : Env) (a : Args) (n : Nat) (tail : List Event) :=
  quiet e 112 :: quiet e 116 :: (if n = 0 then quiet e 132 :: finishLog e a else quiet e 120 :: quiet e 124 :: quiet e 128 ::
      tail)

def scanTest3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 100 (rowBase m a i+24) :: readLog e 104 (a.query+24) :: quiet e 108 ::
      (if u64At m (rowBase m a i+24) = u64At m (a.query+24) then finishLog e a else tail)

def scanTest2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 88 (rowBase m a i+16) :: readLog e 92 (a.query+16) :: quiet e 96 ::
      (if u64At m (rowBase m a i+16) = u64At m (a.query+16) then scanTest3 e m a i tail else tail)

def scanTest1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 76 (rowBase m a i+8) :: readLog e 80 (a.query+8) :: quiet e 84 ::
      (if u64At m (rowBase m a i+8) = u64At m (a.query+8) then scanTest2 e m a i tail else tail)

def scanTest0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 48 :: quiet e 52 :: quiet e 56 ::
      quiet e 60 :: readLog e 64 (rowBase m a i+0) :: readLog e 68 (a.query+0) ::
      quiet e 72 :: (if u64At m (rowBase m a i+0) = u64At m (a.query+0) then scanTest1 e m a i tail else tail)

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => quiet e 132 :: finishLog e a
  | i, n+1 => quiet e 32 :: quiet e 36 :: readLog e 40 (bucket a i) ::
      quiet e 44 :: (if stored m a i = 0 then quiet e 132 :: finishLog e a else
      scanTest0 e m a i (scanAdvance e a n (scan e m a ((i+1)%a.count) n)))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.table+40) :: quiet e 4 :: readLog e 8 (a.table+48) ::
      quiet e 12 :: readLog e 16 (a.table+24) :: quiet e 20 ::
      readLog e 24 (a.query+0) :: quiet e 28 :: scan e m a (start m a) a.count

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ {u : SailMachine} {s : CPU}, Ready e 32 u s → s.mem = m → s.reg 5 = addr a.count - 1 →
    s.reg 6 = addr i → s.reg 7 = addr (n+1) → s.reg 28 = addr (a.table+a.roots) → s.reg 13 = addr (a.table+a.slots) →
    search m a i (n+1) = ref m a → Runs e m a u s (scan e m a i (n+1))

private theorem miss (ha : admitted e m a) (he : Entry m a)
    {s132 : CPU} (H132 : Ready e 132 u s132) (mem : s132.mem = m) (ok : missing = ref m a) :
    Runs e m a u s132 (quiet e 132 :: finishLog e a) := by
  obtain ⟨u132,step132,H136⟩ := setReg (s := s132) H132 (by decide) (by decide) (addi 14 0 4095)
    (by decide) (decode132 _ H132.board) (retireAddi _ _ H132.agree H132.board _ _ _) rfl
    14 (addr missing) (by decide) (by
      change cpuPut (cpuAdvance s132 4) 14 (0#64 + (4095#12).signExtend 64) = _
      exact congrArg (cpuPut (cpuAdvance s132 4) 14) (by decide))
    (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
  let s136 := cpuPut (cpuAdvance s132 4) 14 (addr missing)
  have val : s136.reg 14 = addr (ref m a) := (putSelf s132 4 14 _ (by decide)).trans (congrArg addr ok)
  have hv : ref m a < 2^64 := ok ▸ (by decide : missing < 2^64)
  exact step132.pre (commit136 ha he H136 mem val hv)

private theorem inspect3 (ha : admitted e m a) (he : Entry m a) (i n v : Nat) (tail : List Event)
    (lt : i < a.count) (nz : stored m a i ≠ 0) (reject : ∀ {u : SailMachine} {t : CPU}, Ready e 112 u t → t.mem = m →
      t.reg 5 = addr a.count - 1 → t.reg 6 = addr i → t.reg 7 = addr (n+1) → t.reg 28 = addr (a.table+a.roots) → t.reg 13 = addr (a.table+a.slots) →
      v = ref m a → Runs e m a u t tail)
    {s100 : CPU} (H100 : Ready e 100 u s100) (mem : s100.mem = m)
    (cnt : s100.reg 5 = addr a.count - 1) (ix : s100.reg 6 = addr i)
    (left : s100.reg 7 = addr (n+1)) (roots : s100.reg 28 = addr (a.table+a.roots))
    (slots : s100.reg 13 = addr (a.table+a.slots))
    (row : s100.reg 29 = addr (rowBase m a i)) (idx : s100.reg 14 = addr (index m a i))
    (ok : (if u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v) = ref m a) :
    Runs e m a u s100 (scanTest3 e m a i tail) := by
  obtain ⟨u100,step100,H104⟩ := read (s := s100) ha H100 (by decide) (by decide) 29 (rowBase m a i) 32
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, row] <;> rfl) mem
    (by have := fitRow he lt nz; have := he.tableFit;unfold Fits at this ⊢;unfold rowBase slot;omega)
    (by have := he.tableAligned;have := he.slotsAligned;unfold rowBase slot;omega)
    (by
      unfold rowBase slot
      simp only [Nat.add_assoc]
      rw [show addr (a.table+(a.slots+ index m a i*104)) = addr a.table + addr (a.slots+ index m a i*104) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by have := fitRow he lt nz;omega))
    (by intro q hq;apply Or.inl;unfold Within at hq ⊢;unfold rowBase slot at hq;have := fitRow he lt nz;omega) 30 24
    (by decide) (by decide) (by decide) (by decide) (decode100 _ H100.board)
  let s104 := cpuPut (cpuAdvance s100 4) 30 (addr (u64At m (rowBase m a i+24)))
  obtain ⟨u104,step104,H108⟩ := read (s := s104) ha H104 (by decide) (by decide) 11 a.query 32
    ((H104.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 31 24
    (by decide) (by decide) (by decide) (by decide) (decode104 _ H104.board)
  let s108 := cpuPut (cpuAdvance s104 4) 31 (addr (u64At m (a.query+24)))
  have flag108 : s108.reg 30 = s108.reg 31 ↔ u64At m (rowBase m a i+24) = u64At m (a.query+24) := by
    simp (config := {decide := true}) only [s108, s104, putSelf, putOther, regPC, ne_eq,← BitVec.toNat_inj,Lantern.Reference.DbFind.word]
  have taken108 : s108.pc + (28#13).signExtend 64 = pcAt e 136 := by
    rw [H108.pc,pcAt,BitVec.add_assoc];rfl
  have cpu108 : cpuStep s108 (br 30 31 28 .BEQ) = {s108 with pc := pcAt e (if u64At m (rowBase m a i+24) = u64At m (a.query+24) then 136 else 112)} := by
    change (if decide (s108.reg 30 = s108.reg 31) then {s108 with pc := s108.pc + (28#13).signExtend 64} else cpuAdvance s108 4) = _
    simp only [decide_eq_true_eq,flag108,taken108]
    split
    · rfl
    · exact congrArg (fun p => {s108 with pc := p}) (advanceAt (s := s108) H108.pc 4)
  obtain ⟨u108,step108,H112⟩ := branch (s := s108) H108 (by decide) (by decide) (br 30 31 28 .BEQ) (by decide) (decode108 _ H108.board)
    (retireBeq _ s108 H108.agree H108.board 30 31 28 (by decide) (H108.even (by decide) (by decide))) rfl
    _ cpu108 rfl
  let s112 := {s108 with pc := pcAt e (if u64At m (rowBase m a i+24) = u64At m (a.query+24) then 136 else 112)}
  change Ready e (if u64At m (rowBase m a i+24) = u64At m (a.query+24) then 136 else 112) u108 s112 at H112
  unfold scanTest3
  by_cases accept : u64At m (rowBase m a i+24) = u64At m (a.query+24)
  · rw [ite_eq_left accept] at H112
    simp only [accept,true_and, ite_true] at ok ⊢
    have rest := commit136 ha he H112 mem
      (by rw [← ok]; simp (config := {decide := true}) only [s112, s108, s104, putSelf, putOther, regPC, idx] <;> rfl)
      (by rw [← ok];exact indexBound m a i)
    exact step100.pre (step104.pre (step108.pre (rest)))

  · rw [ite_eq_right accept] at H112
    simp only [accept,false_and, ite_false] at ok ⊢
    have rest := reject H112 mem
        (by simp (config := {decide := true}) only [s112, s108, s104, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s112, s108, s104, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s112, s108, s104, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s112, s108, s104, putSelf, putOther, regPC, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s112, s108, s104, putSelf, putOther, regPC, slots] <;> rfl) ok
    exact step100.pre (step104.pre (step108.pre (rest)))

private theorem inspect2 (ha : admitted e m a) (he : Entry m a) (i n v : Nat) (tail : List Event)
    (lt : i < a.count) (nz : stored m a i ≠ 0) (reject : ∀ {u : SailMachine} {t : CPU}, Ready e 112 u t → t.mem = m →
      t.reg 5 = addr a.count - 1 → t.reg 6 = addr i → t.reg 7 = addr (n+1) → t.reg 28 = addr (a.table+a.roots) → t.reg 13 = addr (a.table+a.slots) →
      v = ref m a → Runs e m a u t tail)
    {s88 : CPU} (H88 : Ready e 88 u s88) (mem : s88.mem = m)
    (cnt : s88.reg 5 = addr a.count - 1) (ix : s88.reg 6 = addr i)
    (left : s88.reg 7 = addr (n+1)) (roots : s88.reg 28 = addr (a.table+a.roots))
    (slots : s88.reg 13 = addr (a.table+a.slots))
    (row : s88.reg 29 = addr (rowBase m a i)) (idx : s88.reg 14 = addr (index m a i))
    (ok : (if u64At m (rowBase m a i+16) = u64At m (a.query+16) ∧ u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v) = ref m a) :
    Runs e m a u s88 (scanTest2 e m a i tail) := by
  obtain ⟨u88,step88,H92⟩ := read (s := s88) ha H88 (by decide) (by decide) 29 (rowBase m a i) 32
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, row] <;> rfl) mem
    (by have := fitRow he lt nz; have := he.tableFit;unfold Fits at this ⊢;unfold rowBase slot;omega)
    (by have := he.tableAligned;have := he.slotsAligned;unfold rowBase slot;omega)
    (by
      unfold rowBase slot
      simp only [Nat.add_assoc]
      rw [show addr (a.table+(a.slots+ index m a i*104)) = addr a.table + addr (a.slots+ index m a i*104) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by have := fitRow he lt nz;omega))
    (by intro q hq;apply Or.inl;unfold Within at hq ⊢;unfold rowBase slot at hq;have := fitRow he lt nz;omega) 30 16
    (by decide) (by decide) (by decide) (by decide) (decode88 _ H88.board)
  let s92 := cpuPut (cpuAdvance s88 4) 30 (addr (u64At m (rowBase m a i+16)))
  obtain ⟨u92,step92,H96⟩ := read (s := s92) ha H92 (by decide) (by decide) 11 a.query 32
    ((H92.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 31 16
    (by decide) (by decide) (by decide) (by decide) (decode92 _ H92.board)
  let s96 := cpuPut (cpuAdvance s92 4) 31 (addr (u64At m (a.query+16)))
  have flag96 : s96.reg 30 ≠ s96.reg 31 ↔ ¬(u64At m (rowBase m a i+16) = u64At m (a.query+16)) := by
    simp (config := {decide := true}) only [s96, s92, putSelf, putOther, regPC, ne_eq,← BitVec.toNat_inj,Lantern.Reference.DbFind.word]
  have taken96 : s96.pc + (16#13).signExtend 64 = pcAt e 112 := by
    rw [H96.pc,pcAt,BitVec.add_assoc];rfl
  have cpu96 : cpuStep s96 (br 30 31 16 .BNE) = {s96 with pc := pcAt e (if ¬(u64At m (rowBase m a i+16) = u64At m (a.query+16)) then 112 else 100)} := by
    change (if decide (s96.reg 30 ≠ s96.reg 31) then {s96 with pc := s96.pc + (16#13).signExtend 64} else cpuAdvance s96 4) = _
    simp only [decide_eq_true_eq,flag96,taken96]
    split
    · rfl
    · exact congrArg (fun p => {s96 with pc := p}) (advanceAt (s := s96) H96.pc 4)
  obtain ⟨u96,step96,H100⟩ := branch (s := s96) H96 (by decide) (by decide) (br 30 31 16 .BNE) (by decide) (decode96 _ H96.board)
    (retireBne _ s96 H96.agree H96.board 30 31 16 (by decide) (H96.even (by decide) (by decide))) rfl
    _ cpu96 rfl
  let s100 := {s96 with pc := pcAt e (if ¬(u64At m (rowBase m a i+16) = u64At m (a.query+16)) then 112 else 100)}
  change Ready e (if ¬(u64At m (rowBase m a i+16) = u64At m (a.query+16)) then 112 else 100) u96 s100 at H100
  unfold scanTest2
  by_cases accept : u64At m (rowBase m a i+16) = u64At m (a.query+16)
  · rw [ite_eq_right (fun no => no accept)] at H100
    simp only [accept,true_and, ite_true] at ok ⊢
    have rest := inspect3 ha he i n v tail lt nz reject H100 mem
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, slots] <;> rfl)
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, row] <;> rfl)
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, idx] <;> rfl) ok
    exact step88.pre (step92.pre (step96.pre (rest)))

  · rw [ite_eq_left accept] at H100
    simp only [accept,false_and, ite_false] at ok ⊢
    have rest := reject H100 mem
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s100, s96, s92, putSelf, putOther, regPC, slots] <;> rfl) ok
    exact step88.pre (step92.pre (step96.pre (rest)))

private theorem inspect1 (ha : admitted e m a) (he : Entry m a) (i n v : Nat) (tail : List Event)
    (lt : i < a.count) (nz : stored m a i ≠ 0) (reject : ∀ {u : SailMachine} {t : CPU}, Ready e 112 u t → t.mem = m →
      t.reg 5 = addr a.count - 1 → t.reg 6 = addr i → t.reg 7 = addr (n+1) → t.reg 28 = addr (a.table+a.roots) → t.reg 13 = addr (a.table+a.slots) →
      v = ref m a → Runs e m a u t tail)
    {s76 : CPU} (H76 : Ready e 76 u s76) (mem : s76.mem = m)
    (cnt : s76.reg 5 = addr a.count - 1) (ix : s76.reg 6 = addr i)
    (left : s76.reg 7 = addr (n+1)) (roots : s76.reg 28 = addr (a.table+a.roots))
    (slots : s76.reg 13 = addr (a.table+a.slots))
    (row : s76.reg 29 = addr (rowBase m a i)) (idx : s76.reg 14 = addr (index m a i))
    (ok : (if u64At m (rowBase m a i+8) = u64At m (a.query+8) ∧ u64At m (rowBase m a i+16) = u64At m (a.query+16) ∧ u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v) = ref m a) :
    Runs e m a u s76 (scanTest1 e m a i tail) := by
  obtain ⟨u76,step76,H80⟩ := read (s := s76) ha H76 (by decide) (by decide) 29 (rowBase m a i) 32
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, row] <;> rfl) mem
    (by have := fitRow he lt nz; have := he.tableFit;unfold Fits at this ⊢;unfold rowBase slot;omega)
    (by have := he.tableAligned;have := he.slotsAligned;unfold rowBase slot;omega)
    (by
      unfold rowBase slot
      simp only [Nat.add_assoc]
      rw [show addr (a.table+(a.slots+ index m a i*104)) = addr a.table + addr (a.slots+ index m a i*104) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by have := fitRow he lt nz;omega))
    (by intro q hq;apply Or.inl;unfold Within at hq ⊢;unfold rowBase slot at hq;have := fitRow he lt nz;omega) 30 8
    (by decide) (by decide) (by decide) (by decide) (decode76 _ H76.board)
  let s80 := cpuPut (cpuAdvance s76 4) 30 (addr (u64At m (rowBase m a i+8)))
  obtain ⟨u80,step80,H84⟩ := read (s := s80) ha H80 (by decide) (by decide) 11 a.query 32
    ((H80.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 31 8
    (by decide) (by decide) (by decide) (by decide) (decode80 _ H80.board)
  let s84 := cpuPut (cpuAdvance s80 4) 31 (addr (u64At m (a.query+8)))
  have flag84 : s84.reg 30 ≠ s84.reg 31 ↔ ¬(u64At m (rowBase m a i+8) = u64At m (a.query+8)) := by
    simp (config := {decide := true}) only [s84, s80, putSelf, putOther, regPC, ne_eq,← BitVec.toNat_inj,Lantern.Reference.DbFind.word]
  have taken84 : s84.pc + (28#13).signExtend 64 = pcAt e 112 := by
    rw [H84.pc,pcAt,BitVec.add_assoc];rfl
  have cpu84 : cpuStep s84 (br 30 31 28 .BNE) = {s84 with pc := pcAt e (if ¬(u64At m (rowBase m a i+8) = u64At m (a.query+8)) then 112 else 88)} := by
    change (if decide (s84.reg 30 ≠ s84.reg 31) then {s84 with pc := s84.pc + (28#13).signExtend 64} else cpuAdvance s84 4) = _
    simp only [decide_eq_true_eq,flag84,taken84]
    split
    · rfl
    · exact congrArg (fun p => {s84 with pc := p}) (advanceAt (s := s84) H84.pc 4)
  obtain ⟨u84,step84,H88⟩ := branch (s := s84) H84 (by decide) (by decide) (br 30 31 28 .BNE) (by decide) (decode84 _ H84.board)
    (retireBne _ s84 H84.agree H84.board 30 31 28 (by decide) (H84.even (by decide) (by decide))) rfl
    _ cpu84 rfl
  let s88 := {s84 with pc := pcAt e (if ¬(u64At m (rowBase m a i+8) = u64At m (a.query+8)) then 112 else 88)}
  change Ready e (if ¬(u64At m (rowBase m a i+8) = u64At m (a.query+8)) then 112 else 88) u84 s88 at H88
  unfold scanTest1
  by_cases accept : u64At m (rowBase m a i+8) = u64At m (a.query+8)
  · rw [ite_eq_right (fun no => no accept)] at H88
    simp only [accept,true_and, ite_true] at ok ⊢
    have rest := inspect2 ha he i n v tail lt nz reject H88 mem
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, slots] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, row] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, idx] <;> rfl) ok
    exact step76.pre (step80.pre (step84.pre (rest)))

  · rw [ite_eq_left accept] at H88
    simp only [accept,false_and, ite_false] at ok ⊢
    have rest := reject H88 mem
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s88, s84, s80, putSelf, putOther, regPC, slots] <;> rfl) ok
    exact step76.pre (step80.pre (step84.pre (rest)))

private theorem inspect0 (ha : admitted e m a) (he : Entry m a) (i n v : Nat) (tail : List Event)
    (lt : i < a.count) (nz : stored m a i ≠ 0) (reject : ∀ {u : SailMachine} {t : CPU}, Ready e 112 u t → t.mem = m →
      t.reg 5 = addr a.count - 1 → t.reg 6 = addr i → t.reg 7 = addr (n+1) → t.reg 28 = addr (a.table+a.roots) → t.reg 13 = addr (a.table+a.slots) →
      v = ref m a → Runs e m a u t tail)
    {s48 : CPU} (H48 : Ready e 48 u s48) (mem : s48.mem = m)
    (cnt : s48.reg 5 = addr a.count - 1) (ix : s48.reg 6 = addr i)
    (left : s48.reg 7 = addr (n+1)) (roots : s48.reg 28 = addr (a.table+a.roots))
    (slots : s48.reg 13 = addr (a.table+a.slots)) (raw : s48.reg 14 = addr (stored m a i))
    (ok : (if u64At m (rowBase m a i+0) = u64At m (a.query+0) ∧ u64At m (rowBase m a i+8) = u64At m (a.query+8) ∧ u64At m (rowBase m a i+16) = u64At m (a.query+16) ∧ u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v) = ref m a) :
    Runs e m a u s48 (scanTest0 e m a i tail) := by
  obtain ⟨u48,step48,H52⟩ := setReg (s := s48) H48 (by decide) (by decide) (addi 14 14 4095)
    (by decide) (decode48 _ H48.board) (retireAddi _ _ H48.agree H48.board _ _ _) rfl
    14 (addr (index m a i)) (by decide) (by
      change cpuPut (cpuAdvance s48 4) 14 (s48.reg 14 + (-1#64)) = _
      rw [raw,← indexSub m a i nz,BitVec.sub_eq_add_neg])
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 14 (addr (index m a i))
  obtain ⟨u52,step52,H56⟩ := setReg (s := s52) H52 (by decide) (by decide) (addi 29 0 104)
    (by decide) (decode52 _ H52.board) (retireAddi _ _ H52.agree H52.board _ _ _) rfl
    29 (104) (by decide) rfl
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 29 (104)
  obtain ⟨u56,step56,H60⟩ := setReg (s := s56) H56 (by decide) (by decide) (mulInst)
    (by decide) (decode56 _ H56.board) (retireMul _ _ H56.agree H56.board) rfl
    29 (addr (index m a i*104)) (by decide) (by
      change cpuPut (cpuAdvance s56 4) 29 (mult_to_bits_half (l := 64) .Signed .Signed (s56.reg 14) (s56.reg 29) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact]
      simp (config := {decide := true}) only [s56, s52, putSelf, putOther, regPC, BitVec.ofNat_mul] <;> rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 29 (addr (index m a i*104))
  obtain ⟨u60,step60,H64⟩ := setReg (s := s60) H60 (by decide) (by decide) (alu 29 13 29 .ADD)
    (by decide) (decode60 _ H60.board) (retireAdd _ _ H60.agree H60.board _ _ _) rfl
    29 (addr (rowBase m a i)) (by decide) (by
      change cpuPut (cpuAdvance s60 4) 29 (s60.reg 13 + s60.reg 29) = _
      simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, slots, ← BitVec.ofNat_add, rowBase, slot] <;> rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 29 (addr (rowBase m a i))
  have row : s64.reg 29 = addr (rowBase m a i) := putSelf s60 4 29 _ (by decide)
  obtain ⟨u64,step64,H68⟩ := read (s := s64) ha H64 (by decide) (by decide) 29 (rowBase m a i) 32
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, row] <;> rfl) mem
    (by have := fitRow he lt nz; have := he.tableFit;unfold Fits at this ⊢;unfold rowBase slot;omega)
    (by have := he.tableAligned;have := he.slotsAligned;unfold rowBase slot;omega)
    (by
      unfold rowBase slot
      simp only [Nat.add_assoc]
      rw [show addr (a.table+(a.slots+ index m a i*104)) = addr a.table + addr (a.slots+ index m a i*104) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by have := fitRow he lt nz;omega))
    (by intro q hq;apply Or.inl;unfold Within at hq ⊢;unfold rowBase slot at hq;have := fitRow he lt nz;omega) 30 0
    (by decide) (by decide) (by decide) (by decide) (decode64 _ H64.board)
  let s68 := cpuPut (cpuAdvance s64 4) 30 (addr (u64At m (rowBase m a i+0)))
  obtain ⟨u68,step68,H72⟩ := read (s := s68) ha H68 (by decide) (by decide) 11 a.query 32
    ((H68.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 31 0
    (by decide) (by decide) (by decide) (by decide) (decode68 _ H68.board)
  let s72 := cpuPut (cpuAdvance s68 4) 31 (addr (u64At m (a.query+0)))
  have flag72 : s72.reg 30 ≠ s72.reg 31 ↔ ¬(u64At m (rowBase m a i+0) = u64At m (a.query+0)) := by
    simp (config := {decide := true}) only [s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, ne_eq,← BitVec.toNat_inj,Lantern.Reference.DbFind.word]
  have taken72 : s72.pc + (40#13).signExtend 64 = pcAt e 112 := by
    rw [H72.pc,pcAt,BitVec.add_assoc];rfl
  have cpu72 : cpuStep s72 (br 30 31 40 .BNE) = {s72 with pc := pcAt e (if ¬(u64At m (rowBase m a i+0) = u64At m (a.query+0)) then 112 else 76)} := by
    change (if decide (s72.reg 30 ≠ s72.reg 31) then {s72 with pc := s72.pc + (40#13).signExtend 64} else cpuAdvance s72 4) = _
    simp only [decide_eq_true_eq,flag72,taken72]
    split
    · rfl
    · exact congrArg (fun p => {s72 with pc := p}) (advanceAt (s := s72) H72.pc 4)
  obtain ⟨u72,step72,H76⟩ := branch (s := s72) H72 (by decide) (by decide) (br 30 31 40 .BNE) (by decide) (decode72 _ H72.board)
    (retireBne _ s72 H72.agree H72.board 30 31 40 (by decide) (H72.even (by decide) (by decide))) rfl
    _ cpu72 rfl
  let s76 := {s72 with pc := pcAt e (if ¬(u64At m (rowBase m a i+0) = u64At m (a.query+0)) then 112 else 76)}
  change Ready e (if ¬(u64At m (rowBase m a i+0) = u64At m (a.query+0)) then 112 else 76) u72 s76 at H76
  unfold scanTest0
  by_cases accept : u64At m (rowBase m a i+0) = u64At m (a.query+0)
  · rw [ite_eq_right (fun no => no accept)] at H76
    simp only [accept,true_and, ite_true] at ok ⊢
    have rest := inspect1 ha he i n v tail lt nz reject H76 mem
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, slots] <;> rfl)
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, row] <;> rfl)
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, raw] <;> rfl) ok
    exact step48.pre (step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (rest)))))))

  · rw [ite_eq_left accept] at H76
    simp only [accept,false_and, ite_false] at ok ⊢
    have rest := reject H76 mem
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, roots] <;> rfl)
        (by simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, putSelf, putOther, regPC, slots] <;> rfl) ok
    exact step48.pre (step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (rest)))))))

private theorem advance (ha : admitted e m a) (he : Entry m a) (i n : Nat) (_lt : i < a.count) (bound : n+1 ≤ a.count)
    (next : ∀ j, n = j+1 → Chain e m a ((i+1)%a.count) j)
    {s112 : CPU} (H112 : Ready e 112 u s112) (mem : s112.mem = m)
    (cnt : s112.reg 5 = addr a.count - 1) (ix : s112.reg 6 = addr i)
    (left : s112.reg 7 = addr (n+1)) (roots : s112.reg 28 = addr (a.table+a.roots))
    (slots : s112.reg 13 = addr (a.table+a.slots))
    (ok : search m a ((i+1)%a.count) n = ref m a) :
    Runs e m a u s112 (scanAdvance e a n (scan e m a ((i+1)%a.count) n)) := by
  have cap := countBound he
  have small : (addr n).toNat = n := Nat.mod_eq_of_lt (by omega)
  obtain ⟨u112,step112,H116⟩ := setReg (s := s112) H112 (by decide) (by decide) (addi 7 7 4095)
    (by decide) (decode112 _ H112.board) (retireAddi _ _ H112.agree H112.board _ _ _) rfl
    7 (addr n) (by decide) (by
      change cpuPut (cpuAdvance s112 4) 7 (s112.reg 7 + (-1#64)) = _
      rw [left,show addr (n+1) = addr n + 1#64 from BitVec.ofNat_add ..]
      exact congrArg (cpuPut (cpuAdvance s112 4) 7) (show addr n + 1#64 + (-1#64) = addr n by bv_omega))
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 7 (addr n)
  have flag116 : s116.reg 7 = s116.reg 0 ↔ n = 0 := by
    change s116.reg 7 = 0#64 ↔ _
    rw [show s116.reg 7 = addr n from putSelf _ _ _ _ (by decide),← BitVec.toNat_inj,small];rfl
  have taken116 : s116.pc + (16#13).signExtend 64 = pcAt e 132 := by
    rw [H116.pc,pcAt,BitVec.add_assoc];rfl
  have cpu116 : cpuStep s116 (br 7 0 16 .BEQ) = {s116 with pc := pcAt e (if n = 0 then 132 else 120)} := by
    change (if decide (s116.reg 7 = s116.reg 0) then {s116 with pc := s116.pc + (16#13).signExtend 64} else cpuAdvance s116 4) = _
    simp only [decide_eq_true_eq,flag116,taken116]
    split
    · rfl
    · exact congrArg (fun p => {s116 with pc := p}) (advanceAt (s := s116) H116.pc 4)
  obtain ⟨u116,step116,H120⟩ := branch (s := s116) H116 (by decide) (by decide) (br 7 0 16 .BEQ) (by decide) (decode116 _ H116.board)
    (retireBeq _ s116 H116.agree H116.board 7 0 16 (by decide) (H116.even (by decide) (by decide))) rfl
    _ cpu116 rfl
  let s120 := {s116 with pc := pcAt e (if n = 0 then 132 else 120)}
  change Ready e (if n = 0 then 132 else 120) u116 s120 at H120
  unfold scanAdvance
  by_cases hn : n = 0
  · rw [ite_eq_left hn] at H120 ⊢
    rw [hn,empty] at ok
    exact step112.pre (step116.pre (miss ha he H120 mem ok))
  rw [ite_eq_right hn] at H120 ⊢
  have go : ∀ {u : SailMachine} {t : CPU}, Ready e 32 u t → t.mem = m →
      t.reg 5 = addr a.count - 1 → t.reg 6 = addr ((i+1)%a.count) →
      t.reg 7 = addr n → t.reg 28 = addr (a.table+a.roots) → t.reg 13 = addr (a.table+a.slots) → Runs e m a u t (scan e m a ((i+1)%a.count) n) := by
    cases n with
    | zero => contradiction
    | succ j => exact fun h mem hb hc hi hl hs => next j rfl h mem hb hc hi hl hs ok
  obtain ⟨u120,step120,H124⟩ := setReg (s := s120) H120 (by decide) (by decide) (addi 6 6 1)
    (by decide) (decode120 _ H120.board) (retireAddi _ _ H120.agree H120.board _ _ _) rfl
    6 (addr (i+1)) (by decide) (by
      change cpuPut (cpuAdvance s120 4) 6 (s120.reg 6 + addr 1) = _
      simp (config := {decide := true}) only [s120, s116, putSelf, putOther, regPC, ix, ← BitVec.ofNat_add])
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  let s124 := cpuPut (cpuAdvance s120 4) 6 (addr (i+1))
  obtain ⟨u124,step124,H128⟩ := setReg (s := s124) H124 (by decide) (by decide) (alu 6 6 5 .AND)
    (by decide) (decode124 _ H124.board) (retireAND _ _ H124.agree H124.board _ _ _) rfl
    6 (addr ((i+1)%a.count)) (by decide) (by
      change cpuPut (cpuAdvance s124 4) 6 (s124.reg 6 &&& s124.reg 5) = _
      simp (config := {decide := true}) only [s124, s120, s116, putSelf, putOther, regPC, cnt, he.mask])
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s128 := cpuPut (cpuAdvance s124 4) 6 (addr ((i+1)%a.count))
  have flag128 : s128.reg 0 = s128.reg 0 ↔ True := by
    simp
  have taken128 : s128.pc + (8096#13).signExtend 64 = pcAt e 32 := by
    rw [H128.pc,pcAt,BitVec.add_assoc];rfl
  have cpu128 : cpuStep s128 (br 0 0 8096 .BEQ) = {s128 with pc := pcAt e (if True then 32 else 132)} := by
    change (if decide (s128.reg 0 = s128.reg 0) then {s128 with pc := s128.pc + (8096#13).signExtend 64} else cpuAdvance s128 4) = _
    simp only [decide_eq_true_eq,flag128,taken128]
    split
    · rfl
    · exact congrArg (fun p => {s128 with pc := p}) (advanceAt (s := s128) H128.pc 4)
  obtain ⟨u128,step128,H132⟩ := branch (s := s128) H128 (by decide) (by decide) (br 0 0 8096 .BEQ) (by decide) (decode128 _ H128.board)
    (retireBeq _ s128 H128.agree H128.board 0 0 8096 (by decide) (H128.even (by decide) (by decide))) rfl
    _ cpu128 rfl
  let s132 := {s128 with pc := pcAt e (if True then 32 else 132)}
  change Ready e (if True then 32 else 132) u128 s132 at H132
  rw [ite_true] at H132
  have rest := go H132 mem
      (by simp (config := {decide := true}) only [s132, s128, s124, s120, s116, putSelf, putOther, regPC, cnt] <;> rfl)
      (by simp (config := {decide := true}) only [s132, s128, s124, s120, s116, putSelf, putOther, regPC, ix] <;> rfl)
      (by simp (config := {decide := true}) only [s132, s128, s124, s120, s116, putSelf, putOther, regPC, left] <;> rfl)
      (by simp (config := {decide := true}) only [s132, s128, s124, s120, s116, putSelf, putOther, regPC, roots] <;> rfl)
      (by simp (config := {decide := true}) only [s132, s128, s124, s120, s116, putSelf, putOther, regPC, slots] <;> rfl)
  exact step112.pre (step116.pre (step120.pre (step124.pre (step128.pre (rest)))))

private theorem probe (ha : admitted e m a) (he : Entry m a) (i n : Nat) (lt : i < a.count) (bound : n+1 ≤ a.count)
    (next : ∀ j, n = j+1 → Chain e m a ((i+1)%a.count) j) :
    Chain e m a i n := by
  intro u s32 H32 mem cnt ix left roots slots ok
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (shift 29 6 3 .SLLI)
    (by decide) (decode32 _ H32.board) (retireSll _ _ H32.agree H32.board _ _ _) rfl
    29 (addr (i*8)) (by decide) (by
      change cpuPut (cpuAdvance s32 4) 29 (s32.reg 6 <<< (3 : Nat)) = _
      rw [ix,BitVec.shiftLeft_eq_mul_twoPow]
      exact congrArg (cpuPut (cpuAdvance s32 4) 29) (BitVec.ofNat_mul ..).symm)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 29 (addr (i*8))
  obtain ⟨u36,step36,H40⟩ := setReg (s := s36) H36 (by decide) (by decide) (alu 29 28 29 .ADD)
    (by decide) (decode36 _ H36.board) (retireAdd _ _ H36.agree H36.board _ _ _) rfl
    29 (addr (bucket a i)) (by decide) (by
      change cpuPut (cpuAdvance s36 4) 29 (s36.reg 28 + s36.reg 29) = _
      simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, roots, bucket, ← BitVec.ofNat_add])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 29 (addr (bucket a i))
  have row : s40.reg 29 = addr (bucket a i) := putSelf _ _ _ _ (by decide)
  obtain ⟨u40,step40,H44⟩ := read (s := s40) ha H40 (by decide) (by decide) 29 (bucket a i) 8
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, row] <;> rfl) mem
    (by have := fitBucket he lt; have := he.tableFit;unfold Fits at this ⊢;unfold bucket;omega)
    (by have := he.tableAligned;have := he.rootsAligned;unfold bucket;omega)
    (by
      unfold bucket
      simp only [Nat.add_assoc]
      rw [show addr (a.table+(a.roots+ i*8)) = addr a.table + addr (a.roots+ i*8) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by have := fitBucket he lt;omega))
    (by intro q hq;apply Or.inl;unfold Within at hq ⊢;unfold bucket at hq;have := fitBucket he lt;omega) 14 0
    (by decide) (by decide) (by decide) (by decide) (decode40 _ H40.board)
  let s44 := cpuPut (cpuAdvance s40 4) 14 (addr (u64At m (bucket a i + 0)))
  have flag44 : s44.reg 14 = s44.reg 0 ↔ stored m a i = 0 := by
    change s44.reg 14 = 0#64 ↔ _
    rw [show s44.reg 14 = addr (stored m a i) from putSelf _ _ _ _ (by decide),← BitVec.toNat_inj,stored,Lantern.Reference.DbFind.word];rfl
  have taken44 : s44.pc + (88#13).signExtend 64 = pcAt e 132 := by
    rw [H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu44 : cpuStep s44 (br 14 0 88 .BEQ) = {s44 with pc := pcAt e (if stored m a i = 0 then 132 else 48)} := by
    change (if decide (s44.reg 14 = s44.reg 0) then {s44 with pc := s44.pc + (88#13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,flag44,taken44]
    split
    · rfl
    · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u44,step44,H48⟩ := branch (s := s44) H44 (by decide) (by decide) (br 14 0 88 .BEQ) (by decide) (decode44 _ H44.board)
    (retireBeq _ s44 H44.agree H44.board 14 0 88 (by decide) (H44.even (by decide) (by decide))) rfl
    _ cpu44 rfl
  let s48 := {s44 with pc := pcAt e (if stored m a i = 0 then 132 else 48)}
  change Ready e (if stored m a i = 0 then 132 else 48) u44 s48 at H48
  rw [more] at ok
  rw [scan]
  by_cases nz : stored m a i = 0
  · rw [ite_eq_left nz] at H48 ok ⊢
    have rest := miss ha he H48 mem ok
    exact step32.pre (step36.pre (step40.pre (step44.pre (rest))))

  rw [ite_eq_right nz] at H48 ok ⊢
  have rest := inspect0 ha he i n _ _ lt nz (advance ha he i n lt bound next) H48 mem
      (by simp (config := {decide := true}) only [s48, s44, s40, s36, putSelf, putOther, regPC, cnt] <;> rfl)
      (by simp (config := {decide := true}) only [s48, s44, s40, s36, putSelf, putOther, regPC, ix] <;> rfl)
      (by simp (config := {decide := true}) only [s48, s44, s40, s36, putSelf, putOther, regPC, left] <;> rfl)
      (by simp (config := {decide := true}) only [s48, s44, s40, s36, putSelf, putOther, regPC, roots] <;> rfl)
      (by simp (config := {decide := true}) only [s48, s44, s40, s36, putSelf, putOther, regPC, slots] <;> rfl)
      (by simp (config := {decide := true}) only [s48, s44, s40, s36, putSelf, putOther, regPC, stored, Nat.add_zero]) ok
  exact step32.pre (step36.pre (step40.pre (step44.pre (rest))))

private theorem loop (ha : admitted e m a) (he : Entry m a) (n i : Nat) (lt : i < a.count)
    (bound : n+1 ≤ a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero => exact probe ha he i 0 lt bound (by intro j h;omega)
  | succ k ih =>
    refine probe ha he i _ lt bound ?_
    intro j hj
    cases hj
    exact ih _ (Nat.mod_lt _ he.positive) (by omega)

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q
  board : ScalarBoard final.sail
  agreement : StateAgrees e.canRead final.sail final.cpu

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem := funext h.memory
  have base : s0.reg 10 = addr a.table := h.argRegs 0 (by simp [argsList])
  have run : Runs e m a e.sail e.cpu (footprint e m a) := by
    unfold footprint
    obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by decide) 10 a.table a.extent
      (by simp (config := {decide := true}) only [putSelf, putOther, regPC, base] <;> rfl) mem he.tableFit he.tableAligned ha.2.2.1 (fun _ h => Or.inl h) 28 40
      (by have := he.headerFit;omega) (by decide) (by decide) (by decide) (decode0 _ H0.board)
    let s4 := cpuPut (cpuAdvance s0 4) 28 (addr (u64At m (a.table+40)))
    obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by decide) (alu 28 10 28 .ADD)
      (by decide) (decode4 _ H4.board) (retireAdd _ _ H4.agree H4.board _ _ _) rfl
      28 (addr (a.table+a.roots)) (by decide) (by
        change cpuPut (cpuAdvance s4 4) 28 (s4.reg 10 + s4.reg 28) = _
        simp (config := {decide := true}) only [s4, putSelf, putOther, regPC, base, he.rootsEq, ← BitVec.ofNat_add])
      (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
    let s8 := cpuPut (cpuAdvance s4 4) 28 (addr (a.table+a.roots))
    obtain ⟨u8,step8,H12⟩ := read (s := s8) ha H8 (by decide) (by decide) 10 a.table a.extent
      (by simp (config := {decide := true}) only [s8, s4, putSelf, putOther, regPC, base] <;> rfl) mem he.tableFit he.tableAligned ha.2.2.1 (fun _ h => Or.inl h) 7 48
      (by have := he.headerFit;omega) (by decide) (by decide) (by decide) (decode8 _ H8.board)
    let s12 := cpuPut (cpuAdvance s8 4) 7 (addr (u64At m (a.table+48)))
    obtain ⟨u12,step12,H16⟩ := setReg (s := s12) H12 (by decide) (by decide) (addi 5 7 4095)
      (by decide) (decode12 _ H12.board) (retireAddi _ _ H12.agree H12.board _ _ _) rfl
      5 (addr a.count - 1) (by decide) (by
        change cpuPut (cpuAdvance s12 4) 5 (s12.reg 7 + (-1#64)) = _
        simp (config := {decide := true}) only [s12, s8, s4, putSelf, putOther, regPC, he.countEq, BitVec.sub_eq_add_neg] <;> rfl)
      (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
    let s16 := cpuPut (cpuAdvance s12 4) 5 (addr a.count - 1)
    obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by decide) 10 a.table a.extent
      (by simp (config := {decide := true}) only [s16, s12, s8, s4, putSelf, putOther, regPC, base] <;> rfl) mem he.tableFit he.tableAligned ha.2.2.1 (fun _ h => Or.inl h) 13 24
      (by have := he.headerFit;omega) (by decide) (by decide) (by decide) (decode16 _ H16.board)
    let s20 := cpuPut (cpuAdvance s16 4) 13 (addr (u64At m (a.table+24)))
    obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (alu 13 10 13 .ADD)
      (by decide) (decode20 _ H20.board) (retireAdd _ _ H20.agree H20.board _ _ _) rfl
      13 (addr (a.table+a.slots)) (by decide) (by
        change cpuPut (cpuAdvance s20 4) 13 (s20.reg 10 + s20.reg 13) = _
        simp (config := {decide := true}) only [s20, s16, s12, s8, s4, putSelf, putOther, regPC, base, he.slotsEq, ← BitVec.ofNat_add])
      (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
    let s24 := cpuPut (cpuAdvance s20 4) 13 (addr (a.table+a.slots))
    obtain ⟨u24,step24,H28⟩ := read (s := s24) ha H24 (by decide) (by decide) 11 a.query 32
      ((H24.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
      mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 6 0
      (by decide) (by decide) (by decide) (by decide) (decode24 _ H24.board)
    let s28 := cpuPut (cpuAdvance s24 4) 6 (addr (u64At m (a.query+0)))
    obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (alu 6 6 5 .AND)
      (by decide) (decode28 _ H28.board) (retireAND _ _ H28.agree H28.board _ _ _) rfl
      6 (addr (start m a)) (by decide) (by
        change cpuPut (cpuAdvance s28 4) 6 (s28.reg 6 &&& s28.reg 5) = _
        simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.mask, start, Nat.add_zero])
      (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
    let s32 := cpuPut (cpuAdvance s28 4) 6 (addr (start m a))
    have pos := he.positive
    obtain ⟨j,hj⟩ : ∃ j, a.count = j+1 := ⟨a.count-1,by omega⟩
    rw [hj]
    have rest := loop ha he j (start m a) (Nat.mod_lt _ pos) (by omega) H32 mem
        (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.countEq, ← hj] <;> rfl)
        (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.countEq, ← hj] <;> rfl)
        (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.countEq, ← hj] <;> rfl)
        (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.countEq, ← hj] <;> rfl)
        (by simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, he.countEq, ← hj] <;> rfl)
        (by rw [ref_eq _ _ he,hj])
    exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (rest))))))))

  obtain ⟨f,hw,ret,sys,w,frame,board,ag⟩ := run
  exact ⟨⟨f,hw,⟨ret,sys⟩,w,frame,board,ag⟩⟩

end Lantern.Proofs.RISCV64.DbFind
