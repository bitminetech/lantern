import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.NodeNextPeer.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeNextPeer

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeNextPeer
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 104 ∨ off = 112 ∨ off = 16) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u



private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ contract.result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬contract.writable m a q → f.cpu.mem q = m q)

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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 29 ∧ r ≠ 28 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 120) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 120)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 120)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 29 ∨ dst = 28 ∨ dst = 30 ∨ dst = 31)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h13 h28 h30 h31
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h13 h28 h30 h31)

private theorem read (ha : admitted e m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 120)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 104 ∨ off = 112 ∨ off = 16)
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29 ∨ rd = 30 ∨ rd = 31)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (readAt rd base (BitVec.ofNat 12 off))) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n input mem hf al ram allowed
    rd off ok (by rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have ret : Retired e.canRead u s 4 (readAt rd base (BitVec.ofNat 12 off)) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ (by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem close (ha : admitted e m a) (h : Ready e k u s)
    (ok : contract.result m a (s.reg 10).toNat s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q))
    (evenK : k%2 = 0) (lim : k+2 ≤ 120) (room : k+4 ≤ 120 ∨ k%4 = 2)
    (wide : isRVC (half k) = true) (dec : Dec16 u k returnInst) :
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

private theorem branch (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 120)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved


private theorem finish112 (ha : admitted e m a) (h : Ready e 116 u s) (ok : contract.result m a 0 s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q)) :
    Runs e m a u s [quiet e 116,quiet e 118] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 116 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by decide) (decode116 _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e 118 v b := by
    refine ⟨advanceAt (s := s) (i := 116) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y d f
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y d f)
  have frag : Fragment e u s v b (quiet e 116) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by decide) (decode118 _ bd))


private theorem commit112 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 112 u s) (mem : s.mem = m) (value : s.reg 6 = addr (ref m a))
    (hv : ref m a < 2^64) :
    Runs e m a u s [writeLog e 112 a.out,quiet e 116,quiet e 118] := by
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
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 6 12 0
      (ptr.symm ▸ ha.2.2.2.2) (ptr.symm ▸ aligned)
  have cpu : cpuStep s publish = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12 + (0#12).signExtend 64) (s.reg 6) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s publish,none⟩ : Event) = writeLog e 112 a.out :=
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
  obtain ⟨v,frag,rdy⟩ := exec32 h (by decide) (by decide) publish (by decide) (decode112 _ h.board)
    rt rfl cpu obs (j := 116) (advanceAt (s := s) (i := 112) h.pc 4) code h.saved
  exact frag.pre (finish112 ha rdy ⟨⟨rfl,hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,
    fun x hx => (frame x hx).trans (congrFun mem x)⟩)


def finishLog (e : Env) (a : Args) := [writeLog e 112 a.out,quiet e 116,quiet e 118]


def scanAdvance (e : Env) (a : Args) (i n : Nat) (tail : List Event) :=
  quiet e 84 :: quiet e 88 :: (if n = 0 then quiet e 108 :: finishLog e a else
    quiet e 92 :: quiet e 96 :: (if i+1 < a.count then tail else quiet e 100 :: quiet e 104 :: tail))

def scanTest3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 72 (atIndex a i+112) :: readLog e 76 (a.query+40) :: quiet e 80 ::
      (if u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then finishLog e a else tail)

def scanTest2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 60 (atIndex a i+104) :: readLog e 64 (a.query+32) :: quiet e 68 ::
      (if u64At m (a.query+32) ≤ u64At m (atIndex a i+104) then scanTest3 e m a i tail else tail)

def scanTest1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 48 (atIndex a i+24) :: readLog e 52 (a.query+24) :: quiet e 56 ::
      (if u64At m (atIndex a i+24) = u64At m (a.query+24) then scanTest2 e m a i tail else tail)

def scanTest0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 24 :: quiet e 28 :: readLog e 32 (atIndex a i+16) ::
      readLog e 36 (a.query+16) :: quiet e 40 :: quiet e 44 ::
      (if (u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16) then scanTest1 e m a i tail else tail)

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => quiet e 108 :: finishLog e a
  | i, n+1 => scanTest0 e m a i (scanAdvance e a i n (scan e m a ((i+1)%a.count) n))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.query+0) :: quiet e 4 :: (if a.count = 0 then quiet e 108 :: finishLog e a else
    readLog e 8 (a.query+8) :: quiet e 12 :: quiet e 16 ::
      quiet e 20 :: scan e m a (start m a) a.count)

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ {u : SailMachine} {s : CPU}, Ready e 24 u s → s.mem = m → s.reg 10 = addr a.table → s.reg 5 = addr a.count →
    s.reg 6 = addr i → s.reg 7 = addr (n+1) → s.reg 28 = 240 →
    search m a i (n+1) = ref m a → Runs e m a u s (scan e m a i (n+1))

private theorem miss (ha : admitted e m a) (he : Entry m a)
    {s108 : CPU} (H108 : Ready e 108 u s108) (mem : s108.mem = m) (ok : missing = ref m a) :
    Runs e m a u s108 (quiet e 108 :: finishLog e a) := by
  obtain ⟨u108,step108,H112⟩ := setReg (s := s108) H108 (by decide) (by decide) (addi 6 0 4095)
    (by decide) (decode108 _ H108.board) (retireAddi _ _ H108.agree H108.board _ _ _) rfl
    6 (addr missing) (by decide) (by
      change cpuPut (cpuAdvance s108 4) 6 (0#64 + (4095#12).signExtend 64) = _
      exact congrArg (cpuPut (cpuAdvance s108 4) 6) (by decide))
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 6 (addr missing)
  have val : s112.reg 6 = addr (ref m a) := (putSelf s108 4 6 _ (by decide)).trans (congrArg addr ok)
  have hv : ref m a < 2^64 := ok ▸ (by decide : missing < 2^64)
  exact step108.pre (commit112 ha he H112 mem val hv)

private theorem inspect3 (ha : admitted e m a) (he : Entry m a) (i n v : Nat) (tail : List Event)
    (lt : i < a.count) (reject : ∀ {u : SailMachine} {t : CPU}, Ready e 84 u t → t.mem = m → t.reg 10 = addr a.table →
      t.reg 5 = addr a.count → t.reg 6 = addr i → t.reg 7 = addr (n+1) → t.reg 28 = 240 →
      v = ref m a → Runs e m a u t tail)
    {s72 : CPU} (H72 : Ready e 72 u s72) (mem : s72.mem = m) (base : s72.reg 10 = addr a.table)
    (cnt : s72.reg 5 = addr a.count) (ix : s72.reg 6 = addr i)
    (left : s72.reg 7 = addr (n+1)) (stride : s72.reg 28 = 240)
    (row : s72.reg 29 = addr (atIndex a i))
    (ok : (if u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v) = ref m a) :
    Runs e m a u s72 (scanTest3 e m a i tail) := by
  obtain ⟨u72,step72,H76⟩ := read (s := s72) ha H72 (by decide) (by decide) 29 (atIndex a i) 120
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, row] <;> rfl) mem
    (by have := he.tableFit;unfold Fits at this ⊢;unfold atIndex;omega)
    (alignedAt he i) (by
      rw [atIndex,show addr (a.table + i*240) = addr a.table + addr (i*240) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by omega))
    (by intro q hq;apply Or.inl;unfold Within at hq ⊢;unfold atIndex at hq;omega) 30 112
    (by decide) (by decide) (by decide) (by decide) (decode72 _ H72.board)
  let s76 := cpuPut (cpuAdvance s72 4) 30 (addr (u64At m (atIndex a i+112)))
  obtain ⟨u76,step76,H80⟩ := read (s := s76) ha H76 (by decide) (by decide) 11 a.query 48
    ((H76.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 31 40
    (by decide) (by decide) (by decide) (by decide) (decode76 _ H76.board)
  let s80 := cpuPut (cpuAdvance s76 4) 31 (addr (u64At m (a.query+40)))
  have flag80 : (s80.reg 30).toNat ≤ (s80.reg 31).toNat ↔ u64At m (atIndex a i+112) ≤ u64At m (a.query+40) := by
    simp (config := {decide := true}) only [s80, s76, putSelf, putOther, regPC, Lantern.Reference.NodeNextPeer.word]
  have taken80 : s80.pc + (32#13).signExtend 64 = pcAt e 112 := by
    rw [H80.pc,pcAt,BitVec.add_assoc];rfl
  have cpu80 : cpuStep s80 (br 31 30 32 .BGEU) = {s80 with pc := pcAt e (if u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then 112 else 84)} := by
    change (if decide ((s80.reg 30).toNat ≤ (s80.reg 31).toNat) then {s80 with pc := s80.pc + (32#13).signExtend 64} else cpuAdvance s80 4) = _
    simp only [decide_eq_true_eq,flag80,taken80]
    split
    · rfl
    · exact congrArg (fun p => {s80 with pc := p}) (advanceAt (s := s80) H80.pc 4)
  obtain ⟨u80,step80,H84⟩ := branch (s := s80) H80 (by decide) (by decide) (br 31 30 32 .BGEU) (by decide) (decode80 _ H80.board)
    (retireBgeu _ s80 H80.agree H80.board 31 30 32 (by decide) (H80.even (by decide) (by decide))) rfl
    _ cpu80 rfl
  let s84 := {s80 with pc := pcAt e (if u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then 112 else 84)}
  change Ready e (if u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then 112 else 84) u80 s84 at H84
  unfold scanTest3
  by_cases accept : u64At m (atIndex a i+112) ≤ u64At m (a.query+40)
  · rw [ite_eq_left accept] at H84
    simp only [accept,true_and, ite_true] at ok ⊢
    have rest := commit112 ha he H84 mem
      (by rw [← ok]; simp (config := {decide := true}) only [s84, s80, s76, putSelf, putOther, regPC, ix] <;> rfl)
      (by rw [← ok];exact Nat.lt_trans lt (countBound he))
    exact step72.pre (step76.pre (step80.pre (rest)))

  · rw [ite_eq_right accept] at H84
    simp only [accept,false_and, ite_false] at ok ⊢
    have rest := reject H84 mem
        (by simp (config := {decide := true}) only [s84, s80, s76, putSelf, putOther, regPC, base] <;> rfl)
        (by simp (config := {decide := true}) only [s84, s80, s76, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s84, s80, s76, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s84, s80, s76, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s84, s80, s76, putSelf, putOther, regPC, stride] <;> rfl) ok
    exact step72.pre (step76.pre (step80.pre (rest)))

private theorem inspect2 (ha : admitted e m a) (he : Entry m a) (i n v : Nat) (tail : List Event)
    (lt : i < a.count) (reject : ∀ {u : SailMachine} {t : CPU}, Ready e 84 u t → t.mem = m → t.reg 10 = addr a.table →
      t.reg 5 = addr a.count → t.reg 6 = addr i → t.reg 7 = addr (n+1) → t.reg 28 = 240 →
      v = ref m a → Runs e m a u t tail)
    {s60 : CPU} (H60 : Ready e 60 u s60) (mem : s60.mem = m) (base : s60.reg 10 = addr a.table)
    (cnt : s60.reg 5 = addr a.count) (ix : s60.reg 6 = addr i)
    (left : s60.reg 7 = addr (n+1)) (stride : s60.reg 28 = 240)
    (row : s60.reg 29 = addr (atIndex a i))
    (ok : (if u64At m (a.query+32) ≤ u64At m (atIndex a i+104) ∧ u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v) = ref m a) :
    Runs e m a u s60 (scanTest2 e m a i tail) := by
  obtain ⟨u60,step60,H64⟩ := read (s := s60) ha H60 (by decide) (by decide) 29 (atIndex a i) 120
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, row] <;> rfl) mem
    (by have := he.tableFit;unfold Fits at this ⊢;unfold atIndex;omega)
    (alignedAt he i) (by
      rw [atIndex,show addr (a.table + i*240) = addr a.table + addr (i*240) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by omega))
    (by intro q hq;apply Or.inl;unfold Within at hq ⊢;unfold atIndex at hq;omega) 30 104
    (by decide) (by decide) (by decide) (by decide) (decode60 _ H60.board)
  let s64 := cpuPut (cpuAdvance s60 4) 30 (addr (u64At m (atIndex a i+104)))
  obtain ⟨u64,step64,H68⟩ := read (s := s64) ha H64 (by decide) (by decide) 11 a.query 48
    ((H64.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 31 32
    (by decide) (by decide) (by decide) (by decide) (decode64 _ H64.board)
  let s68 := cpuPut (cpuAdvance s64 4) 31 (addr (u64At m (a.query+32)))
  have flag68 : (s68.reg 30).toNat < (s68.reg 31).toNat ↔ ¬(u64At m (a.query+32) ≤ u64At m (atIndex a i+104)) := by
    simp (config := {decide := true}) only [s68, s64, putSelf, putOther, regPC, Lantern.Reference.NodeNextPeer.word,Nat.not_le]
  have taken68 : s68.pc + (16#13).signExtend 64 = pcAt e 84 := by
    rw [H68.pc,pcAt,BitVec.add_assoc];rfl
  have cpu68 : cpuStep s68 (br 30 31 16 .BLTU) = {s68 with pc := pcAt e (if ¬(u64At m (a.query+32) ≤ u64At m (atIndex a i+104)) then 84 else 72)} := by
    change (if decide ((s68.reg 30).toNat < (s68.reg 31).toNat) then {s68 with pc := s68.pc + (16#13).signExtend 64} else cpuAdvance s68 4) = _
    simp only [decide_eq_true_eq,flag68,taken68]
    split
    · rfl
    · exact congrArg (fun p => {s68 with pc := p}) (advanceAt (s := s68) H68.pc 4)
  obtain ⟨u68,step68,H72⟩ := branch (s := s68) H68 (by decide) (by decide) (br 30 31 16 .BLTU) (by decide) (decode68 _ H68.board)
    (retireBltu _ s68 H68.agree H68.board 30 31 16 (by
      apply access0_of_mod2
      change (s68.pc + (16#13).signExtend 64).toNat % 2 = 0
      rw [taken68,pcAt,pcNat H68.code (by decide)]
      have := H68.code.aligned
      omega)) rfl
    _ cpu68 rfl
  let s72 := {s68 with pc := pcAt e (if ¬(u64At m (a.query+32) ≤ u64At m (atIndex a i+104)) then 84 else 72)}
  change Ready e (if ¬(u64At m (a.query+32) ≤ u64At m (atIndex a i+104)) then 84 else 72) u68 s72 at H72
  unfold scanTest2
  by_cases accept : u64At m (a.query+32) ≤ u64At m (atIndex a i+104)
  · rw [ite_eq_right (fun no => no accept)] at H72
    simp only [accept,true_and, ite_true] at ok ⊢
    have rest := inspect3 ha he i n v tail lt reject H72 mem
        (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, base] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, stride] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, row] <;> rfl) ok
    exact step60.pre (step64.pre (step68.pre (rest)))

  · rw [ite_eq_left accept] at H72
    simp only [accept,false_and, ite_false] at ok ⊢
    have rest := reject H72 mem
        (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, base] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s72, s68, s64, putSelf, putOther, regPC, stride] <;> rfl) ok
    exact step60.pre (step64.pre (step68.pre (rest)))

private theorem inspect1 (ha : admitted e m a) (he : Entry m a) (i n v : Nat) (tail : List Event)
    (lt : i < a.count) (reject : ∀ {u : SailMachine} {t : CPU}, Ready e 84 u t → t.mem = m → t.reg 10 = addr a.table →
      t.reg 5 = addr a.count → t.reg 6 = addr i → t.reg 7 = addr (n+1) → t.reg 28 = 240 →
      v = ref m a → Runs e m a u t tail)
    {s48 : CPU} (H48 : Ready e 48 u s48) (mem : s48.mem = m) (base : s48.reg 10 = addr a.table)
    (cnt : s48.reg 5 = addr a.count) (ix : s48.reg 6 = addr i)
    (left : s48.reg 7 = addr (n+1)) (stride : s48.reg 28 = 240)
    (row : s48.reg 29 = addr (atIndex a i))
    (ok : (if u64At m (atIndex a i+24) = u64At m (a.query+24) ∧ u64At m (a.query+32) ≤ u64At m (atIndex a i+104) ∧ u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v) = ref m a) :
    Runs e m a u s48 (scanTest1 e m a i tail) := by
  obtain ⟨u48,step48,H52⟩ := read (s := s48) ha H48 (by decide) (by decide) 29 (atIndex a i) 120
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, row] <;> rfl) mem
    (by have := he.tableFit;unfold Fits at this ⊢;unfold atIndex;omega)
    (alignedAt he i) (by
      rw [atIndex,show addr (a.table + i*240) = addr a.table + addr (i*240) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by omega))
    (by intro q hq;apply Or.inl;unfold Within at hq ⊢;unfold atIndex at hq;omega) 30 24
    (by decide) (by decide) (by decide) (by decide) (decode48 _ H48.board)
  let s52 := cpuPut (cpuAdvance s48 4) 30 (addr (u64At m (atIndex a i+24)))
  obtain ⟨u52,step52,H56⟩ := read (s := s52) ha H52 (by decide) (by decide) 11 a.query 48
    ((H52.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 31 24
    (by decide) (by decide) (by decide) (by decide) (decode52 _ H52.board)
  let s56 := cpuPut (cpuAdvance s52 4) 31 (addr (u64At m (a.query+24)))
  have flag56 : s56.reg 30 ≠ s56.reg 31 ↔ ¬(u64At m (atIndex a i+24) = u64At m (a.query+24)) := by
    simp (config := {decide := true}) only [s56, s52, putSelf, putOther, regPC, ne_eq,← BitVec.toNat_inj,Lantern.Reference.NodeNextPeer.word]
  have taken56 : s56.pc + (28#13).signExtend 64 = pcAt e 84 := by
    rw [H56.pc,pcAt,BitVec.add_assoc];rfl
  have cpu56 : cpuStep s56 (br 30 31 28 .BNE) = {s56 with pc := pcAt e (if ¬(u64At m (atIndex a i+24) = u64At m (a.query+24)) then 84 else 60)} := by
    change (if decide (s56.reg 30 ≠ s56.reg 31) then {s56 with pc := s56.pc + (28#13).signExtend 64} else cpuAdvance s56 4) = _
    simp only [decide_eq_true_eq,flag56,taken56]
    split
    · rfl
    · exact congrArg (fun p => {s56 with pc := p}) (advanceAt (s := s56) H56.pc 4)
  obtain ⟨u56,step56,H60⟩ := branch (s := s56) H56 (by decide) (by decide) (br 30 31 28 .BNE) (by decide) (decode56 _ H56.board)
    (retireBne _ s56 H56.agree H56.board 30 31 28 (by decide) (H56.even (by decide) (by decide))) rfl
    _ cpu56 rfl
  let s60 := {s56 with pc := pcAt e (if ¬(u64At m (atIndex a i+24) = u64At m (a.query+24)) then 84 else 60)}
  change Ready e (if ¬(u64At m (atIndex a i+24) = u64At m (a.query+24)) then 84 else 60) u56 s60 at H60
  unfold scanTest1
  by_cases accept : u64At m (atIndex a i+24) = u64At m (a.query+24)
  · rw [ite_eq_right (fun no => no accept)] at H60
    simp only [accept,true_and, ite_true] at ok ⊢
    have rest := inspect2 ha he i n v tail lt reject H60 mem
        (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, base] <;> rfl)
        (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, stride] <;> rfl)
        (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, row] <;> rfl) ok
    exact step48.pre (step52.pre (step56.pre (rest)))

  · rw [ite_eq_left accept] at H60
    simp only [accept,false_and, ite_false] at ok ⊢
    have rest := reject H60 mem
        (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, base] <;> rfl)
        (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s60, s56, s52, putSelf, putOther, regPC, stride] <;> rfl) ok
    exact step48.pre (step52.pre (step56.pre (rest)))

private theorem inspect0 (ha : admitted e m a) (he : Entry m a) (i n v : Nat) (tail : List Event)
    (lt : i < a.count) (reject : ∀ {u : SailMachine} {t : CPU}, Ready e 84 u t → t.mem = m → t.reg 10 = addr a.table →
      t.reg 5 = addr a.count → t.reg 6 = addr i → t.reg 7 = addr (n+1) → t.reg 28 = 240 →
      v = ref m a → Runs e m a u t tail)
    {s24 : CPU} (H24 : Ready e 24 u s24) (mem : s24.mem = m) (base : s24.reg 10 = addr a.table)
    (cnt : s24.reg 5 = addr a.count) (ix : s24.reg 6 = addr i)
    (left : s24.reg 7 = addr (n+1)) (stride : s24.reg 28 = 240)
    (ok : (if (u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16) ∧ u64At m (atIndex a i+24) = u64At m (a.query+24) ∧ u64At m (a.query+32) ≤ u64At m (atIndex a i+104) ∧ u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v) = ref m a) :
    Runs e m a u s24 (scanTest0 e m a i tail) := by
  obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by decide) (mulInst)
    (by decide) (decode24 _ H24.board) (retireMul _ _ H24.agree H24.board) rfl
    29 (addr (i*240)) (by decide) (by
      change cpuPut (cpuAdvance s24 4) 29 (mult_to_bits_half (l := 64) .Signed .Signed (s24.reg 6) (s24.reg 28) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,ix,stride]
      exact congrArg (cpuPut (cpuAdvance s24 4) 29) (BitVec.ofNat_mul ..).symm)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 29 (addr (i*240))
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (alu 29 29 10 .ADD)
    (by decide) (decode28 _ H28.board) (retireAdd _ _ H28.agree H28.board _ _ _) rfl
    29 (addr (atIndex a i)) (by decide) (by
      change cpuPut (cpuAdvance s28 4) 29 (s28.reg 29 + s28.reg 10) = _
      rw [show s28.reg 10 = addr a.table from (putOther s24 4 29 10 _ (by decide)).trans base,
        show s28.reg 29 = addr (i*240) from putSelf s24 4 29 _ (by decide),BitVec.add_comm,← BitVec.ofNat_add]
      rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 29 (addr (atIndex a i))
  have row : s32.reg 29 = addr (atIndex a i) := putSelf s28 4 29 _ (by decide)
  obtain ⟨u32,step32,H36⟩ := read (s := s32) ha H32 (by decide) (by decide) 29 (atIndex a i) 120
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, row] <;> rfl) mem
    (by have := he.tableFit;unfold Fits at this ⊢;unfold atIndex;omega)
    (alignedAt he i) (by
      rw [atIndex,show addr (a.table + i*240) = addr a.table + addr (i*240) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by omega))
    (by intro q hq;apply Or.inl;unfold Within at hq ⊢;unfold atIndex at hq;omega) 30 16
    (by decide) (by decide) (by decide) (by decide) (decode32 _ H32.board)
  let s36 := cpuPut (cpuAdvance s32 4) 30 (addr (u64At m (atIndex a i+16)))
  obtain ⟨u36,step36,H40⟩ := read (s := s36) ha H36 (by decide) (by decide) 11 a.query 48
    ((H36.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 31 16
    (by decide) (by decide) (by decide) (by decide) (decode36 _ H36.board)
  let s40 := cpuPut (cpuAdvance s36 4) 31 (addr (u64At m (a.query+16)))
  obtain ⟨u40,step40,H44⟩ := setReg (s := s40) H40 (by decide) (by decide) (alu 30 30 31 .AND)
    (by decide) (decode40 _ H40.board) (retireAND _ _ H40.agree H40.board _ _ _) rfl
    30 (addr (u64At m (atIndex a i+16)) &&& addr (u64At m (a.query+16))) (by decide) (by
      change cpuPut (cpuAdvance s40 4) 30 (s40.reg 30 &&& s40.reg 31) = _
      simp (config := {decide := true}) only [s40,s36,putSelf,putOther] <;> rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 30 (addr (u64At m (atIndex a i+16)) &&& addr (u64At m (a.query+16)))
  have flag44 : s44.reg 30 ≠ s44.reg 31 ↔ ¬((u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16)) := by
    simp (config := {decide := true}) only [s44, s40, s36, s32, s28, putSelf, putOther, regPC, ne_eq,mask]
  have taken44 : s44.pc + (40#13).signExtend 64 = pcAt e 84 := by
    rw [H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu44 : cpuStep s44 (br 30 31 40 .BNE) = {s44 with pc := pcAt e (if ¬((u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16)) then 84 else 48)} := by
    change (if decide (s44.reg 30 ≠ s44.reg 31) then {s44 with pc := s44.pc + (40#13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,flag44,taken44]
    split
    · rfl
    · exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u44,step44,H48⟩ := branch (s := s44) H44 (by decide) (by decide) (br 30 31 40 .BNE) (by decide) (decode44 _ H44.board)
    (retireBne _ s44 H44.agree H44.board 30 31 40 (by decide) (H44.even (by decide) (by decide))) rfl
    _ cpu44 rfl
  let s48 := {s44 with pc := pcAt e (if ¬((u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16)) then 84 else 48)}
  change Ready e (if ¬((u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16)) then 84 else 48) u44 s48 at H48
  unfold scanTest0
  by_cases accept : (u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16)
  · rw [ite_eq_right (fun no => no accept)] at H48
    simp only [accept,true_and, ite_true] at ok ⊢
    have rest := inspect1 ha he i n v tail lt reject H48 mem
        (by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, putSelf, putOther, regPC, base] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, putSelf, putOther, regPC, stride] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, putSelf, putOther, regPC, row] <;> rfl) ok
    exact step24.pre (step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (rest))))))

  · rw [ite_eq_left accept] at H48
    simp only [accept,false_and, ite_false] at ok ⊢
    have rest := reject H48 mem
        (by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, putSelf, putOther, regPC, base] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, putSelf, putOther, regPC, cnt] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, putSelf, putOther, regPC, ix] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, putSelf, putOther, regPC, left] <;> rfl)
        (by simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, putSelf, putOther, regPC, stride] <;> rfl) ok
    exact step24.pre (step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (rest))))))

private theorem advance (ha : admitted e m a) (he : Entry m a) (i n : Nat) (lt : i < a.count) (bound : n+1 ≤ a.count)
    (next : ∀ j, n = j+1 → Chain e m a ((i+1)%a.count) j)
    {s84 : CPU} (H84 : Ready e 84 u s84) (mem : s84.mem = m) (base : s84.reg 10 = addr a.table)
    (cnt : s84.reg 5 = addr a.count) (ix : s84.reg 6 = addr i)
    (left : s84.reg 7 = addr (n+1)) (stride : s84.reg 28 = 240)
    (ok : search m a ((i+1)%a.count) n = ref m a) :
    Runs e m a u s84 (scanAdvance e a i n (scan e m a ((i+1)%a.count) n)) := by
  have cap := countBound he
  have small : (addr n).toNat = n := Nat.mod_eq_of_lt (by omega)
  obtain ⟨u84,step84,H88⟩ := setReg (s := s84) H84 (by decide) (by decide) (addi 7 7 4095)
    (by decide) (decode84 _ H84.board) (retireAddi _ _ H84.agree H84.board _ _ _) rfl
    7 (addr n) (by decide) (by
      change cpuPut (cpuAdvance s84 4) 7 (s84.reg 7 + (-1#64)) = _
      rw [left,show addr (n+1) = addr n + 1#64 from BitVec.ofNat_add ..]
      exact congrArg (cpuPut (cpuAdvance s84 4) 7) (show addr n + 1#64 + (-1#64) = addr n by bv_omega))
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 7 (addr n)
  have flag88 : s88.reg 7 = s88.reg 0 ↔ n = 0 := by
    change s88.reg 7 = 0#64 ↔ _
    rw [show s88.reg 7 = addr n from putSelf _ _ _ _ (by decide),← BitVec.toNat_inj,small];rfl
  have taken88 : s88.pc + (20#13).signExtend 64 = pcAt e 108 := by
    rw [H88.pc,pcAt,BitVec.add_assoc];rfl
  have cpu88 : cpuStep s88 (br 7 0 20 .BEQ) = {s88 with pc := pcAt e (if n = 0 then 108 else 92)} := by
    change (if decide (s88.reg 7 = s88.reg 0) then {s88 with pc := s88.pc + (20#13).signExtend 64} else cpuAdvance s88 4) = _
    simp only [decide_eq_true_eq,flag88,taken88]
    split
    · rfl
    · exact congrArg (fun p => {s88 with pc := p}) (advanceAt (s := s88) H88.pc 4)
  obtain ⟨u88,step88,H92⟩ := branch (s := s88) H88 (by decide) (by decide) (br 7 0 20 .BEQ) (by decide) (decode88 _ H88.board)
    (retireBeq _ s88 H88.agree H88.board 7 0 20 (by decide) (H88.even (by decide) (by decide))) rfl
    _ cpu88 rfl
  let s92 := {s88 with pc := pcAt e (if n = 0 then 108 else 92)}
  change Ready e (if n = 0 then 108 else 92) u88 s92 at H92
  unfold scanAdvance
  by_cases hn : n = 0
  · rw [ite_eq_left hn] at H92 ⊢
    rw [hn,empty] at ok
    exact step84.pre (step88.pre (miss ha he H92 mem ok))
  rw [ite_eq_right hn] at H92 ⊢
  have go : ∀ {u : SailMachine} {t : CPU}, Ready e 24 u t → t.mem = m →
      t.reg 10 = addr a.table → t.reg 5 = addr a.count → t.reg 6 = addr ((i+1)%a.count) →
      t.reg 7 = addr n → t.reg 28 = 240 → Runs e m a u t (scan e m a ((i+1)%a.count) n) := by
    cases n with
    | zero => contradiction
    | succ j => exact fun h mem hb hc hi hl hs => next j rfl h mem hb hc hi hl hs ok
  obtain ⟨u92,step92,H96⟩ := setReg (s := s92) H92 (by decide) (by decide) (addi 6 6 1)
    (by decide) (decode92 _ H92.board) (retireAddi _ _ H92.agree H92.board _ _ _) rfl
    6 (addr (i+1)) (by decide) (by
      change cpuPut (cpuAdvance s92 4) 6 (s92.reg 6 + addr 1) = _
      simp (config := {decide := true}) only [s92, s88, putSelf, putOther, regPC, ix, ← BitVec.ofNat_add])
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 6 (addr (i+1))
  have flag96 : (s96.reg 6).toNat < (s96.reg 5).toNat ↔ i+1 < a.count := by
    simp (config := {decide := true}) only [s96, s92, s88, putSelf, putOther, regPC, cnt, show (addr (i+1)).toNat = i+1 from Nat.mod_eq_of_lt (by omega), show (addr a.count).toNat = a.count from Nat.mod_eq_of_lt cap]
  have taken96 : s96.pc + (8120#13).signExtend 64 = pcAt e 24 := by
    rw [H96.pc,pcAt,BitVec.add_assoc];rfl
  have cpu96 : cpuStep s96 (br 6 5 8120 .BLTU) = {s96 with pc := pcAt e (if i+1 < a.count then 24 else 100)} := by
    change (if decide ((s96.reg 6).toNat < (s96.reg 5).toNat) then {s96 with pc := s96.pc + (8120#13).signExtend 64} else cpuAdvance s96 4) = _
    simp only [decide_eq_true_eq,flag96,taken96]
    split
    · rfl
    · exact congrArg (fun p => {s96 with pc := p}) (advanceAt (s := s96) H96.pc 4)
  obtain ⟨u96,step96,H100⟩ := branch (s := s96) H96 (by decide) (by decide) (br 6 5 8120 .BLTU) (by decide) (decode96 _ H96.board)
    (retireBltu _ s96 H96.agree H96.board 6 5 8120 (by
      apply access0_of_mod2
      change (s96.pc + (8120#13).signExtend 64).toNat % 2 = 0
      rw [taken96,pcAt,pcNat H96.code (by decide)]
      have := H96.code.aligned
      omega)) rfl
    _ cpu96 rfl
  let s100 := {s96 with pc := pcAt e (if i+1 < a.count then 24 else 100)}
  change Ready e (if i+1 < a.count then 24 else 100) u96 s100 at H100
  by_cases yes : i+1 < a.count
  · rw [ite_eq_left yes] at H100 ⊢
    have rest := go H100 mem
      (by simp (config := {decide := true}) only [s100, s96, s92, s88, putSelf, putOther, regPC, base] <;> rfl)
      (by simp (config := {decide := true}) only [s100, s96, s92, s88, putSelf, putOther, regPC, cnt] <;> rfl)
      (by simp (config := {decide := true}) only [s100, s96, s92, s88, putSelf, putOther, regPC, Nat.mod_eq_of_lt yes] <;> rfl)
      (by simp (config := {decide := true}) only [s100, s96, s92, s88, putSelf, putOther, regPC, left] <;> rfl)
      (by simp (config := {decide := true}) only [s100, s96, s92, s88, putSelf, putOther, regPC, stride] <;> rfl)
    exact step84.pre (step88.pre (step92.pre (step96.pre (rest))))

  rw [ite_eq_right yes] at H100 ⊢
  have wrap : (i+1)%a.count = 0 := by rw [show i+1 = a.count by omega,Nat.mod_self]
  obtain ⟨u100,step100,H104⟩ := setReg (s := s100) H100 (by decide) (by decide) (addi 6 0 0)
    (by decide) (decode100 _ H100.board) (retireAddi _ _ H100.agree H100.board _ _ _) rfl
    6 (addr 0) (by decide) rfl
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 6 (addr 0)
  have flag104 : s104.reg 0 = s104.reg 0 ↔ True := by
    simp
  have taken104 : s104.pc + (8112#13).signExtend 64 = pcAt e 24 := by
    rw [H104.pc,pcAt,BitVec.add_assoc];rfl
  have cpu104 : cpuStep s104 (br 0 0 8112 .BEQ) = {s104 with pc := pcAt e (if True then 24 else 108)} := by
    change (if decide (s104.reg 0 = s104.reg 0) then {s104 with pc := s104.pc + (8112#13).signExtend 64} else cpuAdvance s104 4) = _
    simp only [decide_eq_true_eq,flag104,taken104]
    split
    · rfl
    · exact congrArg (fun p => {s104 with pc := p}) (advanceAt (s := s104) H104.pc 4)
  obtain ⟨u104,step104,H108⟩ := branch (s := s104) H104 (by decide) (by decide) (br 0 0 8112 .BEQ) (by decide) (decode104 _ H104.board)
    (retireBeq _ s104 H104.agree H104.board 0 0 8112 (by decide) (H104.even (by decide) (by decide))) rfl
    _ cpu104 rfl
  let s108 := {s104 with pc := pcAt e (if True then 24 else 108)}
  change Ready e (if True then 24 else 108) u104 s108 at H108
  rw [ite_true] at H108
  have rest := go H108 mem
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putSelf, putOther, regPC, base] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putSelf, putOther, regPC, cnt] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putSelf, putOther, regPC, wrap] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putSelf, putOther, regPC, left] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putSelf, putOther, regPC, stride] <;> rfl)
  exact step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (step104.pre (rest))))))

private theorem loop (ha : admitted e m a) (he : Entry m a) (n i : Nat) (lt : i < a.count)
    (bound : n+1 ≤ a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro u s h mem hb hc hi hl hs ok
    rw [more] at ok
    rw [scan]
    exact inspect0 ha he i 0 _ _ lt (advance ha he i 0 lt bound (by intro j h;omega)) h mem hb hc hi hl hs ok
  | succ k ih =>
    intro u s h mem hb hc hi hl hs ok
    rw [more] at ok
    rw [scan]
    refine inspect0 ha he i (k+1) _ _ lt ?_ h mem hb hc hi hl hs ok
    intro u' t ht
    refine advance ha he i _ lt bound ?_ ht
    intro j hj
    cases hj
    exact ih _ (Nat.mod_lt _ (by omega)) (by omega)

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
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem := funext h.memory
  have base : s0.reg 10 = addr a.table := h.argRegs 0 (by simp [argsList])
  have small : (addr a.count).toNat = a.count := Nat.mod_eq_of_lt (countBound he)
  obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by decide) 11 a.query 48
    ((H0.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
    mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 5 0
    (by decide) (by decide) (by decide) (by decide) (decode0 _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr (u64At m (a.query+0)))
  have cnt : s4.reg 5 = addr a.count := by
    rw [show s4.reg 5 = addr (u64At m (a.query+0)) from putSelf _ _ _ _ (by decide),Nat.add_zero,he.countEq]
  have flag4 : s4.reg 5 = s4.reg 0 ↔ a.count = 0 := by
    change s4.reg 5 = 0#64 ↔ _
    rw [cnt,← BitVec.toNat_inj,small];rfl
  have taken4 : s4.pc + (104#13).signExtend 64 = pcAt e 108 := by
    rw [H4.pc,pcAt,BitVec.add_assoc];rfl
  have cpu4 : cpuStep s4 (br 5 0 104 .BEQ) = {s4 with pc := pcAt e (if a.count = 0 then 108 else 8)} := by
    change (if decide (s4.reg 5 = s4.reg 0) then {s4 with pc := s4.pc + (104#13).signExtend 64} else cpuAdvance s4 4) = _
    simp only [decide_eq_true_eq,flag4,taken4]
    split
    · rfl
    · exact congrArg (fun p => {s4 with pc := p}) (advanceAt (s := s4) H4.pc 4)
  obtain ⟨u4,step4,H8⟩ := branch (s := s4) H4 (by decide) (by decide) (br 5 0 104 .BEQ) (by decide) (decode4 _ H4.board)
    (retireBeq _ s4 H4.agree H4.board 5 0 104 (by decide) (H4.even (by decide) (by decide))) rfl
    _ cpu4 rfl
  let s8 := {s4 with pc := pcAt e (if a.count = 0 then 108 else 8)}
  change Ready e (if a.count = 0 then 108 else 8) u4 s8 at H8
  have run : Runs e m a e.sail e.cpu (footprint e m a) := by
    unfold footprint
    by_cases hn : a.count = 0
    · rw [ite_eq_left hn] at H8 ⊢
      exact step0.pre (step4.pre (miss ha he H8 mem (by rw [ref_eq,hn,empty])))
    rw [ite_eq_right hn] at H8 ⊢
    obtain ⟨u8,step8,H12⟩ := read (s := s8) ha H8 (by decide) (by decide) 11 a.query 48
      ((H8.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList])))
      mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ h => Or.inr h) 6 8
      (by decide) (by decide) (by decide) (by decide) (decode8 _ H8.board)
    let s12 := cpuPut (cpuAdvance s8 4) 6 (addr (u64At m (a.query+8)))
    have count : s12.reg 5 = addr a.count := by simp (config := {decide := true}) only [s12, s8, putSelf, putOther, regPC, cnt]
    have nz : s12.reg 5 ≠ 0#64 := by
      rw [count,ne_eq,← BitVec.toNat_inj,small]
      exact hn
    obtain ⟨u12,step12,H16⟩ := setReg (s := s12) H12 (by decide) (by decide) (remInst)
      (by decide) (decode12 _ H12.board) (retireRem _ _ H12.agree H12.board nz) rfl
      6 (addr (start m a)) (by decide) (by
        change cpuPut (cpuAdvance s12 4) 6 (addr ((s12.reg 6).toNat % (s12.reg 5).toNat)) = _
        rw [count,small,show s12.reg 6 = addr (u64At m (a.query+8)) from putSelf _ _ _ _ (by decide),Lantern.Reference.NodeNextPeer.word]
        rfl)
      (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
    let s16 := cpuPut (cpuAdvance s12 4) 6 (addr (start m a))
    obtain ⟨u16,step16,H20⟩ := setReg (s := s16) H16 (by decide) (by decide) (addi 7 5 0)
      (by decide) (decode16 _ H16.board) (retireAddi _ _ H16.agree H16.board _ _ _) rfl
      7 (addr a.count) (by decide) (by
        change cpuPut (cpuAdvance s16 4) 7 (s16.reg 5 + 0#64) = _
        simp (config := {decide := true}) only [s16, putSelf, putOther, regPC, count, BitVec.add_zero] <;> rfl)
      (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
    let s20 := cpuPut (cpuAdvance s16 4) 7 (addr a.count)
    obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (addi 28 0 240)
      (by decide) (decode20 _ H20.board) (retireAddi _ _ H20.agree H20.board _ _ _) rfl
      28 (240) (by decide) rfl
      (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
    let s24 := cpuPut (cpuAdvance s20 4) 28 (240)
    obtain ⟨j,hj⟩ : ∃ j, a.count = j+1 := ⟨a.count-1,by omega⟩
    rw [hj]
    have rest := loop ha he j (start m a) (Nat.mod_lt _ (by omega)) (by omega) H24 mem
      (by simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, base])
      (by simp (config := {decide := true}) only [s24, s20, s16, s12, s8, putSelf, putOther, regPC, cnt])
      (by simp (config := {decide := true}) only [s24, s20, s16, s12, s8, putSelf, putOther, regPC])
      (by simp (config := {decide := true}) only [s24, s20, s16, s12, s8, putSelf, putOther, regPC, ← hj])
      (by simp (config := {decide := true}) only [s24, s20, s16, s12, s8, putSelf, putOther, regPC])
      (by rw [ref_eq,hj])
    exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (rest))))))

  obtain ⟨f,hw,ret,sys,w,frame⟩ := run
  exact ⟨⟨f,hw,⟨ret,sys⟩,w,frame⟩⟩

end Lantern.Proofs.RISCV64.NodeNextPeer
