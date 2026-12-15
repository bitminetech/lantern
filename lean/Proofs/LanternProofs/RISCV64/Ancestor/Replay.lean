import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.Ancestor.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.Ancestor

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.Ancestor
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 := by decide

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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 76) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 76)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 76)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 11 ∨ dst = 12 ∨ dst = 30 ∨ dst = 31)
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
    (even : k%2 = 0) (lim : k+4 ≤ 76)
    (base : Reg) (p n off : Nat) (mem : s.mem = m)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 11 ∨ rd = 12 ∨ rd = 30 ∨ rd = 31)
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
    (even : k%2 = 0) (lim : k+4 ≤ 76)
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
    (evenK : k%2 = 0) (lim : k+2 ≤ 76) (room : k+4 ≤ 76 ∨ k%4 = 2)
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 76)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



set_option maxHeartbeats 210000
private theorem finish (ha : admitted e m a) (h : Ready e p 72 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 72,quiet e 74] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 72 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode72 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 74 v b := by
    refine ⟨advanceAt (s := s) (i := 72) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5)
  have frag : Fragment e u s v b (quiet e 72) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode74 _ _ bd))


private theorem closeWide (ha : admitted e m a) (h : Ready e p k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+4 ≤ 76)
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


def finishLog (e : Env) (a : Args) :=
  [writeLog e 64 a.out,writeLog e 68 (a.out+8),quiet e 72,quiet e 74]

private theorem commit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.shape 64 u s) (mem : s.mem = m) (i p : Nat)
    (index : s.reg 11 = addr i) (payload : s.reg 7 = addr p) (hit : ref m a = some (i,p)) :
    Runs e m a u s (finishLog e a) := by
  have ptr : s.reg 13 = addr a.out :=
    (h.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList]))
  have valid := validAnswer he _ _ _ he.current he.valid hit
  have fit := he.outFits
  have al := he.outAligned
  have ram := ha.2.2.2.2.2
  unfold Fits at fit
  obtain ⟨v,st64,B,w⟩ := write ha h (by decide) (by decide) 11 13 0 a.out i
    ((BitVec.add_zero _).trans ptr) index (by unfold Fits;omega) al
    (by simpa only [BitVec.add_zero] using ram.offset (by decide : 0+8 ≤ 16)) (Nat.lt_trans valid.1 (sizeBound he))
    (by unfold Within Writable;intro q h;unfold Within;omega)
    (by cases a.shape <;> decide) (decode64 _ _ h.board)
  have ptr8 : s.reg 13 + 8#64 = addr (a.out+8) := by rw [ptr];exact (BitVec.ofNat_add ..).symm
  obtain ⟨t,st68,C,z⟩ := write ha B (by decide) (by decide) 7 13 8 (a.out+8) p
    ptr8 payload (by unfold Fits;omega) (by omega)
    (by rw [show addr (a.out+8) = addr a.out + addr 8 from BitVec.ofNat_add ..];exact ram.offset (by decide : 8+8 ≤ 16)) (by omega)
    (by unfold Within Writable;intro q h;unfold Within;omega)
    (by cases a.shape <;> decide) (decode68 _ _ B.board)
  have transport {p n f} (w : Write s.mem p n f) : Write m p n f := mem ▸ w
  exact st64.pre (st68.pre (finish ha C (postHit he hit (transport w) z)))

private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl

def missLog (e : Env) := [quiet e 56, quiet e 60]

def walkLogRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 48 (row a i+80) :: quiet e 52 :: (if parent m a i = missing then missLog e else tail)

def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | fuel+1, i => quiet e 28 :: quiet e 32 :: readLog e 36 (row a i+64) ::
      quiet e 40 :: (if height m a i ≤ target m a then finishLog e a
      else (if a.shape.gloas then readLog e 44 (row a i+256) else quiet e 44) :: walkLogRest e m a i (walkLog e m a fuel (parent m a i)))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.store+264) :: quiet e 4 :: readLog e 8 (a.node+8) ::
      readLog e 12 (a.node) :: readLog e 16 (a.slot) :: quiet e 20 ::
      quiet e 24 :: walkLog e m a a.size (index m a)


private theorem readNat (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem parentEq (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    addr (parent m a i) = -1#64 ↔ parent m a i = missing := by
  rw [← BitVec.toNat_inj,parent,readNat]
  rfl

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (fuel i p : Nat) :=
  ∀ {u : SailMachine} {s : CPU}, Ready e a.shape 28 u s → s.mem = m →
    s.reg 11 = addr i → s.reg 7 = addr p → s.reg 12 = addr (target m a) →
    s.reg 16 = addr (a.store+start) → s.reg 14 = addr a.shape.bytes → s.reg 5 = -1#64 →
    Runs e m a u s (walkLog e m a fuel i)

private theorem descend (ha : admitted e m a) (he : Entry m a) (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i) (inherited m a i))
    (bad : parent m a i = missing → ref m a = none)
    {s48 : CPU} (H48 : Ready e a.shape 48 u s48) (mem : s48.mem = m) (ptr : s48.reg 15 = addr (row a i))
    (slot : s48.reg 12 = addr (target m a)) (base : s48.reg 16 = addr (a.store+start))
    (strideReg : s48.reg 14 = addr a.shape.bytes) (sentinel : s48.reg 5 = -1#64)
    (status : s48.reg 7 = addr (inherited m a i)) :
    Runs e m a u s48 (walkLogRest e m a i (walkLog e m a fuel (parent m a i))) := by
  have fit := bounds he live
  unfold walkLogRest
  obtain ⟨u48,step48,H52⟩ := read (s := s48) ha H48 (by decide) (by decide)
    15 a.store a.extent (offset a i+80) mem he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    11 (by omega) 80 (by
      rw [ptr,← Nat.add_assoc];exact (show addr (row a i) + addr 80 = addr (row a i + 80) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode48 _ _ H48.board)
  let s52 := cpuPut (cpuAdvance s48 4) 11 (addr (u64At m (a.store+(offset a i+80))))
  have val : s52.reg 11 = addr (parent m a i) := by
    simp only [s52,putSelf _ _ _ _ (by decide : (11 : Reg) ≠ 0),parent,row,Nat.add_assoc]
  have far : s52.reg 5 = -1#64 := by simp (config := {decide := true}) only [s52, putSelf, putOther, regPC, sentinel]
  have flag52 : s52.reg 11 ≠ s52.reg 5 ↔ parent m a i ≠ missing := by
    rw [val,far];simp only [ne_eq,parentEq]
  have taken52 : s52.pc + (8168#13).signExtend 64 = pcAt e 28 := by
    rw [H52.pc,pcAt,BitVec.add_assoc];rfl
  have cpu52 : cpuStep s52 (br 11 5 8168 .BNE) = {s52 with pc := pcAt e (if parent m a i ≠ missing then 28 else 56)} := by
    change (if decide (s52.reg 11 ≠ s52.reg 5) then {s52 with pc := s52.pc + (8168#13).signExtend 64} else cpuAdvance s52 4) = _
    simp only [decide_eq_true_eq,flag52,taken52]
    split
    · rfl
    · exact congrArg (fun p => {s52 with pc := p}) (advanceAt (s := s52) H52.pc 4)
  obtain ⟨u52,step52,H56⟩ := branch (s := s52) H52 (by decide) (by decide) (br 11 5 8168 .BNE) (by cases a.shape <;> decide) (decode52 _ _ H52.board)
    (retireBne _ s52 H52.agree H52.board 11 5 8168 (by decide) (H52.even (by decide) (by decide))) rfl
    _ cpu52 rfl
  generalize pcAt e (if parent m a i ≠ missing then 28 else 56) = pc52 at step52 H56
  let s56 := {s52 with pc := pc52}
  change Ready e a.shape (if parent m a i ≠ missing then 28 else 56) u52 s56 at H56
  by_cases lost : parent m a i = missing
  case neg =>
    rw [ite_eq_left lost] at H56
    simp only [ite_eq_right lost]
    have rest := go lost H56 mem
      (by simp (config := {decide := true}) only [s56, s52, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s56, s52, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s56, s52, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s56, s52, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s56, s52, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s56, s52, putSelf, putOther, regPC, slot, base, strideReg, sentinel, status, parent, row, Nat.add_assoc] <;> rfl)
    exact step48.pre (step52.pre (rest))

  rw [ite_eq_right (fun h => h lost)] at H56
  simp only [ite_eq_left lost]
  obtain ⟨u56,step56,H60⟩ := setReg (s := s56) H56 (by decide) (by decide) (addi 10 0 33)
    (by cases a.shape <;> decide) (decode56 _ _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
    10 (33#64) (by decide) rfl
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 10 (33#64)
  have rest := closeWide ha H60 (by
    rw [show s60.reg 10 = 33#64 from putSelf _ _ _ _ (by decide),show s60.mem = m from mem]
    exact postMiss he (bad lost)) (by decide) (by decide) (by cases a.shape <;> decide) (decode60 _ _ H60.board)
  exact step48.pre (step52.pre (step56.pre (rest)))

private theorem inheritStep (ha : admitted e m a) (he : Entry m a) (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i) (inherited m a i))
    (bad : parent m a i = missing → ref m a = none)
    {s44 : CPU} (H44 : Ready e a.shape 44 u s44) (mem : s44.mem = m) (ptr : s44.reg 15 = addr (row a i))
    (slot : s44.reg 12 = addr (target m a)) (base : s44.reg 16 = addr (a.store+start))
    (strideReg : s44.reg 14 = addr a.shape.bytes) (sentinel : s44.reg 5 = -1#64)
    : Runs e m a u s44 ((if a.shape.gloas then readLog e 44 (row a i+256) else quiet e 44) ::
      walkLogRest e m a i (walkLog e m a fuel (parent m a i))) := by
  have fit := bounds he live
  by_cases hg : a.shape.gloas = true
  case pos =>
    rw [ite_eq_left hg]
    obtain ⟨u44,step44,H48⟩ := read (s := s44) ha H44 (by decide) (by decide)
      15 a.store a.extent (offset a i+256) mem he.storeFit
      (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
      7 (by omega) 256 (by
        rw [ptr,← Nat.add_assoc];exact (show addr (row a i) + addr 256 = addr (row a i + 256) from (BitVec.ofNat_add ..).symm))
      (by decide) (by cases a.shape <;> decide) (by simpa only [inheritOp,hg,ite_true] using decode44 a.shape _ H44.board)
    let s48 := cpuPut (cpuAdvance s44 4) 7 (addr (u64At m (a.store+(offset a i+256))))
    rw [row,Nat.add_assoc]
    exact step44.pre (descend ha he fuel i live go bad H48 mem
        (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl)
        (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl)
        (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl)
        (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl)
        (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl)
        (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl))

  rw [ite_eq_right hg]
  obtain ⟨u44,step44,H48⟩ := setReg (s := s44) H44 (by decide) (by decide) (addi 7 0 2)
    (by cases a.shape <;> decide) (by simpa only [inheritOp,ite_eq_right hg] using decode44 a.shape _ H44.board) (retireAddi _ _ H44.agree H44.board _ _ _) rfl
    7 (2#64) (by decide) rfl
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 7 (2#64)
  exact step44.pre (descend ha he fuel i live go bad H48 mem
      (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl)
      (by simp (config := {decide := true}) only [s48, putSelf, putOther, regPC, ptr, slot, base, strideReg, sentinel, inherited, ← shapeFork, hg, row, Nat.add_assoc] <;> rfl))

private theorem inspect (ha : admitted e m a) (he : Entry m a) (fuel i p : Nat) (live : i < a.size)
    (correct : ref m a = walk m a (fuel+1) i p)
    (go : ¬ height m a i ≤ target m a → parent m a i ≠ missing →
      Chain e m a fuel (parent m a i) (inherited m a i)) : Chain e m a (fuel+1) i p := by
  intro u28 s28 H28 mem idx status slot base strideReg sentinel
  have fit := bounds he live
  rw [walk] at correct
  rw [walkLog]
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (mulInst)
    (by cases a.shape <;> decide) (decode28 _ _ H28.board) (retireMul _ _ H28.agree H28.board) rfl
    15 (addr i * addr a.shape.bytes) (by decide) (by
      change cpuPut (cpuAdvance s28 4) 15 (mult_to_bits_half (l := 64) .Signed .Signed (s28.reg 11) (s28.reg 14) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,idx,strideReg])
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 15 (addr i * addr a.shape.bytes)
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (alu 15 16 15 .ADD)
    (by cases a.shape <;> decide) (decode32 _ _ H32.board) (retireAdd _ _ H32.agree H32.board _ _ _) rfl
    15 (addr (row a i)) (by decide) (by
      change cpuPut _ 15 (s32.reg 16 + s32.reg 15) = _
      simp (config := {decide := true}) only [s32,putSelf,putOther,base,rowAddr])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 15 (addr (row a i))
  have ptr : s36.reg 15 = addr (row a i) := putSelf _ _ _ _ (by decide)
  obtain ⟨u36,step36,H40⟩ := read (s := s36) ha H36 (by decide) (by decide)
    15 a.store a.extent (offset a i+64) mem he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    6 (by omega) 64 (by
      rw [ptr,← Nat.add_assoc];exact (show addr (row a i) + addr 64 = addr (row a i + 64) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode36 _ _ H36.board)
  let s40 := cpuPut (cpuAdvance s36 4) 6 (addr (u64At m (a.store+(offset a i+64))))
  have val : s40.reg 6 = addr (height m a i) := by
    simp only [s40,putSelf _ _ _ _ (by decide : (6 : Reg) ≠ 0),height,row,Nat.add_assoc]
  have sl : s40.reg 12 = addr (target m a) := by simp (config := {decide := true}) only [s40, s36, s32, putSelf, putOther, regPC, slot]
  have flag40 : (s40.reg 6).toNat ≤ (s40.reg 12).toNat ↔ height m a i ≤ target m a := by
    rw [val,sl,height,target,readNat,readNat]
  have taken40 : s40.pc + (24#13).signExtend 64 = pcAt e 64 := by
    rw [H40.pc,pcAt,BitVec.add_assoc];rfl
  have cpu40 : cpuStep s40 (br 12 6 24 .BGEU) = {s40 with pc := pcAt e (if height m a i ≤ target m a then 64 else 44)} := by
    change (if decide ((s40.reg 6).toNat ≤ (s40.reg 12).toNat) then {s40 with pc := s40.pc + (24#13).signExtend 64} else cpuAdvance s40 4) = _
    simp only [decide_eq_true_eq,flag40,taken40]
    split
    · rfl
    · exact congrArg (fun p => {s40 with pc := p}) (advanceAt (s := s40) H40.pc 4)
  obtain ⟨u40,step40,H44⟩ := branch (s := s40) H40 (by decide) (by decide) (br 12 6 24 .BGEU) (by cases a.shape <;> decide) (decode40 _ _ H40.board)
    (retireBgeu _ s40 H40.agree H40.board 12 6 24 (by decide) (H40.even (by decide) (by decide))) rfl
    _ cpu40 rfl
  generalize pcAt e (if height m a i ≤ target m a then 64 else 44) = pc40 at step40 H44
  let s44 := {s40 with pc := pc40}
  change Ready e a.shape (if height m a i ≤ target m a then 64 else 44) u40 s44 at H44
  by_cases stop : height m a i ≤ target m a
  case pos =>
    rw [ite_eq_left stop] at H44
    simp only [ite_eq_left stop] at correct ⊢
    have rest := commit ha he H44 mem i p
      (by simp (config := {decide := true}) only [s44, s40, s36, s32, putSelf, putOther, regPC, idx]) (by simp (config := {decide := true}) only [s44, s40, s36, s32, putSelf, putOther, regPC, status]) correct
    rw [row,Nat.add_assoc]
    exact step28.pre (step32.pre (step36.pre (step40.pre (rest))))

  rw [ite_eq_right stop] at H44
  simp only [ite_eq_right stop] at correct ⊢
  have rest := inheritStep ha he fuel i live (go stop) (fun h => by rw [correct,ite_eq_left h]) H44 mem
      (by simp (config := {decide := true}) only [s44, s40, s36, s32, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s44, s40, s36, s32, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s44, s40, s36, s32, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s44, s40, s36, s32, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
      (by simp (config := {decide := true}) only [s44, s40, s36, s32, putSelf, putOther, regPC, slot, base, strideReg, sentinel])
  rw [row,Nat.add_assoc]
  exact step28.pre (step32.pre (step36.pre (step40.pre (rest))))

private theorem loop (ha : admitted e m a) (he : Entry m a) (fuel i p : Nat) (live : i < a.size) (enough : i < fuel)
    (correct : ref m a = walk m a fuel i p) :
    Chain e m a fuel i p := by
  induction fuel generalizing i p with
  | zero => omega
  | succ fuel ih =>
    apply inspect ha he fuel i p live correct
    intro stop present
    have lt := (he.order i live).resolve_left present
    intro u s h
    exact ih (parent m a i) (inherited m a i) (by omega) (by omega)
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
    10 a.store a.extent 264 mem he.storeFit
    (by have := he.storeAligned;omega) ha.2.2.1 (fun _ h => Or.inl h)
    16 (by omega) 264 (by
      rw [arg0];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 16 (addr (u64At m (a.store+264)))
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by decide) (alu 16 10 16 .ADD)
    (by cases a.shape <;> decide) (decode4 _ _ H4.board) (retireAdd _ _ H4.agree H4.board _ _ _) rfl
    16 (addr (a.store + start)) (by decide) (by
      change cpuPut _ 16 (s4.reg 10 + s4.reg 16) = _
      simp (config := {decide := true}) only [s4,putSelf,putOther,arg0,he.blocks,BitVec.ofNat_add])
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 16 (addr (a.store + start))
  obtain ⟨u8,step8,H12⟩ := read (s := s8) ha H8 (by decide) (by decide)
    11 a.node 16 8 mem he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    7 (by omega) 8 (by
      simp (config := {decide := true}) only [s8, s4, putSelf, putOther, regPC, arg1]
      exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.shape <;> decide) (decode8 _ _ H8.board)
  let s12 := cpuPut (cpuAdvance s8 4) 7 (addr (u64At m (a.node+8)))
  obtain ⟨u12,step12,H16⟩ := read (s := s12) ha H12 (by decide) (by decide)
    11 a.node 16 0 mem he.nodeFit
    (by have := he.nodeAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
    11 (by omega) 0 (by
      simp (config := {decide := true}) only [s12, s8, s4, putSelf, putOther, regPC, arg1]
      exact BitVec.add_zero _)
    (by decide) (by cases a.shape <;> decide) (decode12 _ _ H12.board)
  let s16 := cpuPut (cpuAdvance s12 4) 11 (addr (u64At m (a.node+0)))
  obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by decide)
    12 a.slot 8 0 mem he.slotFit
    (by have := he.slotAligned;omega) ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr h))
    12 (by omega) 0 (by
      simp (config := {decide := true}) only [s16, s12, s8, s4, putSelf, putOther, regPC, arg2]
      exact BitVec.add_zero _)
    (by decide) (by cases a.shape <;> decide) (decode16 _ _ H16.board)
  let s20 := cpuPut (cpuAdvance s16 4) 12 (addr (u64At m (a.slot+0)))
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (addi 14 0 (BitVec.ofNat 12 a.shape.bytes))
    (by cases a.shape <;> decide) (decode20 _ _ H20.board) (retireAddi _ _ H20.agree H20.board _ _ _) rfl
    14 (addr a.shape.bytes) (by decide) (by
      change cpuPut _ 14 (s20.reg 0 + _) = _
      rw [show s20.reg 0 = 0#64 from rfl,BitVec.zero_add]
      cases a.shape <;> rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 14 (addr a.shape.bytes)
  obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by decide) (addi 5 0 4095)
    (by cases a.shape <;> decide) (decode24 _ _ H24.board) (retireAddi _ _ H24.agree H24.board _ _ _) rfl
    5 (-1#64) (by decide) (by
      change cpuPut _ 5 (s24.reg 0 + _) = _
      rw [show s24.reg 0 = 0#64 from rfl,BitVec.zero_add]
      rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 5 (-1#64)
  have rest := loop ha he a.size _ _ he.current he.current rfl H28 mem
      (by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, target, payload, index] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, target, payload, index] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, target, payload, index] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, target, payload, index] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, target, payload, index] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putSelf, putOther, regPC, target, payload, index] <;> rfl)
  have whole := step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (rest)))))))

  obtain ⟨out,walk,ret,sys,ok⟩ := whole
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.Ancestor
