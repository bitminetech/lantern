import LanternProofs.RISCV64.lantern_get_ptc.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_ptc

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetPtc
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n off : Nat) (mem : ∀ q, Readable a q → s.mem q = m q)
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
    rw [ptr, read64Mem_eq_ofNat_u64At s.mem _ fit]
    apply congrArg addr
    apply AllZero.readLE_agree
    intro i hi
    apply mem
    have r : Readable a (addr (p+off) + addr i) := read _ (addr_within_sub hf ok hi)
    simpa only [← BitVec.ofNat_add] using r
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 17) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 140) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 140)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 140)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 11 ∨ dst = 12 ∨ dst = 13 ∨ dst = 17)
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
    (even : k%2 = 0) (lim : k+4 ≤ 140)
    (base : Reg) (p n off : Nat) (mem : ∀ q, Readable a q → s.mem q = m q)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 11 ∨ rd = 12 ∨ rd = 13 ∨ rd = 17)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.preset (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off mem hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 140)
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


private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 140)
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
    (evenK : k%2 = 0) (lim : k+4 ≤ 140)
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



def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) : Nat → List Event
  | 0 => [quiet e 124,quiet e 128]
  | n+1 => readLog e 76 (src m a (j+0)) ::
    readLog e 80 (src m a (j+1)) :: readLog e 84 (src m a (j+2)) :: readLog e 88 (src m a (j+3)) :: writeLog e 92 (dst a (j+0)) ::
    writeLog e 96 (dst a (j+1)) :: writeLog e 100 (dst a (j+2)) :: writeLog e 104 (dst a (j+3)) :: quiet e 108 ::
    quiet e 112 :: quiet e 116 :: quiet e 120 :: loopLog e m a (j+4) n

def missLog (e : Env) := [quiet e 132,quiet e 136]

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 40 :: quiet e 44 ::
    quiet e 48 :: quiet e 52 :: quiet e 56 :: quiet e 60 ::
    quiet e 64 :: quiet e 68 :: quiet e 72 :: loopLog e m a 0 (rounds a.preset)

def deltaLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 24 :: quiet e 28 ::
    quiet e 32 :: quiet e 36 :: if 3 ≤ (delta m a).toNat then missLog e else copyLog e m a

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.slot) :: readLog e 4 (a.state+48) :: readLog e 8 (a.config+112) :: quiet e 12 ::
    quiet e 16 :: quiet e 20 :: if epoch m a < forkEpoch m a then missLog e else deltaLog e m a

private theorem finish71 (ha : admitted e m a)
    (s132 : CPU) (H132 : Ready e a.preset 132 u s132)
    (ok : Post m a 71 s132.mem) : Runs e m a u s132 [quiet e 132,quiet e 136] := by
  obtain ⟨u132,step132,H136⟩ := setReg (s := s132) H132 (by decide) (by decide) (addi 10 0 71)
    (by cases a.preset <;> decide) (decode132 _ _ H132.board) (retireAddi _ _ H132.agree H132.board _ _ _) rfl
    10 (71) (by decide) (rfl)
    (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
  let s136 := cpuPut (cpuAdvance s132 4) 10 (71)
  exact step132.pre (closeWide ha H136 ok
    (by decide) (by decide) (by cases a.preset <;> decide) (decode136 _ _ H136.board))

private theorem finish0 (ha : admitted e m a)
    (s124 : CPU) (H124 : Ready e a.preset 124 u s124)
    (ok : Post m a 0 s124.mem) : Runs e m a u s124 [quiet e 124,quiet e 128] := by
  obtain ⟨u124,step124,H128⟩ := setReg (s := s124) H124 (by decide) (by decide) (addi 10 0 0)
    (by cases a.preset <;> decide) (decode124 _ _ H124.board) (retireAddi _ _ H124.agree H124.board _ _ _) rfl
    10 (0) (by decide) (rfl)
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s128 := cpuPut (cpuAdvance s124 4) 10 (0)
  exact step124.pre (closeWide ha H128 ok
    (by decide) (by decide) (by cases a.preset <;> decide) (decode128 _ _ H128.board))

private theorem addrNext (p i j : Nat) :
    addr (p+8 * i) + addr (8*j) = addr (p+8*(i+j)) := by
  rw [← BitVec.ofNat_add,Nat.mul_add,Nat.add_assoc]

private theorem srcRead (ha : admitted e m a) (he : Entry m a) (hit : available m a)
    (h : Ready e a.preset k u s) (even : k%2 = 0) (lim : k+4 ≤ 140)
    (j i : Nat) (hj : j ≤ count a.preset) (pref : Prefix m a j s.mem)
    (hi : i < count a.preset) (rd : Reg) (imm : BitVec 12)
    (ptr : s.reg 15 + imm.signExtend 64 = addr (src m a i))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd = 11 ∨ rd = 12 ∨ rd = 13 ∨ rd = 17)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (readAt rd 15 imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (item m a i))
    ∃ v, Fragment e u s v dest (readLog e k (src m a i)) ∧ Ready e a.preset (k+4) v dest := by
  have mem : ∀ q, Readable a q → s.mem q = m q := by
    intro q r
    apply pref.frame
    have a1 := he.apartState
    have a2 := he.apartSlot
    have a3 := he.apartConfig
    unfold Readable Within Apart width at *
    omega
  have ok := (insideSrc hit hi).fits he
  have al : src m a i % 8 = 0 := by
    have h1 := he.stateAligned
    have h2 : start a.preset % 8 = 0 := by cases a.preset <;> decide
    unfold src source row width
    rw [Nat.mul_left_comm]
    omega
  have ram : RAMWindow (addr (src m a i)) 8 := by
    have b := srcBounds hit
    have eq : src m a i = a.state + (src m a i - a.state) := by unfold src;omega
    rw [eq,show addr (a.state + (src m a i - a.state)) = addr a.state + addr (src m a i - a.state) from BitVec.ofNat_add ..]
    apply ha.2.2.1.offset
    simp only [src,width] at b ⊢
    omega
  exact read ha h even lim 15 (src m a i) 8 0 mem ok al ram (srcWithin hit hi) rd
    (by decide) imm ptr small wide dec

private theorem predecessor (n : Nat) : addr (n+1) - 1 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel ..

private theorem nz {n : Nat} (h : n < 2^64) : addr n ≠ 0 ↔ n ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,show (0 : Addr).toNat = 0 from rfl]

private theorem dstRAM (ha : admitted e m a) {j : Nat} (h : j < count a.preset) :
    RAMWindow (addr (dst a j)) 8 := by
  rw [show addr (dst a j) = addr a.out + addr (8*j) from BitVec.ofNat_add ..]
  exact ha.2.2.2.2.2.offset (by unfold width;omega)

private theorem keep (s : CPU) (b : Lantern.Reference.Memory) (r : Reg) :
    ({cpuAdvance s 4 with mem := b} : CPU).reg r = s.reg r := rfl

private theorem iterate (ha : admitted e m a) (he : Entry m a) (hit : available m a)
    (n j : Nat) (lim : j + 4*(n+1) = count a.preset)
    (s76 : CPU) (H76 : Ready e a.preset 76 u s76)
    (pref : Prefix m a j s76.mem) (ptr : s76.reg 15 = addr (src m a j))
    (out : s76.reg 13 = addr (dst a j)) (cnt : s76.reg 16 = addr (n+1)) :
    Runs e m a u s76 (loopLog e m a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j u s76 with
  | ind n ih =>
  rw [loopLog]
  have b0 : j+0 < count a.preset := by omega
  have ptr76 : s76.reg 15 = addr (src m a j) := by simp (config := {decide := true}) only [putOther, putSelf, regPC, ptr] <;> rfl
  obtain ⟨u76,step76,H80⟩ := srcRead (s := s76) ha he hit H76 (by decide) (by decide)
    j (j+0) (by omega) pref b0 5 0 (by rw [ptr76];exact addrNext (source m a) j 0)
    (by decide) (by cases a.preset <;> decide) (decode76 _ _ H76.board)
  let s80 := cpuPut (cpuAdvance s76 4) 5 (addr (item m a (j+0)))
  have b1 : j+1 < count a.preset := by omega
  have ptr80 : s80.reg 15 = addr (src m a j) := by simp (config := {decide := true}) only [s80, putOther, putSelf, regPC, ptr] <;> rfl
  obtain ⟨u80,step80,H84⟩ := srcRead (s := s80) ha he hit H80 (by decide) (by decide)
    j (j+1) (by omega) pref b1 6 8 (by rw [ptr80];exact addrNext (source m a) j 1)
    (by decide) (by cases a.preset <;> decide) (decode80 _ _ H80.board)
  let s84 := cpuPut (cpuAdvance s80 4) 6 (addr (item m a (j+1)))
  have b2 : j+2 < count a.preset := by omega
  have ptr84 : s84.reg 15 = addr (src m a j) := by simp (config := {decide := true}) only [s84, s80, putOther, putSelf, regPC, ptr] <;> rfl
  obtain ⟨u84,step84,H88⟩ := srcRead (s := s84) ha he hit H84 (by decide) (by decide)
    j (j+2) (by omega) pref b2 7 16 (by rw [ptr84];exact addrNext (source m a) j 2)
    (by decide) (by cases a.preset <;> decide) (decode84 _ _ H84.board)
  let s88 := cpuPut (cpuAdvance s84 4) 7 (addr (item m a (j+2)))
  have b3 : j+3 < count a.preset := by omega
  have ptr88 : s88.reg 15 = addr (src m a j) := by simp (config := {decide := true}) only [s88, s84, s80, putOther, putSelf, regPC, ptr] <;> rfl
  obtain ⟨u88,step88,H92⟩ := srcRead (s := s88) ha he hit H88 (by decide) (by decide)
    j (j+3) (by omega) pref b3 14 24 (by rw [ptr88];exact addrNext (source m a) j 3)
    (by decide) (by cases a.preset <;> decide) (decode88 _ _ H88.board)
  let s92 := cpuPut (cpuAdvance s88 4) 14 (addr (item m a (j+3)))
  have pref92 : Prefix m a j s92.mem := pref
  have out92 : s92.reg 13 = addr (dst a j) := by simp (config := {decide := true}) only [s92, s88, s84, s80, putOther, putSelf, regPC, keep, out] <;> rfl
  have v92 : s92.reg 5 = addr (item m a (j+0)) := by simp (config := {decide := true}) only [s92, s88, s84, s80, putOther, putSelf, regPC, keep] <;> rfl
  obtain ⟨u92,step92,H96,w92⟩ := write (s := s92) ha H92 (by decide) (by decide)
    5 13 0 (dst a (j+0)) (item m a (j+0))
    (by rw [out92];exact addrNext a.out j 0) v92 (dstFits he b0)
    (by have := he.outAligned;unfold dst;omega) (dstRAM ha b0) (GetPtc.u64At_lt ..)
    (dstWithin b0) (by cases a.preset <;> decide) (decode92 _ _ H92.board)
  let s96 := {cpuAdvance s92 4 with mem := store64Mem s92.mem (addr (dst a (j+0))) (addr (item m a (j+0)))}
  have pref96 : Prefix m a (j+1) s96.mem := pref92.push he b0 w92
  have out96 : s96.reg 13 = addr (dst a j) := by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, out] <;> rfl
  have v96 : s96.reg 6 = addr (item m a (j+1)) := by simp (config := {decide := true}) only [s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep] <;> rfl
  obtain ⟨u96,step96,H100,w96⟩ := write (s := s96) ha H96 (by decide) (by decide)
    6 13 8 (dst a (j+1)) (item m a (j+1))
    (by rw [out96];exact addrNext a.out j 1) v96 (dstFits he b1)
    (by have := he.outAligned;unfold dst;omega) (dstRAM ha b1) (GetPtc.u64At_lt ..)
    (dstWithin b1) (by cases a.preset <;> decide) (decode96 _ _ H96.board)
  let s100 := {cpuAdvance s96 4 with mem := store64Mem s96.mem (addr (dst a (j+1))) (addr (item m a (j+1)))}
  have pref100 : Prefix m a (j+2) s100.mem := pref96.push he b1 w96
  have out100 : s100.reg 13 = addr (dst a j) := by simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, out] <;> rfl
  have v100 : s100.reg 7 = addr (item m a (j+2)) := by simp (config := {decide := true}) only [s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep] <;> rfl
  obtain ⟨u100,step100,H104,w100⟩ := write (s := s100) ha H100 (by decide) (by decide)
    7 13 16 (dst a (j+2)) (item m a (j+2))
    (by rw [out100];exact addrNext a.out j 2) v100 (dstFits he b2)
    (by have := he.outAligned;unfold dst;omega) (dstRAM ha b2) (GetPtc.u64At_lt ..)
    (dstWithin b2) (by cases a.preset <;> decide) (decode100 _ _ H100.board)
  let s104 := {cpuAdvance s100 4 with mem := store64Mem s100.mem (addr (dst a (j+2))) (addr (item m a (j+2)))}
  have pref104 : Prefix m a (j+3) s104.mem := pref100.push he b2 w100
  have out104 : s104.reg 13 = addr (dst a j) := by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, out] <;> rfl
  have v104 : s104.reg 14 = addr (item m a (j+3)) := by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep] <;> rfl
  obtain ⟨u104,step104,H108,w104⟩ := write (s := s104) ha H104 (by decide) (by decide)
    14 13 24 (dst a (j+3)) (item m a (j+3))
    (by rw [out104];exact addrNext a.out j 3) v104 (dstFits he b3)
    (by have := he.outAligned;unfold dst;omega) (dstRAM ha b3) (GetPtc.u64At_lt ..)
    (dstWithin b3) (by cases a.preset <;> decide) (decode104 _ _ H104.board)
  let s108 := {cpuAdvance s104 4 with mem := store64Mem s104.mem (addr (dst a (j+3))) (addr (item m a (j+3)))}
  have pref108 : Prefix m a (j+4) s108.mem := pref104.push he b3 w104
  obtain ⟨u108,step108,H112⟩ := setReg (s := s108) H108 (by decide) (by decide) (addi 15 15 32)
    (by cases a.preset <;> decide) (decode108 _ _ H108.board) (retireAddi _ _ H108.agree H108.board _ _ _) rfl
    15 (addr (src m a (j+4))) (by decide) (by
      have h : s108.reg 15 = addr (src m a j) := by simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, ptr] <;> rfl
      change cpuPut _ 15 (s108.reg 15 + addr 32) = _
      rw [h,show addr (src m a j) + addr 32 = addr (src m a (j+4)) from addrNext (source m a) j 4])
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 15 (addr (src m a (j+4)))
  obtain ⟨u112,step112,H116⟩ := setReg (s := s112) H112 (by decide) (by decide) (addi 13 13 32)
    (by cases a.preset <;> decide) (decode112 _ _ H112.board) (retireAddi _ _ H112.agree H112.board _ _ _) rfl
    13 (addr (dst a (j+4))) (by decide) (by
      have h : s112.reg 13 = addr (dst a j) := by simp (config := {decide := true}) only [s112, s108, s104, s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, keep, out] <;> rfl
      change cpuPut _ 13 (s112.reg 13 + addr 32) = _
      rw [h,show addr (dst a j) + addr 32 = addr (dst a (j+4)) from addrNext a.out j 4])
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 13 (addr (dst a (j+4)))
  obtain ⟨u116,step116,H120⟩ := setReg (s := s116) H116 (by decide) (by decide) (addi 16 16 (-1))
    (by cases a.preset <;> decide) (decode116 _ _ H116.board) (retireAddi _ _ H116.agree H116.board _ _ _) rfl
    16 (addr n) (by decide) (by change cpuPut _ 16 (s116.reg 16 + (-1 : Addr)) = _;rw [← predecessor n,BitVec.sub_eq_add_neg];simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, s92, s88, s84, s80, putOther, putSelf, regPC, cnt, keep] <;> rfl)
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  let s120 := cpuPut (cpuAdvance s116 4) 16 (addr n)
  have flag120 : s120.reg 16 ≠ s120.reg 0 ↔ addr n ≠ 0 := by
    simp (config := {decide := true}) only [s120, putOther, putSelf, regPC, CPU.reg] <;> rfl
  have taken120 : s120.pc + (8148#13).signExtend 64 = pcAt e 76 := by
    rw [show s120.pc = pcAt e 120 from H120.pc,pcAt,BitVec.add_assoc];rfl
  have cpu120 : cpuStep s120 (br 16 0 8148 .BNE) = {s120 with pc := pcAt e (if addr n ≠ 0 then 76 else 124)} := by
    change (if decide (s120.reg 16 ≠ s120.reg 0) then {s120 with pc := s120.pc + (8148#13).signExtend 64} else cpuAdvance s120 4) = _
    simp only [decide_eq_true_eq,flag120,taken120]
    split
    · rfl
    · exact congrArg (fun p => {s120 with pc := p}) (advanceAt (s := s120) H120.pc 4)
  obtain ⟨u120,step120,H124⟩ := branch (s := s120) H120 (by decide) (by decide) (br 16 0 8148 .BNE)
    (by cases a.preset <;> decide) (decode120 _ _ H120.board)
    (retireBne _ s120 H120.agree H120.board 16 0 8148 (by decide) (H120.even (by decide) (by decide))) rfl _ cpu120 rfl
  generalize pcAt e (if addr n ≠ 0 then 76 else 124) = pc120 at step120 H124
  let s124 := {s120 with pc := pc120}
  change Ready e a.preset (if addr n ≠ 0 then 76 else 124) u120 s124 at H124
  have rest : Runs e m a u120 s124 (loopLog e m a (j+4) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)] at H124
      rw [loopLog]
      apply finish0 ha _ H124
      apply postHit hit
      rw [← lim]
      exact pref108
    | succ k =>
      have ub := roundsBound a.preset
      rw [countEq] at lim
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))] at H124
      apply ih k (by omega) (j+4) (by rw [countEq];omega) s124 H124 pref108
      · simp (config := {decide := true}) only [s124, s120, s116, s112, putOther, putSelf, regPC] <;> rfl
      · simp (config := {decide := true}) only [s124, s120, s116, s112, putOther, putSelf, regPC] <;> rfl
      · simp (config := {decide := true}) only [s124, s120, s116, s112, putOther, putSelf, regPC] <;> rfl
  exact step76.pre (step80.pre (step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (step104.pre (step108.pre (step112.pre (step116.pre (step120.pre (rest))))))))))))

private theorem copy (ha : admitted e m a) (he : Entry m a) (hit : available m a)
    (s40 : CPU) (H40 : Ready e a.preset 40 u s40) (mem : s40.mem = m)
    (state : s40.reg 10 = addr a.state) (out : s40.reg 13 = addr a.out)
    (req : s40.reg 14 = addr (requested m a)) (diff : s40.reg 17 = delta m a) :
    Runs e m a u s40 (copyLog e m a) := by
  unfold copyLog
  obtain ⟨u40,step40,H44⟩ := setReg (s := s40) H40 (by decide) (by decide) (lantern_store_size.shift 17 17 (BitVec.ofNat 6 (log2SlotsPerEpoch a.preset)) .SLLI)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board) (retireSll _ _ H40.agree H40.board _ _ _) rfl
    17 (delta m a <<< log2SlotsPerEpoch a.preset) (by decide) (by
      have eq : (BitVec.ofNat 6 (log2SlotsPerEpoch a.preset)).toNat = log2SlotsPerEpoch a.preset := by cases a.preset <;> decide
      change cpuPut _ 17 (s40.reg 17 <<< (BitVec.ofNat 6 (log2SlotsPerEpoch a.preset)).toNat) = _
      rw [eq]
      simp (config := {decide := true}) only [putOther, putSelf, regPC, diff] <;> rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 17 (delta m a <<< log2SlotsPerEpoch a.preset)
  obtain ⟨u44,step44,H48⟩ := setReg (s := s44) H44 (by decide) (by decide) (mask a.preset)
    (by cases a.preset <;> decide) (decode44 _ _ H44.board) (retireMask _ _ H44.agree H44.board a.preset) rfl
    14 (addr (requested m a) &&& addr (slotsPerEpoch a.preset - 1)) (by decide) (by
      have eq : (BitVec.ofNat 12 (slotsPerEpoch a.preset - 1)).signExtend 64 =
          addr (slotsPerEpoch a.preset - 1) := by cases a.preset <;> rfl
      change cpuPut _ 14 (s44.reg 14 &&& (BitVec.ofNat 12 (slotsPerEpoch a.preset - 1)).signExtend 64) = _
      rw [eq];simp (config := {decide := true}) only [s44, putOther, putSelf, regPC, req] <;> rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 14 (addr (requested m a) &&& addr (slotsPerEpoch a.preset - 1))
  obtain ⟨u48,step48,H52⟩ := setReg (s := s48) H48 (by decide) (by decide) (alu 17 17 14 .ADD)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board) (retireAdd _ _ H48.agree H48.board _ _ _) rfl
    17 (addr (index m a)) (by decide) (by change cpuPut _ 17 (s48.reg 17 + s48.reg 14) = _;simp (config := {decide := true}) only [s48, s44, putOther, putSelf, regPC, offsetEq hit] <;> rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 17 (addr (index m a))
  obtain ⟨u52,step52,H56⟩ := setReg (s := s52) H52 (by decide) (by decide) (lantern_store_size.shift 17 17 (BitVec.ofNat 6 (GetPtc.shift a.preset)) .SLLI)
    (by cases a.preset <;> decide) (decode52 _ _ H52.board) (retireSll _ _ H52.agree H52.board _ _ _) rfl
    17 (addr (index m a * width a.preset)) (by decide) (by
      have eq : (BitVec.ofNat 6 (GetPtc.shift a.preset)).toNat = GetPtc.shift a.preset := by cases a.preset <;> decide
      change cpuPut _ 17 (s52.reg 17 <<< (BitVec.ofNat 6 (GetPtc.shift a.preset)).toNat) = _
      rw [eq]
      simp (config := {decide := true}) only [s52, putOther, putSelf, regPC, scaleEq] <;> rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 17 (addr (index m a * width a.preset))
  obtain ⟨u56,step56,H60⟩ := setReg (s := s56) H56 (by decide) (by decide) (high a.preset)
    (by cases a.preset <;> decide) (decode56 _ _ H56.board) (retireHigh a.preset _ _ H56.agree H56.board ) rfl
    15 (((upper a.preset +++ 0#12).signExtend 64)) (by decide) (rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 15 (((upper a.preset +++ 0#12).signExtend 64))
  obtain ⟨u60,step60,H64⟩ := setReg (s := s60) H60 (by decide) (by decide) (addi 15 15 (lower a.preset))
    (by cases a.preset <;> decide) (decode60 _ _ H60.board) (retireAddi _ _ H60.agree H60.board _ _ _) rfl
    15 (addr (start a.preset)) (by decide) (by
      change cpuPut _ 15 (s60.reg 15 + (lower a.preset).signExtend 64) = _
      rw [show s60.reg 15 = _ from putSelf s56 4 15 _ (by decide)]
      have eq : (upper a.preset +++ 0#12).signExtend 64 + (lower a.preset).signExtend 64 =
        addr (start a.preset) := by cases a.preset <;> rfl
      rw [eq])
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 15 (addr (start a.preset))
  obtain ⟨u64,step64,H68⟩ := setReg (s := s64) H64 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by cases a.preset <;> decide) (decode64 _ _ H64.board) (retireAdd _ _ H64.agree H64.board _ _ _) rfl
    15 (addr (a.state + start a.preset)) (by decide) (by change cpuPut _ 15 (s64.reg 10 + s64.reg 15) = _;simp (config := {decide := true}) only [s64, s60, s56, s52, s48, s44, putOther, putSelf, regPC, state, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 15 (addr (a.state + start a.preset))
  obtain ⟨u68,step68,H72⟩ := setReg (s := s68) H68 (by decide) (by decide) (alu 15 15 17 .ADD)
    (by cases a.preset <;> decide) (decode68 _ _ H68.board) (retireAdd _ _ H68.agree H68.board _ _ _) rfl
    15 (addr (source m a)) (by decide) (by change cpuPut _ 15 (s68.reg 15 + s68.reg 17) = _;simp (config := {decide := true}) only [s68, s64, s60, s56, putOther, putSelf, regPC, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 15 (addr (source m a))
  obtain ⟨u72,step72,H76⟩ := setReg (s := s72) H72 (by decide) (by decide) (addi 16 0 (BitVec.ofNat 12 (rounds a.preset)))
    (by cases a.preset <;> decide) (decode72 _ _ H72.board) (retireAddi _ _ H72.agree H72.board _ _ _) rfl
    16 (addr (rounds a.preset)) (by decide) (by
      change cpuPut _ 16 (0 + (BitVec.ofNat 12 (rounds a.preset)).signExtend 64) = _
      cases a.preset <;> rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 16 (addr (rounds a.preset))
  have rest : Runs e m a u72 s76 (loopLog e m a 0 (rounds a.preset)) := by
    have hs : s76.mem = m := mem
    have num : s76.reg 16 = addr (rounds a.preset) := putSelf _ _ _ _ (by decide)
    have ub := roundsBound a.preset
    have eq := countEq a.preset
    generalize rounds a.preset = n at ub eq num ⊢
    cases n with
    | zero => omega
    | succ n =>
      apply iterate ha he hit n 0 (by omega) _ H76 _ _ _ num
      · rw [hs];exact empty m a
      · simp (config := {decide := true}) only [s76, s72, putOther, putSelf, regPC] <;> rfl
      · simp (config := {decide := true}) only [s76, s72, s68, s64, s60, s56, s52, s48, s44, putOther, putSelf, regPC, out] <;> rfl
  exact step40.pre (step44.pre (step48.pre (step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (rest)))))))))

private theorem adjust (ha : admitted e m a) (he : Entry m a) (fork : ¬epoch m a < forkEpoch m a)
    (s24 : CPU) (H24 : Ready e a.preset 24 u s24) (mem : s24.mem = m)
    (state : s24.reg 10 = addr a.state) (out : s24.reg 13 = addr a.out)
    (req : s24.reg 14 = addr (requested m a)) (cur : s24.reg 15 = addr (nowEpoch m a))
    (ep : s24.reg 17 = addr (epoch m a)) : Runs e m a u s24 (deltaLog e m a) := by
  unfold deltaLog
  obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by decide) (addi 17 17 1)
    (by cases a.preset <;> decide) (decode24 _ _ H24.board) (retireAddi _ _ H24.agree H24.board _ _ _) rfl
    17 (addr (epoch m a) + 1) (by decide) (by change cpuPut _ 17 (s24.reg 17 + 1) = _;rw [ep])
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 17 (addr (epoch m a) + 1)
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (alu 17 17 15 .SUB)
    (by cases a.preset <;> decide) (decode28 _ _ H28.board) (retireSub _ _ H28.agree H28.board _ _ _) rfl
    17 (delta m a) (by decide) (by change cpuPut _ 17 (s28.reg 17 - s28.reg 15) = _;simp (config := {decide := true}) only [s28, putOther, putSelf, regPC, cur, delta] <;> rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 17 (delta m a)
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (addi 5 0 3)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireAddi _ _ H32.agree H32.board _ _ _) rfl
    5 (3) (by decide) (rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 5 (3)
  have flag36 : (s36.reg 5).toNat ≤ (s36.reg 17).toNat ↔ 3 ≤ (delta m a).toNat := by
    simp (config := {decide := true}) only [s36, s32, putOther, putSelf, regPC] <;> rfl
  have taken36 : s36.pc + (96#13).signExtend 64 = pcAt e 132 := by
    rw [show s36.pc = pcAt e 36 from H36.pc,pcAt,BitVec.add_assoc];rfl
  have cpu36 : cpuStep s36 (br 17 5 96 .BGEU) = {s36 with pc := pcAt e (if 3 ≤ (delta m a).toNat then 132 else 40)} := by
    change (if decide ((s36.reg 5).toNat ≤ (s36.reg 17).toNat) then {s36 with pc := s36.pc + (96#13).signExtend 64} else cpuAdvance s36 4) = _
    simp only [decide_eq_true_eq,flag36,taken36]
    split
    · rfl
    · exact congrArg (fun p => {s36 with pc := p}) (advanceAt (s := s36) H36.pc 4)
  obtain ⟨u36,step36,H40⟩ := branch (s := s36) H36 (by decide) (by decide) (br 17 5 96 .BGEU)
    (by cases a.preset <;> decide) (decode36 _ _ H36.board)
    (retireBgeu _ s36 H36.agree H36.board 17 5 96 (by decide) (H36.even (by decide) (by decide))) rfl _ cpu36 rfl
  generalize pcAt e (if 3 ≤ (delta m a).toNat then 132 else 40) = pc36 at step36 H40
  let s40 := {s36 with pc := pc36}
  change Ready e a.preset (if 3 ≤ (delta m a).toNat then 132 else 40) u36 s40 at H40
  have rest : Runs e m a u36 s40 (if 3 ≤ (delta m a).toNat then missLog e else copyLog e m a) := by
    by_cases b : 3 ≤ (delta m a).toNat
    · rw [ite_eq_left b] at H40 ⊢
      apply finish71 ha _ H40
      change Post m a 71 s24.mem
      rw [mem]
      exact postError (fun hit => Nat.not_lt_of_ge b ((deltaOk m a).mpr hit.2))
    rw [ite_eq_right b] at H40 ⊢
    have hit : available m a := ⟨by omega,(deltaOk m a).mp (by omega)⟩
    apply copy ha he hit _ H40 mem
    · simp (config := {decide := true}) only [s40, s36, s32, s28, putOther, putSelf, regPC, state] <;> rfl
    · simp (config := {decide := true}) only [s40, s36, s32, s28, putOther, putSelf, regPC, out] <;> rfl
    · simp (config := {decide := true}) only [s40, s36, s32, s28, putOther, putSelf, regPC, req] <;> rfl
    · simp (config := {decide := true}) only [s40, s36, s32, s28, putOther, putSelf, regPC, ep] <;> rfl
  exact step24.pre (step28.pre (step32.pre (step36.pre (rest))))

private theorem startBody (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e a.preset 0 u s0) (mem : s0.mem = m)
    (state : s0.reg 10 = addr a.state) (slot : s0.reg 11 = addr a.slot)
    (cfg : s0.reg 12 = addr a.config) (out : s0.reg 13 = addr a.out) :
    Runs e m a u s0 (footprint e m a) := by
  unfold footprint
  have ptr0 : s0.reg 11 = addr a.slot := by simp (config := {decide := true}) only [putOther, putSelf, regPC, slot] <;> rfl
  have mm0 : s0.mem = m := mem
  obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by decide)
    11 a.slot 8 0 (fun q _ => congrFun mm0 q)
    he.slotFits (by have := he.slotAligned;omega) ha.2.2.2.1
    (fun _ h => Or.inr (Or.inl h)) 14 (by decide) 0 (by rw [ptr0];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 14 (addr (u64At m (a.slot+0)))
  have ptr4 : s4.reg 10 = addr a.state := by simp (config := {decide := true}) only [s4, putOther, putSelf, regPC, state] <;> rfl
  have mm4 : s4.mem = m := mem
  obtain ⟨u4,step4,H8⟩ := read (s := s4) ha H4 (by decide) (by decide)
    10 a.state (extent a.preset) 48 (fun q _ => congrFun mm4 q)
    he.stateFits (by have := he.stateAligned;omega) ha.2.2.1
    (fun _ h => Or.inl h) 15 (stateSize _) 48 (by rw [ptr4];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode4 _ _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 15 (addr (u64At m (a.state+48)))
  have ptr8 : s8.reg 12 = addr a.config := by simp (config := {decide := true}) only [s8, s4, putOther, putSelf, regPC, cfg] <;> rfl
  have mm8 : s8.mem = m := mem
  obtain ⟨u8,step8,H12⟩ := read (s := s8) ha H8 (by decide) (by decide)
    12 a.config 120 112 (fun q _ => congrFun mm8 q)
    he.configFits (by have := he.configAligned;omega) ha.2.2.2.2.1
    (fun _ h => Or.inr (Or.inr h)) 16 (by decide) 112 (by rw [ptr8];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode8 _ _ H8.board)
  let s12 := cpuPut (cpuAdvance s8 4) 16 (addr (u64At m (a.config+112)))
  obtain ⟨u12,step12,H16⟩ := setReg (s := s12) H12 (by decide) (by decide) (lantern_store_size.shift 17 14 (BitVec.ofNat 6 (log2SlotsPerEpoch a.preset)) .SRLI)
    (by cases a.preset <;> decide) (decode12 _ _ H12.board) (retireSrl _ _ H12.agree H12.board _ _ _) rfl
    17 (addr (epoch m a)) (by decide) (by
      have eq : (BitVec.ofNat 6 (log2SlotsPerEpoch a.preset)).toNat = log2SlotsPerEpoch a.preset := by cases a.preset <;> decide
      change cpuPut _ 17 (s12.reg 14 >>> (BitVec.ofNat 6 (log2SlotsPerEpoch a.preset)).toNat) = _
      rw [eq]
      simp (config := {decide := true}) only [s12, s8, s4, putOther, putSelf, regPC, quotient a.preset (GetPtc.u64At_lt m (a.slot+0))] <;> rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 17 (addr (epoch m a))
  obtain ⟨u16,step16,H20⟩ := setReg (s := s16) H16 (by decide) (by decide) (lantern_store_size.shift 15 15 (BitVec.ofNat 6 (log2SlotsPerEpoch a.preset)) .SRLI)
    (by cases a.preset <;> decide) (decode16 _ _ H16.board) (retireSrl _ _ H16.agree H16.board _ _ _) rfl
    15 (addr (nowEpoch m a)) (by decide) (by
      have eq : (BitVec.ofNat 6 (log2SlotsPerEpoch a.preset)).toNat = log2SlotsPerEpoch a.preset := by cases a.preset <;> decide
      change cpuPut _ 15 (s16.reg 15 >>> (BitVec.ofNat 6 (log2SlotsPerEpoch a.preset)).toNat) = _
      rw [eq]
      simp (config := {decide := true}) only [s16, s12, s8, s4, putOther, putSelf, regPC, quotient a.preset (GetPtc.u64At_lt m (a.state+48))] <;> rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 15 (addr (nowEpoch m a))
  have flag20 : (s20.reg 17).toNat < (s20.reg 16).toNat ↔ epoch m a < forkEpoch m a := by
    simp (config := {decide := true}) only [s20, s16, s12, s8, s4, putOther, putSelf, regPC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (epochBound m a), Nat.mod_eq_of_lt (GetPtc.u64At_lt m (a.config+112))] <;> rfl
  have taken20 : s20.pc + (112#13).signExtend 64 = pcAt e 132 := by
    rw [show s20.pc = pcAt e 20 from H20.pc,pcAt,BitVec.add_assoc];rfl
  have cpu20 : cpuStep s20 (br 17 16 112 .BLTU) = {s20 with pc := pcAt e (if epoch m a < forkEpoch m a then 132 else 24)} := by
    change (if decide ((s20.reg 17).toNat < (s20.reg 16).toNat) then {s20 with pc := s20.pc + (112#13).signExtend 64} else cpuAdvance s20 4) = _
    simp only [decide_eq_true_eq,flag20,taken20]
    split
    · rfl
    · exact congrArg (fun p => {s20 with pc := p}) (advanceAt (s := s20) H20.pc 4)
  obtain ⟨u20,step20,H24⟩ := branch (s := s20) H20 (by decide) (by decide) (br 17 16 112 .BLTU)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board)
    (retireBltu _ s20 H20.agree H20.board 17 16 112
      (by change Sail.BitVec.access (s20.pc + (112#13).signExtend 64) 0 = 0#1; rw [taken20]; exact pc_access_even e.base 140 132 H20.code.aligned H20.code.window.noWrap (by decide) (by decide))) rfl _ cpu20 rfl
  generalize pcAt e (if epoch m a < forkEpoch m a then 132 else 24) = pc20 at step20 H24
  let s24 := {s20 with pc := pc20}
  change Ready e a.preset (if epoch m a < forkEpoch m a then 132 else 24) u20 s24 at H24
  have rest : Runs e m a u20 s24 (if epoch m a < forkEpoch m a then missLog e else deltaLog e m a) := by
    by_cases b : epoch m a < forkEpoch m a
    · rw [ite_eq_left b] at H24 ⊢
      apply finish71 ha _ H24
      change Post m a 71 s0.mem
      rw [mem];exact postError (fun hit => Nat.not_le_of_gt b hit.1)
    rw [ite_eq_right b] at H24 ⊢
    apply adjust ha he b s24 H24 mem
    · simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
    · simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, out] <;> rfl
    · simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, requested] <;> rfl
    · simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, nowEpoch] <;> rfl
    · simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, epoch] <;> rfl
  exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (rest))))))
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
  have arg1 : s0.reg 11 = addr a.slot := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.config := h.argRegs 2 (by simp [argsList])
  have arg3 : s0.reg 13 = addr a.out := h.argRegs 3 (by simp [argsList])
  have run := startBody ha he s0 H0 mem arg0 arg1 arg2 arg3
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_get_ptc
