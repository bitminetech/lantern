import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.NodeSubscriptions.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeSubscriptions

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSubscriptions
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


private structure Ready (e : Env) (p : Variant) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 15 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

variable {p : Variant}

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

private theorem read (ha : admitted e m a) (h : Ready e a.version k u s)
    (even : k%2 = 0) (lim : k+4 ≤ length a.version)
    (base : Reg) (p n off : Nat) (v : Nat) (mem : u64At s.mem (p+off) = v)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd  = 28 ∨ rd = 15 ∨ rd = 17 ∨ rd  = 16 ∨ rd = 12 ∨ rd = 30 ∨ rd = 31)
    (wide : isRVC (half a.version k) = false) (dec : Dec32 a.version u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr v)
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.version (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off v mem hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e a.version k u s)
    (even : k%2 = 0) (lim : k+4 ≤ length a.version)
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half a.version k) = false) (dec : Dec32 a.version u k (publish src base off)) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e k p) ∧ Ready e a.version (k+4) v dest ∧ Write s.mem p val post := by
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
  have code : Placed a.version e.canRead e.base post := by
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



def loopLog (e : Env) (a : Args) : Nat → List Event
  | 0 => [readLog e 44 a.mask,quiet e 48,writeLog e 52 a.mask,quiet e 56,quiet e 60]
  | n+1 => quiet e 12 :: quiet e 16 :: quiet e 20 :: readLog e 24 (atIndex a n) ::
    quiet e 28 :: quiet e 32 :: quiet e 36 :: quiet e 40 :: loopLog e a n

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.time :: quiet e 4 :: quiet e 8 :: loopLog e a (width a.version)

private structure Moving (e : Env) (m : Memory) (a : Args)
    (n j : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a.version (if n ≠ 0 then 12 else 44) u s
  mem : s.mem = m
  source : s.reg 10 = addr a.expiry
  ptr : s.reg 12 = addr a.mask
  counter : s.reg 7 = addr n
  time : s.reg 6 = Lantern.Reference.NodeSubscriptions.word m a.time
  acc : s.reg 5 = flags m a n j

private theorem close (he : Entry m a) (ha : admitted e m a)
    (h : Moving e m a 0 (width a.version) u s) :
    Runs e m a u s (loopLog e a 0) := by
  have H44 : Ready e a.version 44 u s := h.ready
  obtain ⟨u48,f44,H48⟩ := read (s := s) ha H44 (by decide) (by unfold length;decide)
    12 a.mask 8 0 (u64At m a.mask) (by rw [h.mem,Nat.add_zero]) he.maskFit he.maskAligned
    ha.2.2.2.2 (fun _ hq => .inr (.inr hq)) 6 (by decide) 0 (by rw [h.ptr];exact BitVec.add_zero _) (by decide)
    (by cases a.version <;> decide) (decode44 _ _ H44.board)
  let s48 := cpuPut (cpuAdvance s 4) 6 (addr (u64At m a.mask))
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by unfold length;decide) (alu 5 5 6 .OR)
    (by cases a.version <;> decide) (decode48 _ _ H48.board) (retireOr _ _ H48.agree H48.board _ _ _)
    rfl 5 (addr (ref m a)) (by decide) (by
      change cpuPut _ 5 (s48.reg 5 ||| s48.reg 6) = _
      rw [show s48.reg 5 = s.reg 5 from putOther _ _ _ _ _ (by decide),h.acc,
        show s48.reg 6 = addr (u64At m a.mask) from putSelf _ _ _ _ (by decide),
        ← Lantern.Reference.NodeSubscriptions.word_eq,value])
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 5 (addr (ref m a))
  have ptr : s52.reg 12 = addr a.mask := by
    simp (config := {decide := true}) only [s52,s48,putOther,h.ptr]
  obtain ⟨u56,f52,H56,w⟩ := write (s := s52) ha H52 (by decide) (by unfold length;decide)
    5 12 0 a.mask (ref m a) (by rw [ptr];exact BitVec.add_zero _) (putSelf _ _ _ _ (by decide))
    he.maskFit he.maskAligned ha.2.2.2.2 (small m a) (fun _ hp => hp)
    (by cases a.version <;> decide) (decode52 _ _ H52.board)
  let v := {cpuAdvance s52 4 with mem := store64Mem s52.mem (addr a.mask) (addr (ref m a))}
  have post : Post m a 0 v.mem := by
    change Write s.mem a.mask (ref m a) v.mem at w
    rw [h.mem] at w
    exact ⟨⟨rfl,w.holds⟩,w.frame⟩
  apply f44.pre
  apply f48.pre
  apply f52.pre
  exact finish (s := v) ha H56 post (by decide) (by unfold length;decide)
    (by cases a.version <;> decide) (by cases a.version <;> decide) (decode56 _ _ H56.board) (decode60 _)

private theorem loop (he : Entry m a) (ha : admitted e m a)
    {i j : Nat} (h : Moving e m a i j u s) (bound : i+j = width a.version) :
    Runs e m a u s (loopLog e a i) := by
  induction i generalizing u s j with
  | zero =>
    rw [Nat.zero_add] at bound
    subst j
    exact close he ha h
  | succ i ih =>
    have hi : i < width a.version := by omega
    have H12 : Ready e a.version 12 u s := h.ready
    obtain ⟨u16,f12,H16⟩ := setReg (s := s) H12 (by decide) (by unfold length;decide)
      (addi 7 7 4095) (by cases a.version <;> decide) (decode12 _ _ H12.board)
      (retireAddi _ _ H12.agree H12.board _ _ _) rfl 7 (addr i) (by decide) (by
          change cpuPut _ 7 (s.reg 7 + (4095 : BitVec 12).signExtend 64) = _
          rw [h.counter,show addr (i+1) = addr i + 1 from BitVec.ofNat_add ..,
            BitVec.add_assoc,show (1 : BitVec 64) + (4095 : BitVec 12).signExtend 64 = 0#64 by decide,BitVec.add_zero])
      (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
    let s16 := cpuPut (cpuAdvance s 4) 7 (addr i)
    obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold length;decide)
      (shift 28 7 3 .SLLI) (by cases a.version <;> decide) (decode16 _ _ H16.board)
      (retireSll _ _ H16.agree H16.board _ _ _) rfl 28 (addr (8 * i)) (by decide) (by
          change cpuPut _ 28 (s16.reg 7 <<< 3) = _
          rw [show s16.reg 7 = addr i from putSelf _ _ _ _ (by decide),
            BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 3 = addr 8 from rfl,
            ← BitVec.ofNat_mul,Nat.mul_comm i 8])
      (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
    let s20 := cpuPut (cpuAdvance s16 4) 28 (addr (8 * i))
    obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by decide) (by unfold length;decide)
      (alu 28 10 28 .ADD) (by cases a.version <;> decide) (decode20 _ _ H20.board)
      (retireAdd _ _ H20.agree H20.board _ _ _) rfl 28 (addr (atIndex a i)) (by decide) (by
          change cpuPut _ 28 (s20.reg 10 + s20.reg 28) = _
          simp (config := {decide := true}) only [s20,s16,putOther,putSelf,h.source,← BitVec.ofNat_add,atIndex])
      (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
    let s24 := cpuPut (cpuAdvance s20 4) 28 (addr (atIndex a i))

    have al : atIndex a i % 8 = 0 := by have := he.expiryAligned;unfold atIndex;omega
    have ram : RAMWindow (addr (atIndex a i)) 8 :=
      window ha.2.2.1 (by unfold atIndex;omega) (by unfold atIndex;omega)
    obtain ⟨u28,f24,H28⟩ := read (s := s24) ha H24 (by decide) (by unfold length;decide)
      28 (atIndex a i) 8 0 (u64At m (atIndex a i))
      (by change u64At s.mem _ = _;rw [h.mem,Nat.add_zero]) (fits he hi) al ram (fun _ hq => allow hi hq)
      28 (by decide) 0 (by rw [show s24.reg 28 = addr (atIndex a i) from putSelf _ _ _ _ (by decide)]
                           exact BitVec.add_zero _) (by decide)
      (by cases a.version <;> decide) (decode24 _ _ H24.board)
    let s28 := cpuPut (cpuAdvance s24 4) 28 (addr (u64At m (atIndex a i)))
    obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold length;decide)
      (alu 28 6 28 .SLTU) (by cases a.version <;> decide) (decode28 _ _ H28.board)
      (retireLt _ _ H28.agree H28.board _ _ _) rfl 28 (if live m a i then 1#64 else 0#64) (by decide) (by
          change cpuPut _ 28 (if s28.reg 6 < s28.reg 28 then 1 else 0) = _
          simp (config := {decide := true}) only [s28,s24,s20,s16,putOther,putSelf,h.time,live,
            decide_eq_true_eq,Lantern.Reference.NodeSubscriptions.word_eq]
          rfl)
      (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
    let s32 := cpuPut (cpuAdvance s28 4) 28 (if live m a i then 1#64 else 0#64)
    obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold length;decide)
      (alu 5 5 5 .ADD) (by cases a.version <;> decide) (decode32 _ _ H32.board)
      (retireAdd _ _ H32.agree H32.board _ _ _) rfl 5 (flags m a (i+1) j + flags m a (i+1) j) (by decide) (by
          change cpuPut _ 5 (s32.reg 5+s32.reg 5) = _
          simp (config := {decide := true}) only [s32,s28,s24,s20,s16,putOther,h.acc])
      (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
    let s36 := cpuPut (cpuAdvance s32 4) 5 (flags m a (i+1) j + flags m a (i+1) j)
    obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold length;decide)
      (alu 5 5 28 .ADD) (by cases a.version <;> decide) (decode36 _ _ H36.board)
      (retireAdd _ _ H36.agree H36.board _ _ _) rfl 5 (flags m a i (j+1)) (by decide) (by
          change cpuPut _ 5 (s36.reg 5+s36.reg 28) = _
          simp (config := {decide := true}) only [s36,s32,putOther,putSelf,flags])
      (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
    let s40 := cpuPut (cpuAdvance s36 4) 5 (flags m a i (j+1))

    have cnt : s40.reg 7 = addr i := by
      simp (config := {decide := true}) only [s40,s36,s32,s28,s24,s20,s16,putOther,putSelf]
    have nz : s40.reg 7 ≠ s40.reg 0 ↔ i ≠ 0 := by
      rw [cnt]
      change addr i ≠ 0 ↔ _
      constructor
      · intro hh eq;apply hh;rw [eq];rfl
      · intro hh eq
        have hnat := congrArg BitVec.toNat eq
        change i % 2^64 = 0 at hnat
        have := limits a.version
        omega
    have taken : s40.pc + (8164 : BitVec 13).signExtend 64 = pcAt e (12) := by
      rw [H40.pc,pcAt,BitVec.add_assoc]
      unfold pcAt
      apply congrArg (fun x => e.base+x)
      decide
    let next := if i ≠ 0 then 12 else 44
    have cpu : cpuStep s40 (br 7 0 8164 .BNE) = {s40 with pc := pcAt e next} := by
      change (if decide (s40.reg 7 ≠ s40.reg 0) then {s40 with pc := s40.pc + (8164 : BitVec 13).signExtend 64}
        else cpuAdvance s40 4) = _
      simp only [decide_eq_true_eq,nz,taken,next]
      split
      · rfl
      · exact congrArg (fun pc => {s40 with pc := pc}) (advanceAt (s := s40) H40.pc 4)
    obtain ⟨v,f40,Hend⟩ := branch (s := s40) H40 (by decide) (by unfold length;decide) (br 7 0 8164 .BNE)
      (by cases a.version <;> decide) (decode40 _ _ H40.board)
      (retireBne _ _ H40.agree H40.board 7 0 8164 (by cases a.version <;> decide)
        (H40.even (by decide) (by unfold length;decide))) rfl next cpu rfl

    let last := {s40 with pc := pcAt e next}
    have moving : Moving e m a i (j+1) v last := by
      have reg (g : Reg) : last.reg g = s40.reg g := rfl
      refine ⟨Hend,h.mem,?_,?_,cnt,?_,?_⟩
      all_goals simp (config := {decide := true}) only [reg,s40,s36,s32,s28,s24,s20,s16,
        putOther,putSelf,h.source,h.ptr,h.time]
    apply f12.pre
    apply f16.pre
    apply f20.pre
    apply f24.pre
    apply f28.pre
    apply f32.pre
    apply f36.pre
    apply f40.pre

    exact ih moving (by omega)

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
  have code : Placed a.version e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e a.version 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.expiry := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.time := h.argRegs 1 (by simp [argsList])

  have arg2 : s0.reg 12 = addr a.mask := h.argRegs 2 (by simp [argsList])

  obtain ⟨u4,f0,H4⟩ := read ha H0 (by decide) (by unfold length;decide)
    11 a.time 8 0 (u64At m a.time) (by rw [mem,Nat.add_zero]) he.timeFit he.timeAligned
    ha.2.2.2.1 (fun _ hq => .inl hq) 6 (by decide) 0 (by rw [arg1];exact BitVec.add_zero _) (by decide)
    (by cases a.version <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 6 (addr (u64At m a.time))
  obtain ⟨u8,f4,H8⟩ := setReg (s := s4) H4 (by decide) (by unfold length;decide)
    (addi 5 0 0) (by cases a.version <;> decide) (decode4 _ _ H4.board)
    (retireAddi _ _ H4.agree H4.board _ _ _) rfl 5 (0) (by decide) rfl
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 5 (0)
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold length;decide)
    (addi 7 0 (BitVec.ofNat 12 (width a.version))) (by cases a.version <;> decide) (decode8 _ _ H8.board)
    (retireAddi _ _ H8.agree H8.board _ _ _) rfl 7 (addr (width a.version)) (by decide) (by
        change cpuPut _ 7 (0#64 + (BitVec.ofNat 12 (width a.version)).signExtend 64) = _
        rw [BitVec.zero_add,show (BitVec.ofNat 12 (width a.version)).signExtend 64 = addr (width a.version) by cases a.version <;> decide])
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 7 (addr (width a.version))

  have moving : Moving e m a (width a.version) 0 u12 s12 := by
    refine ⟨?_,mem,?_,?_,?_,?_,?_⟩
    · rw [ite_eq_left (Nat.ne_of_gt (limits a.version).1)];exact H12
    all_goals simp (config := {decide := true}) only [s12,s8,s4,putOther,putSelf,arg0,arg2,flags,Lantern.Reference.NodeSubscriptions.word_eq]
  have run : Runs e m a m0 s0 (footprint e m a) := by
    apply f0.pre
    apply f4.pre
    apply f8.pre
    exact loop he ha moving rfl
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.NodeSubscriptions
