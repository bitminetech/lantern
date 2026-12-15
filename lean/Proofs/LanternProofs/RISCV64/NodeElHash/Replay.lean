import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.NodeElHash.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeElHash

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeElHash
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


private structure Cursor (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (i pc : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a.preset pc u s
  base : s.reg 7 = addr (src a)
  out : s.reg 12 = addr a.out
  copied : Copied m a s.mem i

private theorem pair (ha : admitted e m a) (he : Entry m a)
    {i pc : Nat} (h : Cursor e m a i pc u s) (v w : BitVec 12)
    (hv : v.signExtend 64 = addr (field i)) (hw : w.signExtend 64 = addr i) (le : i+8 ≤ 32) (al : i % 8 = 0)
    (odd : pc % 2 = 0) (lim : pc+8 ≤ length a.preset)
    (wide : isRVC (half a.preset pc) = false)
    (wide' : isRVC (half a.preset (pc+4)) = false)
    (dec : ∀ m, ScalarBoard m → Dec32 a.preset m pc (readAt 5 7 v))
    (enc : ∀ m, ScalarBoard m → Dec32 a.preset m (pc+4) (publish 5 12 w)) :
    ∃ u' s', Cursor e m a (i+8) (pc+8) u' s' ∧ ∀ l, Runs e m a u' s' l →
      Runs e m a u s (readLog e pc (src a + field i) :: writeLog e (pc+4) (a.out + i) :: l) := by
  have H := h.ready
  obtain ⟨_,asrc,fit,adst⟩ := wordBounds he le al
  have ptr : s.reg 7 + v.signExtend 64 = addr (src a + field i) := by
    rw [h.base,hv,← BitVec.ofNat_add]
  have hf := srcFit he
  have sr : RAMWindow (addr (src a)) 32 := by
    rw [show addr (src a) = addr a.node + addr (if parent a then 224 else 176) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset (by split <;> decide)
  obtain ⟨u1,step1,B⟩ := read ha H odd (by omega) 7 (src a) 32 (field i)
    (u64At m (src a+field i)) (equalWord he h.copied le) hf asrc sr (fun _ hh => Or.inl (sourceWithin hh))
    5 le v ptr (by decide) wide (dec _ H.board)
  let val := u64At m (src a + field i)
  let b := cpuPut (cpuAdvance s 4) 5 (addr val)
  have out : b.reg 12 + w.signExtend 64 = addr (a.out + i) := by
    rw [show b.reg 12 = s.reg 12 from putOther _ _ _ _ _ (by decide),h.out,hw,← BitVec.ofNat_add]
  have vr : b.reg 5 = addr val := putSelf _ _ _ _ (by decide)
  have wr : RAMWindow (addr (a.out + i)) 8 := by
    rw [show addr (a.out + i) = addr a.out + addr i from BitVec.ofNat_add ..]
    exact ha.2.2.2.2.offset le
  obtain ⟨u2,step2,C,w⟩ := write (s := b) ha B (by omega) lim 5 12 w (a.out + i) val out vr
    fit adst wr (GetCurrentEpoch.u64At_lt _ _) (allow le) wide' (enc _ B.board)
  have base : b.reg 7 = addr (src a) := (putOther _ _ _ _ _ (by decide)).trans h.base
  have dest : b.reg 12 = addr a.out := (putOther _ _ _ _ _ (by decide)).trans h.out
  exact ⟨u2,_,⟨C,base,dest,extend he h.copied al le w⟩,fun _ tail => step1.pre (step2.pre tail)⟩



def copyLog (e : Env) (a : Args) :=
  readLog e 28 (src a+0) :: writeLog e 32 (a.out+0) ::
  readLog e 36 (src a+8) :: writeLog e 40 (a.out+8) ::
  readLog e 44 (src a+16) :: writeLog e 48 (a.out+16) ::
  readLog e 52 (src a+24) :: writeLog e 56 (a.out+24) ::

  [quiet e 60,quiet e 64]

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.query+0) :: readLog e 4 (a.query+8) :: quiet e 8 :: quiet e 12 ::
    quiet e 16 :: quiet e 20 :: (if parent a then quiet e 24 :: copyLog e a else copyLog e a)

private theorem copy (he : Entry m a) (ha : admitted e m a)
    (h0 : Cursor e m a 0 28 u s) : Runs e m a u s (copyLog e a) := by
  obtain ⟨u1,s1,h1,p0⟩ := pair ha he h0 0 0 rfl rfl
    (by decide) (by decide) (by decide) (by unfold length;decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode28 _) (decode32 _)
  obtain ⟨u2,s2,h2,p1⟩ := pair ha he h1 8 8 rfl rfl
    (by decide) (by decide) (by decide) (by unfold length;decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode36 _) (decode40 _)
  obtain ⟨u3,s3,h3,p2⟩ := pair ha he h2 16 16 rfl rfl
    (by decide) (by decide) (by decide) (by unfold length;decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode44 _) (decode48 _)
  obtain ⟨u4,s4,h4,p3⟩ := pair ha he h3 24 24 rfl rfl
    (by decide) (by decide) (by decide) (by unfold length;decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode52 _) (decode56 _)

  have endRun := finish (s := s4) ha h4.ready (after he h4.copied) (by decide) (by unfold length;decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode60 _ _ h4.ready.board) (decode64 _)
  exact p0 _ (p1 _ (p2 _ (p3 _ endRun)))


private theorem selectedCopy (he : Entry m a) (ha : admitted e m a) {uB : SailMachine} {b : CPU}
    (HB : Ready e a.preset (if parent a then 24 else 28) uB b)
    (ptr : b.reg 12 = addr a.out) (base : b.reg 10 = addr a.node)
    (payload : b.reg 7 = addr (a.node+176)) (initial : Copied m a b.mem 0) :
    Runs e m a uB b (if parent a then quiet e 24 :: copyLog e a else copyLog e a) := by
    let next := if parent a then 24 else 28
    by_cases cond : parent a
    · rw [ite_eq_left cond]
      have H24 : Ready e a.preset 24 uB b := by
        rw [show 24 = next from (ite_eq_left cond).symm];exact HB
      obtain ⟨u28,f24,H28⟩ := setReg (s := b) H24 (by decide) (by unfold length;decide)
        (addi 7 10 224) (by cases a.preset <;> decide) (decode24 _ _ H24.board)
        (retireAddi _ _ H24.agree H24.board _ _ _) rfl 7 (addr (a.node+224)) (by decide) (by
          change cpuPut _ 7 (b.reg 10 + (224 : BitVec 12).signExtend 64) = _
          rw [base,show addr (a.node+224) = addr a.node + addr 224 from BitVec.ofNat_add ..];rfl)
        (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
      apply f24.pre
      apply copy he ha
      refine ⟨H28,?_,(putOther b 4 7 12 (addr (a.node+224)) (by decide)).trans ptr,?_⟩
      rw [src,ite_eq_left cond];exact putSelf b 4 7 _ (by decide)
      change Copied m a b.mem 0
      exact initial
    · rw [ite_eq_right cond]
      apply copy he ha
      refine ⟨?_,?_,ptr,initial⟩
      · rw [show 28 = next from (ite_eq_right cond).symm];exact HB
      · rw [src,ite_eq_right cond]
        exact payload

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
  have arg0 : s0.reg 10 = addr a.node := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.query := h.argRegs 1 (by simp [argsList])

  have arg2 : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])


  obtain ⟨u4,f0,H4⟩ := read ha H0 (by decide) (by unfold length;decide)
    11 a.query 16 0 a.fork (by rw [mem,Nat.add_zero,he.forkEq]) he.queryFit he.queryAligned
    ha.2.2.2.1 (fun _ hq => Or.inr hq) 5 (by decide) 0 (by rw [arg1];exact (BitVec.ofNat_add a.query 0).symm) (by decide)
    (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr a.fork)
  obtain ⟨u8,f4,H8⟩ := read (s := s4) ha H4 (by decide) (by unfold length;decide)
    11 a.query 16 8 a.full (by change u64At s0.mem _ = _;rw [mem,he.fullEq])
    he.queryFit (by have := he.queryAligned;omega)
    ha.2.2.2.1 (fun _ hq => Or.inr hq) 6 (by decide) 8
    (by rw [show s4.reg 11 = s0.reg 11 from putOther _ _ _ _ _ (by decide),arg1];exact (BitVec.ofNat_add a.query 8).symm)
    (by decide) (by cases a.preset <;> decide) (decode4 _ _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 6 (addr a.full)
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold length;decide)
    (addi 5 5 4089) (by cases a.preset <;> decide) (decode8 _ _ H8.board)
    (retireAddi _ _ H8.agree H8.board _ _ _) rfl 5 (addr a.fork - 7#64) (by decide) (by
      change cpuPut _ 5 (s8.reg 5 + (4089 : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [s8,s4,putOther,putSelf]
      rw [show (4089 : BitVec 12).signExtend 64 = -7#64 by decide,BitVec.sub_eq_add_neg])
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 5 (addr a.fork - 7#64)
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold length;decide)
    (alu 5 5 6 .OR) (by cases a.preset <;> decide) (decode12 _ _ H12.board)
    (retireOr _ _ H12.agree H12.board _ _ _) rfl 5 ((addr a.fork - 7#64) ||| addr a.full) (by decide) (by
      change cpuPut _ 5 (s12.reg 5 ||| s12.reg 6) = _
      simp (config := {decide := true}) only [s12,s8,putOther,putSelf])
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 5 ((addr a.fork - 7#64) ||| addr a.full)
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold length;decide)
    (addi 7 10 176) (by cases a.preset <;> decide) (decode16 _ _ H16.board)
    (retireAddi _ _ H16.agree H16.board _ _ _) rfl 7 (addr (a.node+176)) (by decide) (by
      change cpuPut _ 7 (s16.reg 10 + (176 : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [s16,s12,s8,s4,putOther,arg0,BitVec.ofNat_add]
      rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 7 (addr (a.node+176))

  let next := if parent a then 24 else 28
  have nz : s20.reg 5 ≠ s20.reg 0 ↔ ¬parent a := by
    rw [show s20.reg 5 = s16.reg 5 from putOther _ _ _ _ _ (by decide),
      show s16.reg 5 = (addr a.fork - 7#64) ||| addr a.full from putSelf _ _ _ _ (by decide)]
    exact not_congr (choose he)
  have cpu : cpuStep s20 (br 5 0 8 .BNE) = {s20 with pc := pcAt e next} := by
    change (if decide (s20.reg 5 ≠ s20.reg 0) then {s20 with pc := s20.pc + (8 : BitVec 13).signExtend 64}
      else cpuAdvance s20 4) = _
    simp only [decide_eq_true_eq,nz,next,ite_not]
    split
    · exact congrArg (fun pc => {s20 with pc := pc}) (advanceAt (s := s20) H20.pc 4)
    · have dest : s20.pc + (8 : BitVec 13).signExtend 64 = pcAt e 28 := by
        rw [H20.pc,pcAt,BitVec.add_assoc];rfl
      rw [dest]
  obtain ⟨uB,f20,HB⟩ := branch (s := s20) H20 (by decide) (by unfold length;decide) (br 5 0 8 .BNE)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board)
    (retireBne _ _ H20.agree H20.board 5 0 8 (by decide)
      (H20.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  let b := {s20 with pc := pcAt e next}
  have ptr : b.reg 12 = addr a.out := by
    change s20.reg 12 = _
    simp (config := {decide := true}) only [s20,s16,s12,s8,s4,putOther,arg2]
  have initial : Copied m a b.mem 0 := by
    change Copied m a s0.mem 0
    rw [mem];exact start m a
  have run : Runs e m a m0 s0 (footprint e m a) := by
    apply f0.pre
    apply f4.pre
    apply f8.pre
    apply f12.pre
    apply f16.pre
    apply f20.pre
    apply selectedCopy he ha HB ptr _ _ initial
    · change s20.reg 10 = _
      simp (config := {decide := true}) only [s20,s16,s12,s8,s4,putOther,arg0]
    · change s20.reg 7 = _
      exact putSelf _ _ _ _ (by decide)
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.NodeElHash
