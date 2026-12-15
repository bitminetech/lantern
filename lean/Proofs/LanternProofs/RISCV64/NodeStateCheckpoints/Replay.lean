import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.NodeStateCheckpoints.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeStateCheckpoints

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeStateCheckpoints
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n off : Nat) (mem : ∀ x, x+8 ≤ n → u64At s.mem (p+x) = u64At m (p+x))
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
    rw [ptr, read64Mem_eq_ofNat_u64At s.mem _ fit,mem off ok]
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 30 → r ≠ 17 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 30 ∧ r ≠ 17) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 136) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 136)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 30 → r ≠ 17 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 136)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 11 ∨ dst = 12 ∨ dst = 30 ∨ dst = 17)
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
    (even : k%2 = 0) (lim : k+4 ≤ 136)
    (base : Reg) (p n off : Nat) (mem : ∀ x, x+8 ≤ n → u64At s.mem (p+x) = u64At m (p+x))
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 11 ∨ rd = 12 ∨ rd = 30 ∨ rd = 17)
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
    (even : k%2 = 0) (lim : k+4 ≤ 136)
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


private theorem close (ha : admitted e m a) (h : Ready e p k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+2 ≤ 136) (room : k+4 ≤ 136 ∨ k%4 = 2)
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 136)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



private theorem finish (ha : admitted e m a) (h : Ready e p 132 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 132,quiet e 134] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 132 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode132 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 134 v b := by
    refine ⟨advanceAt (s := s) (i := 132) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5)
  have frag : Fragment e u s v b (quiet e 132) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode134 _ _ bd))


private theorem luiExec (m : SailMachine) (imm : BitVec 20) :
    (executeSupported (upper imm)).run m =
      .ok (.Retire_Success ()) (writeGpr m 17 ((imm ++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem retireUpper (m : SailMachine) (s : CPU)
    (h : Agrees canRead m s) (b : ScalarBoard m) (imm : BitVec 20) :
    Retired canRead m s 4 (upper imm) :=
  retireGpr h b 4 _ 17 _ (luiExec _ imm)


private structure Cursor (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (i pc : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a.preset pc u s
  base : s.reg 5 = addr (src a)
  out : s.reg 11 = addr a.out
  copied : Copied m a s.mem i

private theorem pair (ha : admitted e m a) (he : Entry m a)
    {i pc : Nat} (h : Cursor e m a i pc u s) (v : BitVec 12)
    (hv : v.signExtend 64 = addr i) (le : i+8 ≤ 120) (al : i % 8 = 0)
    (odd : pc % 2 = 0) (lim : pc+8 ≤ 136)
    (wide : isRVC (half a.preset pc) = false)
    (wide' : isRVC (half a.preset (pc+4)) = false)
    (dec : ∀ m, ScalarBoard m → Dec32 a.preset m pc (readAt 6 5 v))
    (enc : ∀ m, ScalarBoard m → Dec32 a.preset m (pc+4) (publish 6 11 v)) :
    ∃ u' s', Cursor e m a (i+8) (pc+8) u' s' ∧ ∀ l, Runs e m a u' s' l →
      Runs e m a u s (readLog e pc (src a + i) :: writeLog e (pc+4) (a.out + i) :: l) := by
  have H := h.ready
  obtain ⟨_,asrc,fit,adst⟩ := wordBounds he le al
  have ptr : s.reg 5 + v.signExtend 64 = addr (src a + i) := by
    rw [h.base,hv,← BitVec.ofNat_add]
  have hf : Fits (src a) 120 := by
    have := he.stateFit
    have := layout he
    unfold Fits src at *
    omega
  have sr : RAMWindow (addr (src a)) 120 := by
    rw [show addr (src a) = addr a.state + addr (offset a.preset) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset (layout he)
  obtain ⟨u1,step1,B⟩ := read ha H odd (by omega) 5 (src a) 120 i
    (fun _ l => equalWord he h.copied l) hf asrc sr (fun _ hh => sourceWithin he hh)
    6 le v ptr (by decide) wide (dec _ H.board)
  let val := u64At m (src a + i)
  let b := cpuPut (cpuAdvance s 4) 6 (addr val)
  have out : b.reg 11 + v.signExtend 64 = addr (a.out + i) := by
    rw [show b.reg 11 = s.reg 11 from putOther _ _ _ _ _ (by decide),h.out,hv,← BitVec.ofNat_add]
  have vr : b.reg 6 = addr val := putSelf _ _ _ _ (by decide)
  have wr : RAMWindow (addr (a.out + i)) 8 := by
    rw [show addr (a.out + i) = addr a.out + addr i from BitVec.ofNat_add ..]
    exact ha.2.2.2.offset le
  obtain ⟨u2,step2,C,w⟩ := write (s := b) ha B (by omega) lim 6 11 v (a.out + i) val out vr
    fit adst wr (GetCurrentEpoch.u64At_lt _ _) (allow le) wide' (enc _ B.board)
  have base : b.reg 5 = addr (src a) := (putOther _ _ _ _ _ (by decide)).trans h.base
  have dest : b.reg 11 = addr a.out := (putOther _ _ _ _ _ (by decide)).trans h.out
  exact ⟨u2,_,⟨C,base,dest,extend he h.copied le w⟩,fun _ tail => step1.pre (step2.pre tail)⟩


def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 ::
    quiet e 4 ::
    quiet e 8 ::
    readLog e 12 (src a + 0) ::
    writeLog e 16 (a.out + 0) ::
    readLog e 20 (src a + 8) ::
    writeLog e 24 (a.out + 8) ::
    readLog e 28 (src a + 16) ::
    writeLog e 32 (a.out + 16) ::
    readLog e 36 (src a + 24) ::
    writeLog e 40 (a.out + 24) ::
    readLog e 44 (src a + 32) ::
    writeLog e 48 (a.out + 32) ::
    readLog e 52 (src a + 40) ::
    writeLog e 56 (a.out + 40) ::
    readLog e 60 (src a + 48) ::
    writeLog e 64 (a.out + 48) ::
    readLog e 68 (src a + 56) ::
    writeLog e 72 (a.out + 56) ::
    readLog e 76 (src a + 64) ::
    writeLog e 80 (a.out + 64) ::
    readLog e 84 (src a + 72) ::
    writeLog e 88 (a.out + 72) ::
    readLog e 92 (src a + 80) ::
    writeLog e 96 (a.out + 80) ::
    readLog e 100 (src a + 88) ::
    writeLog e 104 (a.out + 88) ::
    readLog e 108 (src a + 96) ::
    writeLog e 112 (a.out + 96) ::
    readLog e 116 (src a + 104) ::
    writeLog e 120 (a.out + 104) ::
    readLog e 124 (src a + 112) ::
    writeLog e 128 (a.out + 112) ::
    [quiet e 132,quiet e 134]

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
  have arg1 : s0.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])
  obtain ⟨u0,step0,H4⟩ := setReg (s := s0) H0 (by decide) (by decide) (upper (if a.preset = .mainnet then 656 else 2))
    (by cases a.preset <;> decide) (decode0 _ _ H0.board) (retireUpper _ _ H0.agree H0.board _) rfl
    17 (addr ((if a.preset = .mainnet then 656 else 2)*4096)) (by decide) (by
      cases a.preset <;> rfl)
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s0 4) 17 (addr ((if a.preset = .mainnet then 656 else 2)*4096))
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by decide) (addi 17 17 (if a.preset = .mainnet then 368 else (-1168)))
    (by cases a.preset <;> decide) (decode4 _ _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    17 (addr (offset a.preset)) (by decide) (by
      change cpuPut _ 17 (s4.reg 17 + _) = _
      simp (config := {decide := true}) only [s4,putSelf]
      cases a.preset <;> rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 17 (addr (offset a.preset))
  obtain ⟨u8,step8,H12⟩ := setReg (s := s8) H8 (by decide) (by decide) (alu 5 10 17 .ADD)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board) (retireAdd _ _ H8.agree H8.board _ _ _) rfl
    5 (addr (src a)) (by decide) (by
      change cpuPut _ 5 (s8.reg 10 + s8.reg 17) = _
      simp (config := {decide := true}) only [s8,s4,putSelf,putOther,arg0,← BitVec.ofNat_add]
      rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 5 (addr (src a))
  have C0 : Cursor e m a 0 12 u8 s12 := by
    refine ⟨H12,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s12,putSelf]
    · simp (config := {decide := true}) only [s12,s8,s4,putSelf,putOther,arg1]
    · change Copied m a s0.mem 0
      rw [mem]
      exact start m a
  obtain ⟨v0,b0,C1,pair0⟩ := pair ha he C0 0 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode12 a.preset) (decode16 a.preset)
  obtain ⟨v1,b1,C2,pair1⟩ := pair ha he C1 8 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode20 a.preset) (decode24 a.preset)
  obtain ⟨v2,b2,C3,pair2⟩ := pair ha he C2 16 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode28 a.preset) (decode32 a.preset)
  obtain ⟨v3,b3,C4,pair3⟩ := pair ha he C3 24 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode36 a.preset) (decode40 a.preset)
  obtain ⟨v4,b4,C5,pair4⟩ := pair ha he C4 32 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode44 a.preset) (decode48 a.preset)
  obtain ⟨v5,b5,C6,pair5⟩ := pair ha he C5 40 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode52 a.preset) (decode56 a.preset)
  obtain ⟨v6,b6,C7,pair6⟩ := pair ha he C6 48 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode60 a.preset) (decode64 a.preset)
  obtain ⟨v7,b7,C8,pair7⟩ := pair ha he C7 56 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode68 a.preset) (decode72 a.preset)
  obtain ⟨v8,b8,C9,pair8⟩ := pair ha he C8 64 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode76 a.preset) (decode80 a.preset)
  obtain ⟨v9,b9,C10,pair9⟩ := pair ha he C9 72 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode84 a.preset) (decode88 a.preset)
  obtain ⟨v10,b10,C11,pair10⟩ := pair ha he C10 80 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode92 a.preset) (decode96 a.preset)
  obtain ⟨v11,b11,C12,pair11⟩ := pair ha he C11 88 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode100 a.preset) (decode104 a.preset)
  obtain ⟨v12,b12,C13,pair12⟩ := pair ha he C12 96 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode108 a.preset) (decode112 a.preset)
  obtain ⟨v13,b13,C14,pair13⟩ := pair ha he C13 104 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode116 a.preset) (decode120 a.preset)
  obtain ⟨v14,b14,C15,pair14⟩ := pair ha he C14 112 rfl (by decide) (by decide)
    (by decide) (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode124 a.preset) (decode128 a.preset)
  have whole : Runs e m a m0 s0 (footprint e m a) :=
    step0.pre (step4.pre (step8.pre (pair0 _ (pair1 _ (pair2 _ (pair3 _ (pair4 _ (pair5 _ (pair6 _ (pair7 _ (pair8 _ (pair9 _ (pair10 _ (pair11 _ (pair12 _ (pair13 _ (pair14 _ (finish ha C15.ready (after C15.copied)))))))))))))))))))
  obtain ⟨out,walk,ret,sys,ok⟩ := whole
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.NodeStateCheckpoints
