import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.NodePayloadParent.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodePayloadParent

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePayloadParent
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


private structure Ready (e : Env) (p : Variant) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 30 → r ≠ 17 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 30 ∧ r ≠ 17) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ length p) :
    s.pc.toNat % 2 = 0 := by
  have := fitsWindow p
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ length p)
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

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ length p)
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

private theorem read (ha : admitted e m a) (h : Ready e a.version k u s)
    (even : k%2 = 0) (lim : k+4 ≤ length a.version)
    (base : Reg) (p n off : Nat) (mem : ∀ x, x+8 ≤ n → u64At s.mem (p+x) = u64At m (p+x))
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 11 ∨ rd = 12 ∨ rd = 30 ∨ rd = 17)
    (wide : isRVC (half a.version k) = false) (dec : Dec32 a.version u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.version (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off mem hf al ram allowed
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
      have := fitsWindow a.version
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
    (evenK : k%2 = 0) (lim : k+2 ≤ length p) (room : k+4 ≤ windowBytes p ∨ k%4 = 2)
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

private theorem finish (valid : p ≠ .absent) (ha : admitted e m a) (h : Ready e p (60) u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e (60),quiet e (60+2)] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code (60) (by cases p <;> first | contradiction | decide) (by cases p <;> first | contradiction | decide) h.pc (by cases p <;> first | contradiction | decide)
    (cStatus 0) (by cases p <;> first | contradiction | decide) (decodeStatus _ valid _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p (60+2) v b := by
    refine ⟨advanceAt (s := s) (i := (60)) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5)
  have frag : Fragment e u s v b (quiet e (60)) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by cases p <;> first | contradiction | decide) (by cases p <;> first | contradiction | decide) (by cases p <;> first | contradiction | decide) (by cases p <;> first | contradiction | decide) (by rw [show 60+2 = length p-2 from (by cases p <;> first | contradiction | decide)];exact decodeReturn p _ bd))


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
  ready : Ready e a.version pc u s
  base : s.reg 5 = addr (src a)
  out : s.reg 11 = addr a.out
  copied : Copied m a s.mem i

private theorem pair (ok : a.version ≠ .absent) (ha : admitted e m a) (he : Entry m a)
    {i pc : Nat} (h : Cursor e m a i pc u s) (v w : BitVec 12)
    (hv : v.signExtend 64 = addr (field i)) (hw : w.signExtend 64 = addr i) (le : i+8 ≤ 40) (al : i % 8 = 0)
    (odd : pc % 2 = 0) (lim : pc+8 ≤ length a.version)
    (wide : isRVC (half a.version pc) = false)
    (wide' : isRVC (half a.version (pc+4)) = false)
    (dec : ∀ m, ScalarBoard m → Dec32 a.version m pc (readAt 6 5 v))
    (enc : ∀ m, ScalarBoard m → Dec32 a.version m (pc+4) (publish 6 11 w)) :
    ∃ u' s', Cursor e m a (i+8) (pc+8) u' s' ∧ ∀ l, Runs e m a u' s' l →
      Runs e m a u s (readLog e pc (src a + field i) :: writeLog e (pc+4) (a.out + i) :: l) := by
  have H := h.ready
  obtain ⟨_,asrc,fit,adst⟩ := wordBounds he ok le al
  have ptr : s.reg 5 + v.signExtend 64 = addr (src a + field i) := by
    rw [h.base,hv,← BitVec.ofNat_add]
  have hf := srcFit he ok
  have sr : RAMWindow (addr (src a)) 0x210 := by
    rw [show addr (src a) = addr a.state + addr a.relative from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset (he.room ok).2
  have mem (x : Nat) (hx : x+8 ≤ 0x210) : u64At s.mem (src a+x) = u64At m (src a+x) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply h.copied.frame
    apply disjoint he
    apply sourceWithin he ok
    unfold Fits at hf
    unfold Within
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨u1,step1,B⟩ := read ha H odd (by omega) 5 (src a) 0x210 (field i)
    mem hf asrc sr (fun _ hh => sourceWithin he ok hh)
    6 (limit le) v ptr (by decide) wide (dec _ H.board)
  let val := u64At m (src a + field i)
  let b := cpuPut (cpuAdvance s 4) 6 (addr val)
  have out : b.reg 11 + w.signExtend 64 = addr (a.out + i) := by
    rw [show b.reg 11 = s.reg 11 from putOther _ _ _ _ _ (by decide),h.out,hw,← BitVec.ofNat_add]
  have vr : b.reg 6 = addr val := putSelf _ _ _ _ (by decide)
  have wr : RAMWindow (addr (a.out + i)) 8 := by
    rw [show addr (a.out + i) = addr a.out + addr i from BitVec.ofNat_add ..]
    exact ha.2.2.2.offset le
  obtain ⟨u2,step2,C,w⟩ := write (s := b) ha B (by omega) lim 6 11 w (a.out + i) val out vr
    fit adst wr (GetCurrentEpoch.u64At_lt _ _) (allow le) wide' (enc _ B.board)
  have base : b.reg 5 = addr (src a) := (putOther _ _ _ _ _ (by decide)).trans h.base
  have dest : b.reg 11 = addr a.out := (putOther _ _ _ _ _ (by decide)).trans h.out
  exact ⟨u2,_,⟨C,base,dest,extend he h.copied al le w⟩,fun _ tail => step1.pre (step2.pre tail)⟩



def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  if a.version = .absent then [quiet e 0,quiet e 4] else
    quiet e 0 :: quiet e 4 :: quiet e 8 :: readLog e 12 (slot a) :: quiet e 16 ::
    readLog e 20 (src a + field 0) :: writeLog e 24 (a.out + 0) ::
    readLog e 28 (src a + field 8) :: writeLog e 32 (a.out + 8) ::
    readLog e 36 (src a + field 16) :: writeLog e 40 (a.out + 16) ::
    readLog e 44 (src a + field 24) :: writeLog e 48 (a.out + 24) ::
    readLog e 52 (src a + field 32) :: writeLog e 56 (a.out + 32) ::
    [quiet e 60,quiet e 62]

private theorem begin0 (p : Variant) (hp : p ≠ .absent) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 0 (upper (upperVal p)) := by
  cases p
  · contradiction
  · exact init0_1 m b
  · exact init0_2 m b

private theorem begin1 (p : Variant) (hp : p ≠ .absent) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 4 (addi 17 17 (lowerVal p)) := by
  cases p
  · contradiction
  · exact init1_1 m b
  · exact init1_2 m b

private theorem begin2 (p : Variant) (hp : p ≠ .absent) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 8 (alu 5 10 17 .ADD) := by
  cases p
  · contradiction
  · exact init2_1 m b
  · exact init2_2 m b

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
  have arg0 : s0.reg 10 = addr a.state := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])

  by_cases valid : a.version = .absent
  · rw [valid] at H0
    obtain ⟨v,st,H4⟩ := setReg (s := s0) H0 (by decide) (by decide) (addi 10 0 57)
      (by decide) (noHeader0 _ H0.board) (retireAddi _ _ H0.agree H0.board _ _ _) rfl
      10 (addr 57) (by decide) (by rfl)
      (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
    have ok : Post m a ((cpuPut (cpuAdvance s0 4) 10 (addr 57)).reg 10).toNat s0.mem := by
      rw [mem]; exact early valid
    have whole := st.pre (close ha H4 ok (by decide) (by decide) (by decide) (by decide) (decodeReturn .absent _ H4.board))
    obtain ⟨out,walk,ret,sys,ok⟩ := whole
    rw [show [quiet e 0, quiet e 4] = footprint e m a by rw [footprint,ite_eq_left valid]] at walk
    exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩
  obtain ⟨u0,step0,H4⟩ := setReg (s := s0) H0 (by decide) (by rw [length,ite_eq_right valid];omega) (upper (upperVal a.version))
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide) (begin0 _ valid _ H0.board) (retireUpper _ _ H0.agree H0.board _) rfl
    17 (addr ((upperVal a.version).toNat*4096)) (by decide) (by
      cases hp : a.version <;> first | exact (valid hp).elim | rfl)
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s0 4) 17 (addr ((upperVal a.version).toNat*4096))
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by rw [length,ite_eq_right valid];omega) (addi 17 17 (lowerVal a.version))
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide) (begin1 _ valid _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    17 (addr (offset a.version)) (by decide) (by
      change cpuPut _ 17 (s4.reg 17 + _) = _
      simp (config := {decide := true}) only [s4,putSelf]
      cases hp : a.version <;> first | exact (valid hp).elim | rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 17 (addr (offset a.version))
  obtain ⟨u8,step8,H12⟩ := setReg (s := s8) H8 (by decide) (by rw [length,ite_eq_right valid];omega) (alu 5 10 17 .ADD)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide) (begin2 _ valid _ H8.board) (retireAdd _ _ H8.agree H8.board _ _ _) rfl
    5 (addr (slot a)) (by decide) (by
      change cpuPut _ 5 (s8.reg 10 + s8.reg 17) = _
      simp (config := {decide := true}) only [s8,s4,putSelf,putOther,arg0,← BitVec.ofNat_add]
      rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)

  let s12 := cpuPut (cpuAdvance s8 4) 5 (addr (slot a))
  have loc : s12.reg 5 + (0#12).signExtend 64 = addr (a.state + offset a.version) := by
    rw [show s12.reg 5 = addr (slot a) from putSelf _ _ _ _ (by decide)]
    exact BitVec.add_zero _
  have al : (a.state + offset a.version) % 8 = 0 := by
    have := he.stateAligned
    have : offset a.version % 8 = 0 := by cases a.version <;> decide
    omega
  have eq : s12.mem = m := mem
  obtain ⟨u12,step12,H16⟩ := read (s := s12) ha H12 (by decide) (by rw [length,ite_eq_right valid];decide)
    5 a.state a.stateBytes (offset a.version) (by rw [eq];intros;rfl) he.stateFit al ha.2.2.1
    (fun _ hh => hh) 6 (slotRoom he valid) 0 loc (by decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version
        · exact (valid hp).elim
        · exact readSlot1 _ H12.board
        · exact readSlot2 _ H12.board)
  let s16 := cpuPut (cpuAdvance s12 4) 6 (addr (u64At m (slot a)))
  obtain ⟨u16,step16,H20⟩ := setReg (s := s16) H16 (by decide) (by rw [length,ite_eq_right valid];decide)
    (alu 5 10 6 .ADD)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version
        · exact (valid hp).elim
        · exact addPart1 _ H16.board
        · exact addPart2 _ H16.board)
    (retireAdd _ _ H16.agree H16.board _ _ _) rfl
    5 (addr (src a)) (by decide) (by
      change cpuPut _ 5 (s16.reg 10 + s16.reg 6) = _
      simp (config := {decide := true}) only [s16,s12,s8,s4,putSelf,putOther,arg0,← BitVec.ofNat_add,he.pointer valid]
      rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 5 (addr (src a))
  have C0 : Cursor e m a 0 20 u16 s20 := by
    refine ⟨H20,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s20,putSelf]
    · simp (config := {decide := true}) only [s20,s16,s12,s8,s4,putSelf,putOther,arg1]
    · change Copied m a s0.mem 0
      rw [mem]
      exact start m a
  obtain ⟨v0,b0,C1,pair0⟩ := pair valid ha he C0 416 0 rfl rfl (by decide) (by decide)
    (by decide) (by rw [length,ite_eq_right valid];decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | exact read0_1 | exact read0_2)
    (by cases hp : a.version <;> first | exact (valid hp).elim | exact store0_1 | exact store0_2)
  obtain ⟨v1,b1,C2,pair1⟩ := pair valid ha he C1 496 8 rfl rfl (by decide) (by decide)
    (by decide) (by rw [length,ite_eq_right valid];decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | exact read1_1 | exact read1_2)
    (by cases hp : a.version <;> first | exact (valid hp).elim | exact store1_1 | exact store1_2)
  obtain ⟨v2,b2,C3,pair2⟩ := pair valid ha he C2 504 16 rfl rfl (by decide) (by decide)
    (by decide) (by rw [length,ite_eq_right valid];decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | exact read2_1 | exact read2_2)
    (by cases hp : a.version <;> first | exact (valid hp).elim | exact store2_1 | exact store2_2)
  obtain ⟨v3,b3,C4,pair3⟩ := pair valid ha he C3 512 24 rfl rfl (by decide) (by decide)
    (by decide) (by rw [length,ite_eq_right valid];decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | exact read3_1 | exact read3_2)
    (by cases hp : a.version <;> first | exact (valid hp).elim | exact store3_1 | exact store3_2)
  obtain ⟨v4,b4,C5,pair4⟩ := pair valid ha he C4 520 32 rfl rfl (by decide) (by decide)
    (by decide) (by rw [length,ite_eq_right valid];decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | decide)
    (by cases hp : a.version <;> first | exact (valid hp).elim | exact read4_1 | exact read4_2)
    (by cases hp : a.version <;> first | exact (valid hp).elim | exact store4_1 | exact store4_2)

  have whole : Runs e m a m0 s0 (footprint e m a) := by
    rw [footprint,ite_eq_right valid]
    exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (pair0 _ (pair1 _ (pair2 _
      (pair3 _ (pair4 _ (finish valid ha C5.ready (after he valid C5.copied)))))))))))
  obtain ⟨out,walk,ret,sys,ok⟩ := whole
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.NodePayloadParent
