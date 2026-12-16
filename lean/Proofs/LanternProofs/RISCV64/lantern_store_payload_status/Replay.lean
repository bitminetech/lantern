import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_store_payload_status.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_store_payload_status

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StorePayloadStatus
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off)) :
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p + off)))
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
  have val : read64Mem s.mem (s.reg base + imm.signExtend 64) = addr (u64At s.mem (p + off)) := by
    rw [ptr, read64Mem_eq_ofNat_u64At s.mem _ fit]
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 30 → r ≠ 31 → r ≠ 28 → r ≠ 29 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 30 ∧ r ≠ 31 ∧ r ≠ 28 ∧ r ≠ 29) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 184) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 184)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 30 → r ≠ 31 → r ≠ 28 → r ≠ 29 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 184)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 30 ∨ dst = 31 ∨ dst = 28 ∨ dst = 29)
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
    (even : k%2 = 0) (lim : k+4 ≤ 184)
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 30 ∨ rd = 31 ∨ rd = 28 ∨ rd = 29)
    (wide : isRVC (half a.shape k) = false) (dec : Dec32 a.shape u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.shape (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e a.shape k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 184)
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
    (evenK : k%2 = 0) (lim : k+2 ≤ 184) (room : k+4 ≤ 184 ∨ k%4 = 2)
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 184)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



set_option maxHeartbeats 4000000
private theorem finish (ha : admitted e m a) (h : Ready e p 180 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 180,quiet e 182] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 180 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode180 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 182 v b := by
    refine ⟨advanceAt (s := s) (i := 180) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5)
  have frag : Fragment e u s v b (quiet e 180) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode182 _ _ bd))


private theorem closeWide (ha : admitted e m a) (h : Ready e p k u s)
    (ok : Post m a (s.reg 10).toNat s.mem)
    (evenK : k%2 = 0) (lim : k+4 ≤ 184)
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


private theorem retireBeq (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]


private theorem regMem (s : CPU) (m : Lantern.Reference.Memory) (r : Reg) :
    ({cpuAdvance s 4 with mem := m} : CPU).reg r = s.reg r := rfl

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]


def plan (e : Env) (a : Args) : Schedule (List Event) where
  done := writeLog e 160 a.out :: quiet e 164 :: quiet e 168 :: []
  unknown := quiet e 172 :: writeLog e 176 a.out :: quiet e 180 :: quiet e 182 :: []
  beginLog rest := readLog e 0 a.node :: readLog e 4 a.slot :: readLog e 8 (a.store+272) :: quiet e 12 :: rest
  checkRow i rest := readLog e 16 (a.store+264) :: quiet e 20 :: quiet e 24 :: quiet e 28 :: quiet e 32 :: readLog e 36 (cell a i) :: quiet e 40 :: quiet e 44 :: rest
  question rest := quiet e 48 :: rest
  other rest := quiet e 52 :: quiet e 56 :: rest
  valid rest := rest
  invalid i rest := writeLog e 60 (cell a i) :: quiet e 64 :: rest
  loop rest := quiet e 68 :: rest
  edge i rest := quiet e 72 :: quiet e 76 :: readLog e 80 (row a i+264) :: quiet e 84 :: quiet e 88 :: rest
  parentStatus i rest := quiet e 92 :: quiet e 96 :: readLog e 100 (cell a i) :: quiet e 104 :: rest
  ownStatus i rest := readLog e 108 (cell a i) :: quiet e 112 :: rest
  mark i rest := writeLog e 116 (cell a i) :: rest
  again rest := quiet e 120 :: quiet e 124 :: rest
  ascend i rest := writeLog e 128 (cell a i) :: readLog e 132 (row a i+264) :: quiet e 136 :: quiet e 140 :: rest
  ancestor i rest := quiet e 144 :: quiet e 148 :: readLog e 152 (cell a i) :: quiet e 156 :: rest

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := (plan e a).path m a



private theorem outPtr (ha : admitted e m a) (h : Ready e a.shape k u s) :
    s.reg 13 = addr a.out := (h.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList]))

private theorem done (ha : admitted e m a) (he : Entry m a) (h : Ready e a.shape 160 u s)
    (mem : Realizes m a (ref m a) s.mem) (v : verdict m a = 0) :
    Runs e m a u s (plan e a).done := by
  obtain ⟨_,step160,H164,w⟩ := write ha h (by decide) (by decide) 0 13 0 a.out (verdict m a)
    (by rw [outPtr ha h];exact BitVec.add_zero _) (by rw [v];rfl) he.outFits he.outAligned
    ha.2.2.2.2.2 (by rw [v];decide) (fun _ h => Or.inl h)
    (by cases a.shape <;> decide) (decode160 _ _ h.board)
  obtain ⟨_,step164,H168⟩ := setReg H164 (by decide) (by decide) (addi 10 0 0)
    (by cases a.shape <;> decide) (decode164 _ _ H164.board) (retireAddi _ _ H164.agree H164.board _ _ _) rfl
    10 0 (by decide) rfl (Event.mk.injEq .. |>.mpr ⟨H164.pc,H164.sp,rfl,rfl⟩)
  exact step160.pre (step164.pre (closeWide ha H168 (StorePayloadStatus.close he mem w)
    (by decide) (by decide) (by cases a.shape <;> decide) (decode168 _ _ H168.board)))

private theorem unknown (ha : admitted e m a) (he : Entry m a) (h : Ready e a.shape 172 u s)
    (mem : Realizes m a (ref m a) s.mem) (v : verdict m a = 33) :
    Runs e m a u s (plan e a).unknown := by
  obtain ⟨_,step172,H176⟩ := setReg h (by decide) (by decide) (addi 5 0 33)
    (by cases a.shape <;> decide) (decode172 _ _ h.board) (retireAddi _ _ h.agree h.board _ _ _) rfl
    5 (addr 33) (by decide) rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  obtain ⟨_,step176,H180,w⟩ := write ha H176 (by decide) (by decide) 5 13 0 a.out (verdict m a)
    (by rw [outPtr ha H176];exact BitVec.add_zero _) (by rw [v];rfl) he.outFits he.outAligned
    ha.2.2.2.2.2 (by rw [v];decide) (fun _ h => Or.inl h)
    (by cases a.shape <;> decide) (decode176 _ _ H176.board)
  exact step172.pre (step176.pre (finish ha H180 (StorePayloadStatus.close he mem w)))
private theorem writeNext (ha : admitted e m a) (h : Ready e a.shape k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 184)
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q)
    (wide : isRVC (half a.shape k) = false) (dec : Dec32 a.shape u k (publish src base off)) :

    ∃ v t, Fragment e u s v t (writeLog e k p) ∧ Ready e a.shape (k+4) v t ∧
       Write s.mem p val t.mem ∧ ∀ r, t.reg r = s.reg r := by
  obtain ⟨v,frag,ready,w⟩ := write ha h even lim src base off p val ptr value hf hal ram hv allow wide dec
  exact ⟨v,_,frag,ready,w,fun _ => rfl⟩

private theorem wordEq (i j : Nat) (hi : i < 2^64) (hj : j < 2^64) :
    addr i = addr j ↔ i = j := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

private theorem parentEq (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    addr (parent m a i) = -1#64 ↔ parent m a i = missing := by
  have lt : parent m a i < 2^64 := by
    unfold parent;split
    · exact SeenSize.u64At_lt ..
    · decide
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  rfl

private def Validate (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (n i : Nat) (σ : Flags) :=
  ∀ ⦃u : SailMachine⦄ ⦃s : CPU⦄, Ready e a.shape 128 u s → Realizes m a σ s.mem →
    s.reg 28 = addr (row a i) → s.reg 6 = addr (a.store+start) → s.reg 7 = addr a.shape.bytes →
    s.reg 31 = addr 2 → Runs e m a u s ((plan e a).up (parent m a) n i σ)


private theorem upParent (he : Entry m a) (ha : admitted e m a)
    (v : verdict m a = 0) (n i : Nat) (σ : Flags)
    (next : parent m a i < a.size) (lost : parent m a i ≠ missing)
    (correct : ref m a = if set σ i 0 (parent m a i) = 2 then
      validate (parent m a) n (parent m a i) (set σ i 0) else set σ i 0)
    (go : parent m a i ≠ missing → set σ i 0 (parent m a i) = 2 →
      Validate e m a n (parent m a i) (set σ i 0))
    {s144 : CPU} (H144 : Ready e a.shape 144 u s144)
    (mem132 : Realizes m a (set σ i 0) s144.mem)
    (idx : s144.reg 14 = addr (parent m a i)) (base : s144.reg 6 = addr (a.store+start))
    (strideReg : s144.reg 7 = addr a.shape.bytes) (two : s144.reg 31 = addr 2) :
    Runs e m a u s144 ((plan e a).ancestor (parent m a i)
      (if set σ i 0 (parent m a i) = 2 then
        (plan e a).up (parent m a) n (parent m a i) (set σ i 0) else (plan e a).done)) := by
  obtain ⟨u144,step144,H148⟩ := setReg (s := s144) H144 (by decide) (by decide) (productAt 14 28)
    (by cases a.shape <;> decide) (decode144 _ _ H144.board) (retireProduct _ _ H144.agree H144.board _ _) rfl
    28 (addr (parent m a i) * addr a.shape.bytes) (by decide) (by
      change cpuPut (cpuAdvance s144 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s144.reg 14) (s144.reg 7) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact]
      simp (config := {decide := true}) only [idx, putOther, putSelf, regPC, regMem, base, strideReg] <;> rfl)
    (ev := quiet e 144) (Event.mk.injEq .. |>.mpr ⟨H144.pc,H144.sp,rfl,rfl⟩)
  let s148 := cpuPut (cpuAdvance s144 4) 28 (addr (parent m a i) * addr a.shape.bytes)
  obtain ⟨u148,step148,H152⟩ := setReg (s := s148) H148 (by decide) (by decide) (alu 28 6 28 .ADD)
    (by cases a.shape <;> decide) (decode148 _ _ H148.board) (retireAdd _ _ H148.agree H148.board _ _ _) rfl
    28 (addr (row a (parent m a i))) (by decide) (by
      change cpuPut _ 28 (s148.reg 6 + s148.reg 28) = _
      simp (config := {decide := true}) only [s148, idx, putOther, putSelf, regPC, regMem, base, strideReg, rowAddr] <;> rfl)
    (ev := quiet e 148) (Event.mk.injEq .. |>.mpr ⟨H148.pc,H148.sp,rfl,rfl⟩)
  let s152 := cpuPut (cpuAdvance s148 4) 28 (addr (row a (parent m a i)))
  have ptr152 : s152.reg 28 = addr (row a (parent m a i)) := putSelf _ _ _ _ (by decide)
  obtain ⟨u152,step152,H156⟩ := read (s := s152) ha H152 (by decide) (by decide)
    28 a.store a.extent (offset a (parent m a i)+208) he.storeFit
    (by have := he.storeAligned;have := aligned a (parent m a i);omega) ha.2.2.1 (fun _ h => Or.inl h)
    29 (by have := bounds he next;omega) 208 (by
      rw [ptr152,← Nat.add_assoc];exact (show addr (row a (parent m a i)) + addr 208 = addr (row a (parent m a i) + 208) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode152 _ _ H152.board)
  have val152 : u64At s152.mem (a.store+(offset a (parent m a i)+208)) = set σ i 0 (parent m a i) := by
    rw [← Nat.add_assoc];exact mem132.read next
  rw [val152] at step152 H156
  rw [← Nat.add_assoc a.store (offset a (parent m a i)) 208] at step152
  let s156 := cpuPut (cpuAdvance s152 4) 29 (addr (set σ i 0 (parent m a i)))
  have flag156 : s156.reg 29 = s156.reg 31 ↔ set σ i 0 (parent m a i) = 2 := by
    simp (config := {decide := true}) only [s156, s152, s148, idx, putOther, putSelf, regPC, regMem, two, ne_eq, wordEq (set σ i 0 (parent m a i)) 2 ((mem132.1 _ next).1) (by decide)]
  have taken156 : s156.pc + (8164#13).signExtend 64 = pcAt e 128 := by
    rw [H156.pc,pcAt,BitVec.add_assoc];rfl
  have cpu156 : cpuStep s156 (br 29 31 8164 .BEQ) = {s156 with pc := pcAt e (if set σ i 0 (parent m a i) = 2 then 128 else 160)} := by
    change (if decide (s156.reg 29 = s156.reg 31) then {s156 with pc := s156.pc + (8164#13).signExtend 64} else cpuAdvance s156 4) = _
    simp only [decide_eq_true_eq,flag156,taken156]
    split <;> first | rfl | exact congrArg (fun p => {s156 with pc := p}) (advanceAt (s := s156) H156.pc 4)
  obtain ⟨u156,step156,H160⟩ := branch (s := s156) H156 (by decide) (by decide) (br 29 31 8164 .BEQ)
    (by cases a.shape <;> decide) (decode156 _ _ H156.board)
    (retireBeq _ s156 H156.agree H156.board 29 31 8164 (by decide) (H156.even (by decide) (by decide))) rfl _ cpu156 rfl
  generalize pcAt e (if set σ i 0 (parent m a i) = 2 then 128 else 160) = pc156 at step156 H160
  let s160 := {s156 with pc := pc156}
  change Ready e a.shape (if set σ i 0 (parent m a i) = 2 then 128 else 160) u156 s160 at H160
  by_cases yes : set σ i 0 (parent m a i) = 2
  case neg =>
    rw [ite_eq_right yes] at H160 correct ⊢
    exact step144.pre (step148.pre (step152.pre (step156.pre (done ha he H160 (correct.symm ▸ mem132) v))))
  rw [ite_eq_left yes] at H160 ⊢
  exact step144.pre (step148.pre (step152.pre (step156.pre (go lost yes H160 mem132
      (by simp (config := {decide := true}) only [s160, s156, s152, s148, idx, putOther, putSelf, regPC, regMem, base, strideReg, two] <;> rfl)
      (by simp (config := {decide := true}) only [s160, s156, s152, s148, idx, putOther, putSelf, regPC, regMem, base, strideReg, two] <;> rfl)
      (by simp (config := {decide := true}) only [s160, s156, s152, s148, idx, putOther, putSelf, regPC, regMem, base, strideReg, two] <;> rfl)
      (by simp (config := {decide := true}) only [s160, s156, s152, s148, idx, putOther, putSelf, regPC, regMem, base, strideReg, two] <;> rfl)))))

private theorem upStep (he : Entry m a) (ha : admitted e m a)
    (v : verdict m a = 0) (n i : Nat) (σ : Flags) (live : i < a.size)
    (correct : ref m a = validate (parent m a) (n+1) i σ)
    (go : parent m a i ≠ missing → set σ i 0 (parent m a i) = 2 →
      Validate e m a n (parent m a i) (set σ i 0)) :
    Validate e m a (n+1) i σ := by
  intro u s128 H128 mem ptr base strideReg two
  rw [Schedule.up]
  rw [validate] at correct
  obtain ⟨u128,s132,step128,H132,w128,keep132⟩ := writeNext (s := s128) ha H128 (by decide) (by decide) 0 28 208 (cell a i) 0
    (by rw [ptr,cell,show addr (row a i+208) = addr (row a i) + addr 208 from BitVec.ofNat_add ..];rfl) (rfl) (cellFit he live) (cellAligned he i)
    (by
      change RAMWindow (addr (a.store + offset a i + 208)) 8
      rw [Nat.add_assoc,show addr (a.store + (offset a i+208)) = addr a.store + addr (offset a i+208) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by have := bounds he live;omega))
    (by decide) (fun _ h => Or.inr ⟨i,live,h⟩)
    (by cases a.shape <;> decide) (decode128 _ _ H128.board)
  have mem132 := mem.put he live w128
  have ptr132 : s132.reg 28 = addr (row a i) := (keep132 28).trans ptr
  obtain ⟨u132,step132,H136⟩ := read (s := s132) ha H132 (by decide) (by decide)
    28 a.store a.extent (offset a i+264) he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    14 (by have := bounds he live;omega) 264 (by
      rw [ptr132,← Nat.add_assoc];exact (show addr (row a i) + addr 264 = addr (row a i + 264) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode132 _ _ H132.board)
  have val132 : u64At s132.mem (a.store+(offset a i+264)) = parent m a i := by
    rw [← Nat.add_assoc];exact mem132.link he live
  rw [val132] at step132 H136
  rw [← Nat.add_assoc a.store (offset a i) 264] at step132
  let s136 := cpuPut (cpuAdvance s132 4) 14 (addr (parent m a i))
  obtain ⟨u136,step136,H140⟩ := setReg (s := s136) H136 (by decide) (by decide) (addi 16 0 4095)
    (by cases a.shape <;> decide) (decode136 _ _ H136.board) (retireAddi _ _ H136.agree H136.board _ _ _) rfl
    16 (-1#64) (by decide) (by change cpuPut _ 16 (0#64+(4095#12).signExtend 64) = _;rw [BitVec.zero_add, show (4095#12).signExtend 64 = -1#64 by decide])
    (ev := quiet e 136) (Event.mk.injEq .. |>.mpr ⟨H136.pc,H136.sp,rfl,rfl⟩)
  let s140 := cpuPut (cpuAdvance s136 4) 16 (-1#64)
  have flag140 : s140.reg 14 = s140.reg 16 ↔ parent m a i = missing := by
    simp (config := {decide := true}) only [s140, s136, putOther, putSelf, regPC, regMem, parentEq]
  have taken140 : s140.pc + (20#13).signExtend 64 = pcAt e 160 := by
    rw [H140.pc,pcAt,BitVec.add_assoc];rfl
  have cpu140 : cpuStep s140 (br 14 16 20 .BEQ) = {s140 with pc := pcAt e (if parent m a i = missing then 160 else 144)} := by
    change (if decide (s140.reg 14 = s140.reg 16) then {s140 with pc := s140.pc + (20#13).signExtend 64} else cpuAdvance s140 4) = _
    simp only [decide_eq_true_eq,flag140,taken140]
    split <;> first | rfl | exact congrArg (fun p => {s140 with pc := p}) (advanceAt (s := s140) H140.pc 4)
  obtain ⟨u140,step140,H144⟩ := branch (s := s140) H140 (by decide) (by decide) (br 14 16 20 .BEQ)
    (by cases a.shape <;> decide) (decode140 _ _ H140.board)
    (retireBeq _ s140 H140.agree H140.board 14 16 20 (by decide) (H140.even (by decide) (by decide))) rfl _ cpu140 rfl
  generalize pcAt e (if parent m a i = missing then 160 else 144) = pc140 at step140 H144
  let s144 := {s140 with pc := pc140}
  change Ready e a.shape (if parent m a i = missing then 160 else 144) u140 s144 at H144
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_left lost] at H144 correct ⊢
    exact step128.pre (step132.pre (step136.pre (step140.pre (done ha he H144 (correct.symm ▸ mem132) v))))
  rw [ite_eq_right lost] at H144 correct ⊢
  have next := Nat.lt_trans ((he.order i live).resolve_left lost) live
  exact step128.pre (step132.pre (step136.pre (step140.pre (upParent he ha v n i σ next lost correct go H144 mem132
      (by simp (config := {decide := true}) only [s144, s140, s136, putOther, putSelf, regPC, regMem, keep132, base, strideReg, two] <;> rfl)
      (by simp (config := {decide := true}) only [s144, s140, s136, putOther, putSelf, regPC, regMem, keep132, base, strideReg, two] <;> rfl)
      (by simp (config := {decide := true}) only [s144, s140, s136, putOther, putSelf, regPC, regMem, keep132, base, strideReg, two] <;> rfl)
      (by simp (config := {decide := true}) only [s144, s140, s136, putOther, putSelf, regPC, regMem, keep132, base, strideReg, two] <;> rfl)))))

private theorem up (he : Entry m a) (ha : admitted e m a)
    (v : verdict m a = 0) (n i : Nat) (σ : Flags) (live : i < a.size) (cap : i < n)
    (correct : ref m a = validate (parent m a) n i σ) : Validate e m a n i σ := by
  induction n generalizing i σ with
  | zero => omega
  | succ n ih =>
    apply upStep he ha v n i σ live correct
    intro edge yes
    have lt := (he.order i live).resolve_left edge
    exact ih _ _ (Nat.lt_trans lt live) (by omega)
      (by rw [correct,validate,ite_eq_right edge,ite_eq_left yes])

private def Down (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (n i : Nat) (σ : Flags) :=
  ∀ ⦃u : SailMachine⦄ ⦃s : CPU⦄, Ready e a.shape 68 u s → Realizes m a σ s.mem →
    s.reg 14 = addr i → s.reg 5 = addr a.size → s.reg 6 = addr (a.store+start) →
    s.reg 7 = addr a.shape.bytes → s.reg 30 = addr 1 → s.reg 31 = addr 2 →
      Runs e m a u s ((plan e a).down (parent m a) n i σ)

private theorem nextRow (n i : Nat) (σ : Flags)
    (go : Down e m a n (i+1) σ)
    {s120 : CPU} (H120 : Ready e a.shape 120 u s120) (mem : Realizes m a σ s120.mem)
    (idx : s120.reg 14 = addr i) (count : s120.reg 5 = addr a.size)
    (base : s120.reg 6 = addr (a.store+start)) (strideReg : s120.reg 7 = addr a.shape.bytes)
    (one : s120.reg 30 = addr 1) (two : s120.reg 31 = addr 2) :
    Runs e m a u s120 ((plan e a).again ((plan e a).down (parent m a) n (i+1) σ)) := by
  obtain ⟨u120,step120,H124⟩ := setReg (s := s120) H120 (by decide) (by decide) (addi 14 14 1)
    (by cases a.shape <;> decide) (decode120 _ _ H120.board) (retireAddi _ _ H120.agree H120.board _ _ _) rfl
    14 (addr (i+1)) (by decide) (by
      change cpuPut _ 14 (s120.reg 14 + addr 1) = _
      simp (config := {decide := true}) only [putOther, putSelf, regPC, regMem, idx, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  let s124 := cpuPut (cpuAdvance s120 4) 14 (addr (i+1))
  have cpu124 : cpuStep s124 (br 0 0 8136 .BEQ) = {s124 with pc := pcAt e 68} := by
    change {s124 with pc := s124.pc + (8136#13).signExtend 64} = _
    rw [H124.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨u124,step124,H128⟩ := branch (s := s124) H124 (by decide) (by decide) (br 0 0 8136 .BEQ)
    (by cases a.shape <;> decide) (decode124 _ _ H124.board)
    (retireBeq _ s124 H124.agree H124.board 0 0 8136 (by decide) (H124.even (by decide) (by decide))) rfl _ cpu124 rfl
  let s128 := {s124 with pc := pcAt e 68}
  exact step120.pre (step124.pre (go (s := s128) H128 mem
      (by simp (config := {decide := true}) only [s128, s124, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s128, s124, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s128, s124, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s128, s124, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s128, s124, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s128, s124, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)))

private theorem downOwn (ha : admitted e m a) (he : Entry m a) (n i : Nat) (σ : Flags)
    (live : i < a.size) (go : Down e m a n (i+1) (propagate (parent m a) σ i))

    {s108 : CPU} (H108 : Ready e a.shape 108 u s108) (mem : Realizes m a σ s108.mem)
    (idx : s108.reg 14 = addr i) (count : s108.reg 5 = addr a.size)
    (base : s108.reg 6 = addr (a.store+start)) (strideReg : s108.reg 7 = addr a.shape.bytes)
    (one : s108.reg 30 = addr 1) (two : s108.reg 31 = addr 2)
    (ptr : s108.reg 28 = addr (row a i))
    (lost : parent m a i ≠ missing) (bad : σ (parent m a i) = 1) :
    Runs e m a u s108 ((plan e a).ownStatus i
      (if σ i = 2 then (plan e a).mark i ((plan e a).again
        ((plan e a).down (parent m a) n (i+1) (propagate (parent m a) σ i)))
       else (plan e a).again ((plan e a).down (parent m a) n (i+1) (propagate (parent m a) σ i)))) := by
  have ptr108 := ptr
  obtain ⟨u108,step108,H112⟩ := read (s := s108) ha H108 (by decide) (by decide)
    28 a.store a.extent (offset a i+208) he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    29 (by have := bounds he live;omega) 208 (by
      rw [ptr108,← Nat.add_assoc];exact (show addr (row a i) + addr 208 = addr (row a i + 208) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode108 _ _ H108.board)
  have val108 : u64At s108.mem (a.store+(offset a i+208)) = σ i := by
    rw [← Nat.add_assoc];exact mem.read live
  rw [val108] at step108 H112
  rw [← Nat.add_assoc a.store (offset a i) 208] at step108
  let s112 := cpuPut (cpuAdvance s108 4) 29 (addr (σ i))
  have flag112 : s112.reg 29 ≠ s112.reg 31 ↔ σ i ≠ 2 := by
    simp (config := {decide := true}) only [s112, putOther, putSelf, regPC, regMem, two, ne_eq, wordEq (σ i) 2 ((mem.1 _ live).1) (by decide)]
  have taken112 : s112.pc + (8#13).signExtend 64 = pcAt e 120 := by
    rw [H112.pc,pcAt,BitVec.add_assoc];rfl
  have cpu112 : cpuStep s112 (br 29 31 8 .BNE) = {s112 with pc := pcAt e (if σ i ≠ 2 then 120 else 116)} := by
    change (if decide (s112.reg 29 ≠ s112.reg 31) then {s112 with pc := s112.pc + (8#13).signExtend 64} else cpuAdvance s112 4) = _
    simp only [decide_eq_true_eq,flag112,taken112]
    split <;> first | rfl | exact congrArg (fun p => {s112 with pc := p}) (advanceAt (s := s112) H112.pc 4)
  obtain ⟨u112,step112,H116⟩ := branch (s := s112) H112 (by decide) (by decide) (br 29 31 8 .BNE)
    (by cases a.shape <;> decide) (decode112 _ _ H112.board)
    (retireBne _ s112 H112.agree H112.board 29 31 8 (by decide) (H112.even (by decide) (by decide))) rfl _ cpu112 rfl
  generalize pcAt e (if σ i ≠ 2 then 120 else 116) = pc112 at step112 H116
  let s116 := {s112 with pc := pc112}
  change Ready e a.shape (if σ i ≠ 2 then 120 else 116) u112 s116 at H116
  by_cases pending : σ i = 2
  case neg =>
    rw [ite_eq_left pending] at H116
    rw [ite_eq_right pending]
    have same : propagate (parent m a) σ i = σ := by rw [propagate,ite_eq_right lost,ite_eq_left bad,ite_eq_right pending]
    have out : Realizes m a (propagate (parent m a) σ i) s116.mem := by rw [same];exact mem
    exact step108.pre (step112.pre (nextRow n i _ go H116 out
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)))
  rw [ite_eq_right (fun h => h pending)] at H116
  rw [ite_eq_left pending]
  have ptr116 : s116.reg 28 = addr (row a i) := by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, ptr] <;> rfl
  obtain ⟨u116,s120,step116,H120,w116,keep120⟩ := writeNext (s := s116) ha H116 (by decide) (by decide) 30 28 208 (cell a i) 1
    (by rw [ptr116,cell,show addr (row a i+208) = addr (row a i) + addr 208 from BitVec.ofNat_add ..];rfl) (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, one] <;> rfl) (cellFit he live) (cellAligned he i)
    (by
      change RAMWindow (addr (a.store + offset a i + 208)) 8
      rw [Nat.add_assoc,show addr (a.store + (offset a i+208)) = addr a.store + addr (offset a i+208) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by have := bounds he live;omega))
    (by decide) (fun _ h => Or.inr ⟨i,live,h⟩)
    (by cases a.shape <;> decide) (decode116 _ _ H116.board)
  have mem120 := mem.put he live w116
  have out : Realizes m a (propagate (parent m a) σ i) s120.mem := by
    rw [propagate,ite_eq_right lost,ite_eq_left bad,ite_eq_left pending]
    exact mem120
  exact step108.pre (step112.pre (step116.pre (nextRow n i _ go H120 out
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, keep120, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, keep120, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, keep120, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, keep120, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, keep120, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC, regMem, keep120, idx, count, base, strideReg, one, two] <;> rfl))))

private theorem downParent (ha : admitted e m a) (he : Entry m a) (n i : Nat) (σ : Flags)
    (live : i < a.size) (go : Down e m a n (i+1) (propagate (parent m a) σ i))

    {s92 : CPU} (H92 : Ready e a.shape 92 u s92) (mem : Realizes m a σ s92.mem)
    (idx : s92.reg 14 = addr i) (count : s92.reg 5 = addr a.size)
    (base : s92.reg 6 = addr (a.store+start)) (strideReg : s92.reg 7 = addr a.shape.bytes)
    (one : s92.reg 30 = addr 1) (two : s92.reg 31 = addr 2)
    (ptr : s92.reg 28 = addr (row a i))
    (parentReg : s92.reg 29 = addr (parent m a i)) (lost : parent m a i ≠ missing) :
    Runs e m a u s92 ((plan e a).parentStatus (parent m a i)
      (if σ (parent m a i) = 1 then (plan e a).ownStatus i
        (if σ i = 2 then (plan e a).mark i ((plan e a).again
          ((plan e a).down (parent m a) n (i+1) (propagate (parent m a) σ i)))
         else (plan e a).again ((plan e a).down (parent m a) n (i+1) (propagate (parent m a) σ i)))
       else (plan e a).again ((plan e a).down (parent m a) n (i+1) (propagate (parent m a) σ i)))) := by
  have lp := Nat.lt_trans ((he.order i live).resolve_left lost) live
  obtain ⟨u92,step92,H96⟩ := setReg (s := s92) H92 (by decide) (by decide) (productAt 29 29)
    (by cases a.shape <;> decide) (decode92 _ _ H92.board) (retireProduct _ _ H92.agree H92.board _ _) rfl
    29 (addr (parent m a i) * addr a.shape.bytes) (by decide) (by
      change cpuPut (cpuAdvance s92 4) 29 (mult_to_bits_half (l := 64) .Signed .Signed (s92.reg 29) (s92.reg 7) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact]
      simp (config := {decide := true}) only [putOther, putSelf, regPC, regMem, base, strideReg, parentReg] <;> rfl)
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 29 (addr (parent m a i) * addr a.shape.bytes)
  obtain ⟨u96,step96,H100⟩ := setReg (s := s96) H96 (by decide) (by decide) (alu 29 6 29 .ADD)
    (by cases a.shape <;> decide) (decode96 _ _ H96.board) (retireAdd _ _ H96.agree H96.board _ _ _) rfl
    29 (addr (row a (parent m a i))) (by decide) (by
      change cpuPut _ 29 (s96.reg 6 + s96.reg 29) = _
      simp (config := {decide := true}) only [s96, putOther, putSelf, regPC, regMem, base, strideReg, parentReg, rowAddr] <;> rfl)
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 29 (addr (row a (parent m a i)))
  have ptr100 : s100.reg 29 = addr (row a (parent m a i)) := putSelf _ _ _ _ (by decide)
  obtain ⟨u100,step100,H104⟩ := read (s := s100) ha H100 (by decide) (by decide)
    29 a.store a.extent (offset a (parent m a i)+208) he.storeFit
    (by have := he.storeAligned;have := aligned a (parent m a i);omega) ha.2.2.1 (fun _ h => Or.inl h)
    29 (by have := bounds he lp;omega) 208 (by
      rw [ptr100,← Nat.add_assoc];exact (show addr (row a (parent m a i)) + addr 208 = addr (row a (parent m a i) + 208) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode100 _ _ H100.board)
  have val100 : u64At s100.mem (a.store+(offset a (parent m a i)+208)) = σ (parent m a i) := by
    rw [← Nat.add_assoc];exact mem.read lp
  rw [val100] at step100 H104
  rw [← Nat.add_assoc a.store (offset a (parent m a i)) 208] at step100
  let s104 := cpuPut (cpuAdvance s100 4) 29 (addr (σ (parent m a i)))
  have flag104 : s104.reg 29 ≠ s104.reg 30 ↔ σ (parent m a i) ≠ 1 := by
    simp (config := {decide := true}) only [s104, s100, s96, putOther, putSelf, regPC, regMem, one, ne_eq, wordEq (σ (parent m a i)) 1 ((mem.1 _ lp).1) (by decide)]
  have taken104 : s104.pc + (16#13).signExtend 64 = pcAt e 120 := by
    rw [H104.pc,pcAt,BitVec.add_assoc];rfl
  have cpu104 : cpuStep s104 (br 29 30 16 .BNE) = {s104 with pc := pcAt e (if σ (parent m a i) ≠ 1 then 120 else 108)} := by
    change (if decide (s104.reg 29 ≠ s104.reg 30) then {s104 with pc := s104.pc + (16#13).signExtend 64} else cpuAdvance s104 4) = _
    simp only [decide_eq_true_eq,flag104,taken104]
    split <;> first | rfl | exact congrArg (fun p => {s104 with pc := p}) (advanceAt (s := s104) H104.pc 4)
  obtain ⟨u104,step104,H108⟩ := branch (s := s104) H104 (by decide) (by decide) (br 29 30 16 .BNE)
    (by cases a.shape <;> decide) (decode104 _ _ H104.board)
    (retireBne _ s104 H104.agree H104.board 29 30 16 (by decide) (H104.even (by decide) (by decide))) rfl _ cpu104 rfl
  generalize pcAt e (if σ (parent m a i) ≠ 1 then 120 else 108) = pc104 at step104 H108
  let s108 := {s104 with pc := pc104}
  change Ready e a.shape (if σ (parent m a i) ≠ 1 then 120 else 108) u104 s108 at H108
  by_cases bad : σ (parent m a i) = 1
  case neg =>
    rw [ite_eq_left bad] at H108
    rw [ite_eq_right bad]
    have same : propagate (parent m a) σ i = σ := by rw [propagate,ite_eq_right lost,ite_eq_right bad]
    have out : Realizes m a (propagate (parent m a) σ i) s108.mem := by rw [same];exact mem
    exact step92.pre (step96.pre (step100.pre (step104.pre (nextRow n i _ go H108 out
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)))))
  rw [ite_eq_right (fun h => h bad)] at H108
  rw [ite_eq_left bad]
  exact step92.pre (step96.pre (step100.pre (step104.pre (downOwn ha he n i σ live go H108 mem
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, ptr, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, ptr, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, ptr, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, ptr, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, ptr, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, ptr, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, regMem, ptr, idx, count, base, strideReg, one, two] <;> rfl) lost bad))))

private theorem downStep (ha : admitted e m a) (he : Entry m a) (n i : Nat) (σ : Flags)
    (live : i < a.size) (go : Down e m a n (i+1) (propagate (parent m a) σ i))
    : Down e m a (n+1) i σ := by
  intro u s68 H68 mem idx count base strideReg one two
  rw [Schedule.down]
  have flag68 : (s68.reg 5).toNat ≤ (s68.reg 14).toNat ↔ ¬ i < a.size := by
    simp (config := {decide := true}) only [putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sizeBound he), Nat.mod_eq_of_lt (show i < 2^64 from Nat.lt_trans live (sizeBound he)), Nat.not_lt]
  have taken68 : s68.pc + (92#13).signExtend 64 = pcAt e 160 := by
    rw [H68.pc,pcAt,BitVec.add_assoc];rfl
  have cpu68 : cpuStep s68 (br 14 5 92 .BGEU) = {s68 with pc := pcAt e (if ¬ i < a.size then 160 else 72)} := by
    change (if decide ((s68.reg 5).toNat ≤ (s68.reg 14).toNat) then {s68 with pc := s68.pc + (92#13).signExtend 64} else cpuAdvance s68 4) = _
    simp only [decide_eq_true_eq,flag68,taken68]
    split <;> first | rfl | exact congrArg (fun p => {s68 with pc := p}) (advanceAt (s := s68) H68.pc 4)
  obtain ⟨u68,step68,H72⟩ := branch (s := s68) H68 (by decide) (by decide) (br 14 5 92 .BGEU)
    (by cases a.shape <;> decide) (decode68 _ _ H68.board)
    (retireBgeu _ s68 H68.agree H68.board 14 5 92 (by decide) (H68.even (by decide) (by decide))) rfl _ cpu68 rfl
  generalize pcAt e (if ¬ i < a.size then 160 else 72) = pc68 at step68 H72
  let s72 := {s68 with pc := pc68}
  change Ready e a.shape (if ¬ i < a.size then 160 else 72) u68 s72 at H72
  rw [ite_eq_right (fun h => h live)] at H72
  obtain ⟨u72,step72,H76⟩ := setReg (s := s72) H72 (by decide) (by decide) (productAt 14 28)
    (by cases a.shape <;> decide) (decode72 _ _ H72.board) (retireProduct _ _ H72.agree H72.board _ _) rfl
    28 (addr i * addr a.shape.bytes) (by decide) (by
      change cpuPut (cpuAdvance s72 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s72.reg 14) (s72.reg 7) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact]
      simp (config := {decide := true}) only [s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 28 (addr i * addr a.shape.bytes)
  obtain ⟨u76,step76,H80⟩ := setReg (s := s76) H76 (by decide) (by decide) (alu 28 6 28 .ADD)
    (by cases a.shape <;> decide) (decode76 _ _ H76.board) (retireAdd _ _ H76.agree H76.board _ _ _) rfl
    28 (addr (row a i)) (by decide) (by
      change cpuPut _ 28 (s76.reg 6 + s76.reg 28) = _
      simp (config := {decide := true}) only [s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two, rowAddr] <;> rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 28 (addr (row a i))
  have ptr80 : s80.reg 28 = addr (row a i) := putSelf _ _ _ _ (by decide)
  obtain ⟨u80,step80,H84⟩ := read (s := s80) ha H80 (by decide) (by decide)
    28 a.store a.extent (offset a i+264) he.storeFit
    (by have := he.storeAligned;have := aligned a i;omega) ha.2.2.1 (fun _ h => Or.inl h)
    29 (by have := bounds he live;omega) 264 (by
      rw [ptr80,← Nat.add_assoc];exact (show addr (row a i) + addr 264 = addr (row a i + 264) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode80 _ _ H80.board)
  have val80 : u64At s80.mem (a.store+(offset a i+264)) = parent m a i := by
    rw [← Nat.add_assoc];exact mem.link he live
  rw [val80] at step80 H84
  rw [← Nat.add_assoc a.store (offset a i) 264] at step80
  let s84 := cpuPut (cpuAdvance s80 4) 29 (addr (parent m a i))
  obtain ⟨u84,step84,H88⟩ := setReg (s := s84) H84 (by decide) (by decide) (addi 16 0 4095)
    (by cases a.shape <;> decide) (decode84 _ _ H84.board) (retireAddi _ _ H84.agree H84.board _ _ _) rfl
    16 (-1#64) (by decide) (by change cpuPut _ 16 (0#64+(4095#12).signExtend 64) = _;rw [BitVec.zero_add, show (4095#12).signExtend 64 = -1#64 by decide])
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 16 (-1#64)
  have flag88 : s88.reg 29 = s88.reg 16 ↔ parent m a i = missing := by
    simp (config := {decide := true}) only [s88, s84, putOther, putSelf, regPC, regMem, parentEq]
  have taken88 : s88.pc + (32#13).signExtend 64 = pcAt e 120 := by
    rw [H88.pc,pcAt,BitVec.add_assoc];rfl
  have cpu88 : cpuStep s88 (br 29 16 32 .BEQ) = {s88 with pc := pcAt e (if parent m a i = missing then 120 else 92)} := by
    change (if decide (s88.reg 29 = s88.reg 16) then {s88 with pc := s88.pc + (32#13).signExtend 64} else cpuAdvance s88 4) = _
    simp only [decide_eq_true_eq,flag88,taken88]
    split <;> first | rfl | exact congrArg (fun p => {s88 with pc := p}) (advanceAt (s := s88) H88.pc 4)
  obtain ⟨u88,step88,H92⟩ := branch (s := s88) H88 (by decide) (by decide) (br 29 16 32 .BEQ)
    (by cases a.shape <;> decide) (decode88 _ _ H88.board)
    (retireBeq _ s88 H88.agree H88.board 29 16 32 (by decide) (H88.even (by decide) (by decide))) rfl _ cpu88 rfl
  generalize pcAt e (if parent m a i = missing then 120 else 92) = pc88 at step88 H92
  let s92 := {s88 with pc := pc88}
  change Ready e a.shape (if parent m a i = missing then 120 else 92) u88 s92 at H92
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_left lost] at H92 ⊢
    have same : propagate (parent m a) σ i = σ := by rw [propagate,ite_eq_left lost]
    have out : Realizes m a (propagate (parent m a) σ i) s92.mem := by rw [same];exact mem
    exact step68.pre (step72.pre (step76.pre (step80.pre (step84.pre (step88.pre (nextRow n i _ go H92 out
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)))))))
  rw [ite_eq_right lost] at H92 ⊢
  exact step68.pre (step72.pre (step76.pre (step80.pre (step84.pre (step88.pre (downParent ha he n i σ live go H92 mem
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two] <;> rfl) lost))))))

private theorem down (he : Entry m a) (ha : admitted e m a) (v : verdict m a = 0)
    (n i : Nat) (σ : Flags) (size : i+n = a.size)
    (correct : ref m a = invalidate (parent m a) n i σ) : Down e m a n i σ := by
  induction n generalizing i σ with
  | succ n ih =>
    apply downStep ha he n i σ (by omega)
    exact ih _ _ (by omega) correct
  | zero =>
    intro u s68 H68 mem idx count base strideReg one two
    rw [Schedule.down]
    rw [invalidate] at correct
    have ge : ¬ i < a.size := by omega
    have flag68 : (s68.reg 5).toNat ≤ (s68.reg 14).toNat ↔ ¬ i < a.size := by
      simp (config := {decide := true}) only [putOther, putSelf, regPC, regMem, idx, count, base, strideReg, one, two, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sizeBound he), Nat.mod_eq_of_lt (show i < 2^64 from by have := sizeBound he;omega), Nat.not_lt]
    have taken68 : s68.pc + (92#13).signExtend 64 = pcAt e 160 := by
      rw [H68.pc,pcAt,BitVec.add_assoc];rfl
    have cpu68 : cpuStep s68 (br 14 5 92 .BGEU) = {s68 with pc := pcAt e (if ¬ i < a.size then 160 else 72)} := by
      change (if decide ((s68.reg 5).toNat ≤ (s68.reg 14).toNat) then {s68 with pc := s68.pc + (92#13).signExtend 64} else cpuAdvance s68 4) = _
      simp only [decide_eq_true_eq,flag68,taken68]
      split <;> first | rfl | exact congrArg (fun p => {s68 with pc := p}) (advanceAt (s := s68) H68.pc 4)
    obtain ⟨u68,step68,H72⟩ := branch (s := s68) H68 (by decide) (by decide) (br 14 5 92 .BGEU)
      (by cases a.shape <;> decide) (decode68 _ _ H68.board)
      (retireBgeu _ s68 H68.agree H68.board 14 5 92 (by decide) (H68.even (by decide) (by decide))) rfl _ cpu68 rfl
    generalize pcAt e (if ¬ i < a.size then 160 else 72) = pc68 at step68 H72
    let s72 := {s68 with pc := pc68}
    change Ready e a.shape (if ¬ i < a.size then 160 else 72) u68 s72 at H72
    rw [ite_eq_left ge] at H72
    exact step68.pre (done ha he H72 (correct.symm ▸ mem) v)

private theorem invalid (he : Entry m a) (ha : admitted e m a) (v : verdict m a = 0)
    (i : Nat) (live : i < a.size)
    (correct : ref m a = invalidate (parent m a) (a.size-(i+1)) (i+1) (set (flags m a) i 1))
    {s60 : CPU} (H60 : Ready e a.shape 60 u s60) (mem : Realizes m a (flags m a) s60.mem)
    (idx : s60.reg 14 = addr i) (count : s60.reg 5 = addr a.size)
    (base : s60.reg 6 = addr (a.store+start)) (strideReg : s60.reg 7 = addr a.shape.bytes)
    (one : s60.reg 30 = addr 1) (two : s60.reg 31 = addr 2)
    (ptr : s60.reg 28 = addr (row a i)) :
    Runs e m a u s60 ((plan e a).invalid i ((plan e a).down
      (parent m a) (a.size-(i+1)) (i+1) (set (flags m a) i 1))) := by
  obtain ⟨u60,s64,step60,H64,w60,keep64⟩ := writeNext (s := s60) ha H60 (by decide) (by decide) 30 28 208 (cell a i) 1
    (by rw [ptr,cell,show addr (row a i+208) = addr (row a i) + addr 208 from BitVec.ofNat_add ..];rfl) (one) (cellFit he live) (cellAligned he i)
    (by
      change RAMWindow (addr (a.store + offset a i + 208)) 8
      rw [Nat.add_assoc,show addr (a.store + (offset a i+208)) = addr a.store + addr (offset a i+208) from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by have := bounds he live;omega))
    (by decide) (fun _ h => Or.inr ⟨i,live,h⟩)
    (by cases a.shape <;> decide) (decode60 _ _ H60.board)
  have mem64 := mem.put he live w60
  obtain ⟨u64,step64,H68⟩ := setReg (s := s64) H64 (by decide) (by decide) (addi 14 14 1)
    (by cases a.shape <;> decide) (decode64 _ _ H64.board) (retireAddi _ _ H64.agree H64.board _ _ _) rfl
    14 (addr (i+1)) (by decide) (by
      change cpuPut _ 14 (s64.reg 14 + addr 1) = _
      simp (config := {decide := true}) only [putOther, putSelf, regPC, regMem, keep64, idx, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 14 (addr (i+1))
  exact step60.pre (step64.pre (down he ha v (a.size-(i+1)) (i+1) (set (flags m a) i 1) (by omega) correct H68 mem64
      (by simp (config := {decide := true}) only [s68, putOther, putSelf, regPC, regMem, keep64, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s68, putOther, putSelf, regPC, regMem, keep64, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s68, putOther, putSelf, regPC, regMem, keep64, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s68, putOther, putSelf, regPC, regMem, keep64, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s68, putOther, putSelf, regPC, regMem, keep64, idx, count, base, strideReg, one, two] <;> rfl)
      (by simp (config := {decide := true}) only [s68, putOther, putSelf, regPC, regMem, keep64, idx, count, base, strideReg, one, two] <;> rfl)))

private theorem inspect (he : Entry m a) (ha : admitted e m a)
    (live : index m a < a.size)
    {s16 : CPU} (H16 : Ready e a.shape 16 u s16) (mem : s16.mem = m)
    (idx : s16.reg 14 = addr (index m a)) (count : s16.reg 5 = addr a.size)
    (answer : s16.reg 15 = addr (target m a)) (store : s16.reg 10 = addr a.store) :
    Runs e m a u s16 ((plan e a).checkRow (index m a)
      (if flags m a (index m a) = 2 then (plan e a).question
        (if target m a = 0 then (plan e a).valid ((plan e a).up (parent m a) a.size (index m a) (flags m a))
         else (plan e a).other (if target m a = 1 then
           (plan e a).invalid (index m a) ((plan e a).down (parent m a) (a.size-(index m a+1))
             (index m a+1) (set (flags m a) (index m a) 1)) else (plan e a).done))
       else (plan e a).done)) := by
  have v : verdict m a = 0 := by rw [verdict,ite_eq_left live]
  have state : Realizes m a (flags m a) s16.mem := by rw [mem];exact initial ..
  have fit := he.room
  unfold offset start at fit
  obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by decide)
    10 a.store a.extent 264 he.storeFit (by have := he.storeAligned;omega)
    ha.2.2.1 (fun _ h => Or.inl h) 6 (by omega) 264
    (by rw [store];exact (BitVec.ofNat_add ..).symm) (by decide) (by cases a.shape <;> decide) (decode16 _ _ H16.board)
  have val16 : u64At s16.mem (a.store+264) = start := by
    change u64At s16.mem _ = _
    rw [mem];exact he.blocks
  rw [val16] at step16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 6 (addr (start))
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (alu 6 10 6 .ADD)
    (by cases a.shape <;> decide) (decode20 _ _ H20.board) (retireAdd _ _ H20.agree H20.board _ _ _) rfl
    6 (addr (a.store+start)) (by decide) (by change cpuPut _ 6 (s20.reg 10 + s20.reg 6) = _;simp (config := {decide := true}) only [s20, putOther, putSelf, regPC, regMem, store, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 6 (addr (a.store+start))
  obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by decide) (addi 7 0 (BitVec.ofNat 12 a.shape.bytes))
    (by cases a.shape <;> decide) (decode24 _ _ H24.board) (retireAddi _ _ H24.agree H24.board _ _ _) rfl
    7 (addr a.shape.bytes) (by decide) (by change cpuPut _ 7 (0#64+(BitVec.ofNat 12 a.shape.bytes).signExtend 64) = _;rw [BitVec.zero_add];cases a.shape <;> rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 7 (addr a.shape.bytes)
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (productAt 14 28)
    (by cases a.shape <;> decide) (decode28 _ _ H28.board) (retireProduct _ _ H28.agree H28.board _ _) rfl
    28 (addr (index m a) * addr a.shape.bytes) (by decide) (by
      change cpuPut (cpuAdvance s28 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s28.reg 14) (s28.reg 7) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact]
      simp (config := {decide := true}) only [s28, s24, s20, putOther, putSelf, regPC, regMem, idx] <;> rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 28 (addr (index m a) * addr a.shape.bytes)
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (alu 28 6 28 .ADD)
    (by cases a.shape <;> decide) (decode32 _ _ H32.board) (retireAdd _ _ H32.agree H32.board _ _ _) rfl
    28 (addr (row a (index m a))) (by decide) (by
      change cpuPut _ 28 (s32.reg 6 + s32.reg 28) = _
      simp (config := {decide := true}) only [s32, s28, s24, s20, putOther, putSelf, regPC, regMem, idx, rowAddr] <;> rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 28 (addr (row a (index m a)))
  have ptr36 : s36.reg 28 = addr (row a (index m a)) := putSelf _ _ _ _ (by decide)
  obtain ⟨u36,step36,H40⟩ := read (s := s36) ha H36 (by decide) (by decide)
    28 a.store a.extent (offset a (index m a)+208) he.storeFit
    (by have := he.storeAligned;have := aligned a (index m a);omega) ha.2.2.1 (fun _ h => Or.inl h)
    29 (by have := bounds he live;omega) 208 (by
      rw [ptr36,← Nat.add_assoc];exact (show addr (row a (index m a)) + addr 208 = addr (row a (index m a) + 208) from (BitVec.ofNat_add ..).symm))
    (by decide) (by cases a.shape <;> decide) (decode36 _ _ H36.board)
  have val36 : u64At s36.mem (a.store+(offset a (index m a)+208)) = flags m a (index m a) := by
    rw [← Nat.add_assoc];exact state.read live
  rw [val36] at step36 H40
  rw [← Nat.add_assoc a.store (offset a (index m a)) 208] at step36
  let s40 := cpuPut (cpuAdvance s36 4) 29 (addr (flags m a (index m a)))
  obtain ⟨u40,step40,H44⟩ := setReg (s := s40) H40 (by decide) (by decide) (addi 31 0 2)
    (by cases a.shape <;> decide) (decode40 _ _ H40.board) (retireAddi _ _ H40.agree H40.board _ _ _) rfl
    31 (addr 2) (by decide) (rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 31 (addr 2)
  have flag44 : s44.reg 29 ≠ s44.reg 31 ↔ flags m a (index m a) ≠ 2 := by
    simp (config := {decide := true}) only [s44, s40, putOther, putSelf, regPC, regMem, ne_eq, wordEq (flags m a (index m a)) 2 ((state.1 _ live).1) (by decide)]
  have taken44 : s44.pc + (116#13).signExtend 64 = pcAt e 160 := by
    rw [H44.pc,pcAt,BitVec.add_assoc];rfl
  have cpu44 : cpuStep s44 (br 29 31 116 .BNE) = {s44 with pc := pcAt e (if flags m a (index m a) ≠ 2 then 160 else 48)} := by
    change (if decide (s44.reg 29 ≠ s44.reg 31) then {s44 with pc := s44.pc + (116#13).signExtend 64} else cpuAdvance s44 4) = _
    simp only [decide_eq_true_eq,flag44,taken44]
    split <;> first | rfl | exact congrArg (fun p => {s44 with pc := p}) (advanceAt (s := s44) H44.pc 4)
  obtain ⟨u44,step44,H48⟩ := branch (s := s44) H44 (by decide) (by decide) (br 29 31 116 .BNE)
    (by cases a.shape <;> decide) (decode44 _ _ H44.board)
    (retireBne _ s44 H44.agree H44.board 29 31 116 (by decide) (H44.even (by decide) (by decide))) rfl _ cpu44 rfl
  generalize pcAt e (if flags m a (index m a) ≠ 2 then 160 else 48) = pc44 at step44 H48
  let s48 := {s44 with pc := pc44}
  change Ready e a.shape (if flags m a (index m a) ≠ 2 then 160 else 48) u44 s48 at H48
  by_cases pending : flags m a (index m a) = 2
  case neg =>
    rw [ite_eq_left pending] at H48
    rw [ite_eq_right pending]
    have unchanged : ref m a = flags m a := by rw [ref,update,ite_eq_left live,ite_eq_right pending]
    exact step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (done ha he H48 (unchanged.symm ▸ state) v))))))))
  rw [ite_eq_right (fun h => h pending)] at H48
  rw [ite_eq_left pending]
  have zero : s16.reg 0 = addr 0 := rfl
  have ans : target m a < 2^64 := SeenSize.u64At_lt ..
  have flag48 : s48.reg 15 = s48.reg 0 ↔ target m a = 0 := by
    simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem, answer, zero, ne_eq, wordEq (target m a) 0 (ans) (by decide)]
  have taken48 : s48.pc + (80#13).signExtend 64 = pcAt e 128 := by
    rw [H48.pc,pcAt,BitVec.add_assoc];rfl
  have cpu48 : cpuStep s48 (br 15 0 80 .BEQ) = {s48 with pc := pcAt e (if target m a = 0 then 128 else 52)} := by
    change (if decide (s48.reg 15 = s48.reg 0) then {s48 with pc := s48.pc + (80#13).signExtend 64} else cpuAdvance s48 4) = _
    simp only [decide_eq_true_eq,flag48,taken48]
    split <;> first | rfl | exact congrArg (fun p => {s48 with pc := p}) (advanceAt (s := s48) H48.pc 4)
  obtain ⟨u48,step48,H52⟩ := branch (s := s48) H48 (by decide) (by decide) (br 15 0 80 .BEQ)
    (by cases a.shape <;> decide) (decode48 _ _ H48.board)
    (retireBeq _ s48 H48.agree H48.board 15 0 80 (by decide) (H48.even (by decide) (by decide))) rfl _ cpu48 rfl
  generalize pcAt e (if target m a = 0 then 128 else 52) = pc48 at step48 H52
  let s52 := {s48 with pc := pc48}
  change Ready e a.shape (if target m a = 0 then 128 else 52) u48 s52 at H52
  by_cases good : target m a = 0
  case pos =>
    rw [ite_eq_left good] at H52 ⊢
    exact step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (step48.pre (up he ha v a.size _ (flags m a) live live
      (by rw [ref,update,ite_eq_left live,ite_eq_left pending,ite_eq_left good]) H52 state
      (by simp (config := {decide := true}) only [s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem] <;> rfl)
      (by simp (config := {decide := true}) only [s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem] <;> rfl)
      (by simp (config := {decide := true}) only [s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem] <;> rfl)
      (by simp (config := {decide := true}) only [s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem] <;> rfl))))))))))
  rw [ite_eq_right good] at H52 ⊢
  obtain ⟨u52,step52,H56⟩ := setReg (s := s52) H52 (by decide) (by decide) (addi 30 0 1)
    (by cases a.shape <;> decide) (decode52 _ _ H52.board) (retireAddi _ _ H52.agree H52.board _ _ _) rfl
    30 (addr 1) (by decide) (rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 30 (addr 1)
  have flag56 : s56.reg 15 ≠ s56.reg 30 ↔ target m a ≠ 1 := by
    simp (config := {decide := true}) only [s56, s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem, answer, ne_eq, wordEq (target m a) 1 (ans) (by decide)]
  have taken56 : s56.pc + (104#13).signExtend 64 = pcAt e 160 := by
    rw [H56.pc,pcAt,BitVec.add_assoc];rfl
  have cpu56 : cpuStep s56 (br 15 30 104 .BNE) = {s56 with pc := pcAt e (if target m a ≠ 1 then 160 else 60)} := by
    change (if decide (s56.reg 15 ≠ s56.reg 30) then {s56 with pc := s56.pc + (104#13).signExtend 64} else cpuAdvance s56 4) = _
    simp only [decide_eq_true_eq,flag56,taken56]
    split <;> first | rfl | exact congrArg (fun p => {s56 with pc := p}) (advanceAt (s := s56) H56.pc 4)
  obtain ⟨u56,step56,H60⟩ := branch (s := s56) H56 (by decide) (by decide) (br 15 30 104 .BNE)
    (by cases a.shape <;> decide) (decode56 _ _ H56.board)
    (retireBne _ s56 H56.agree H56.board 15 30 104 (by decide) (H56.even (by decide) (by decide))) rfl _ cpu56 rfl
  generalize pcAt e (if target m a ≠ 1 then 160 else 60) = pc56 at step56 H60
  let s60 := {s56 with pc := pc56}
  change Ready e a.shape (if target m a ≠ 1 then 160 else 60) u56 s60 at H60
  by_cases bad : target m a = 1
  case neg =>
    rw [ite_eq_left bad] at H60
    rw [ite_eq_right bad]
    have unchanged : ref m a = flags m a := by rw [ref,update,ite_eq_left live,ite_eq_left pending,ite_eq_right good,ite_eq_right bad]
    exact step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (step48.pre (step52.pre (step56.pre (done ha he H60 (unchanged.symm ▸ state) v)))))))))))
  rw [ite_eq_right (fun h => h bad)] at H60
  rw [ite_eq_left bad]
  exact step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (step48.pre (step52.pre (step56.pre (invalid he ha v _ live
      (by rw [ref,update,ite_eq_left live,ite_eq_left pending,ite_eq_right good,ite_eq_left bad]) H60 state
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem, idx, count] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem, idx, count] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem, idx, count] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem, idx, count] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem, idx, count] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem, idx, count] <;> rfl)
      (by simp (config := {decide := true}) only [s60, s56, s52, s48, s44, s40, s36, s32, s28, s24, s20, putOther, putSelf, regPC, regMem, idx, count] <;> rfl))))))))))))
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
  have fit := he.room
  unfold offset start at fit
  have arg0 : s0.reg 10 = addr a.store := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.node := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.slot := h.argRegs 2 (by simp [argsList])
  have state : Realizes m a (flags m a) s0.mem := by rw [mem];exact initial ..
  suffices Runs e m a m0 s0 (footprint e m a) by
    obtain ⟨f,walk,ret,sys,out,frame⟩ := this
    exact ⟨⟨f,walk,⟨ret,sys⟩,out,frame⟩⟩
  rw [footprint,Schedule.path,Schedule.trace]
  obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by decide)
    11 a.node 8 0 he.nodeFit (by have := he.nodeAligned;omega)
    ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h)) 14 (by omega) 0
    (by rw [arg1];exact BitVec.add_zero _) (by decide) (by cases a.shape <;> decide) (decode0 _ _ H0.board)
  have val0 : u64At s0.mem (a.node+0) = index m a := by
    change u64At s0.mem _ = _
    rw [mem];rfl
  rw [val0] at step0 H4
  let s4 := cpuPut (cpuAdvance s0 4) 14 (addr (index m a))
  obtain ⟨u4,step4,H8⟩ := read (s := s4) ha H4 (by decide) (by decide)
    12 a.slot 8 0 he.slotFit (by have := he.slotAligned;omega)
    ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr h)) 15 (by omega) 0
    (by change s4.reg 12 + 0#64 = _;simp (config := {decide := true}) only [s4, putOther, putSelf, regPC, regMem, arg2, BitVec.add_zero] <;> rfl) (by decide) (by cases a.shape <;> decide) (decode4 _ _ H4.board)
  have val4 : u64At s4.mem (a.slot+0) = target m a := by
    change u64At s0.mem _ = _
    rw [mem];rfl
  rw [val4] at step4 H8
  let s8 := cpuPut (cpuAdvance s4 4) 15 (addr (target m a))
  obtain ⟨u8,step8,H12⟩ := read (s := s8) ha H8 (by decide) (by decide)
    10 a.store a.extent 272 he.storeFit (by have := he.storeAligned;omega)
    ha.2.2.1 (fun _ h => Or.inl h) 5 (by omega) 272
    (by rw [show s8.reg 10 = addr a.store by simp (config := {decide := true}) only [s8, s4, putOther, putSelf, regPC, regMem, arg0] <;> rfl];exact (BitVec.ofNat_add ..).symm) (by decide) (by cases a.shape <;> decide) (decode8 _ _ H8.board)
  have val8 : u64At s8.mem (a.store+272) = a.size := by
    change u64At s0.mem _ = _
    rw [mem];exact he.count
  rw [val8] at step8 H12
  let s12 := cpuPut (cpuAdvance s8 4) 5 (addr (a.size))
  have flag12 : (s12.reg 5).toNat ≤ (s12.reg 14).toNat ↔ ¬ index m a < a.size := by
    simp (config := {decide := true}) only [s12, s8, s4, putOther, putSelf, regPC, regMem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sizeBound he), Nat.mod_eq_of_lt (show index m a < 2^64 from SeenSize.u64At_lt m a.node), Nat.not_lt]
  have taken12 : s12.pc + (160#13).signExtend 64 = pcAt e 172 := by
    rw [H12.pc,pcAt,BitVec.add_assoc];rfl
  have cpu12 : cpuStep s12 (br 14 5 160 .BGEU) = {s12 with pc := pcAt e (if ¬ index m a < a.size then 172 else 16)} := by
    change (if decide ((s12.reg 5).toNat ≤ (s12.reg 14).toNat) then {s12 with pc := s12.pc + (160#13).signExtend 64} else cpuAdvance s12 4) = _
    simp only [decide_eq_true_eq,flag12,taken12]
    split <;> first | rfl | exact congrArg (fun p => {s12 with pc := p}) (advanceAt (s := s12) H12.pc 4)
  obtain ⟨u12,step12,H16⟩ := branch (s := s12) H12 (by decide) (by decide) (br 14 5 160 .BGEU)
    (by cases a.shape <;> decide) (decode12 _ _ H12.board)
    (retireBgeu _ s12 H12.agree H12.board 14 5 160 (by decide) (H12.even (by decide) (by decide))) rfl _ cpu12 rfl
  generalize pcAt e (if ¬ index m a < a.size then 172 else 16) = pc12 at step12 H16
  let s16 := {s12 with pc := pc12}
  change Ready e a.shape (if ¬ index m a < a.size then 172 else 16) u12 s16 at H16
  by_cases live : index m a < a.size
  case neg =>
    rw [ite_eq_left live] at H16
    rw [ite_eq_right live]
    have unchanged : ref m a = flags m a := by rw [ref,update,ite_eq_right live]
    exact step0.pre (step4.pre (step8.pre (step12.pre (unknown ha he H16 (unchanged.symm ▸ state) (by rw [verdict,ite_eq_right live];rfl)))))
  rw [ite_eq_right (fun h => h live)] at H16
  rw [ite_eq_left live]
  exact step0.pre (step4.pre (step8.pre (step12.pre (inspect he ha live H16 mem
      (by simp (config := {decide := true}) only [s16, s12, s8, s4, putOther, putSelf, regPC, regMem, arg0] <;> rfl)
      (by simp (config := {decide := true}) only [s16, s12, s8, s4, putOther, putSelf, regPC, regMem, arg0] <;> rfl)
      (by simp (config := {decide := true}) only [s16, s12, s8, s4, putOther, putSelf, regPC, regMem, arg0] <;> rfl)
      (by simp (config := {decide := true}) only [s16, s12, s8, s4, putOther, putSelf, regPC, regMem, arg0] <;> rfl)))))

end Lantern.Proofs.RISCV64.lantern_store_payload_status
