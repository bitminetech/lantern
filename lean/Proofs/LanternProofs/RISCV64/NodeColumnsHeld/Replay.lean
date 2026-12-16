import LanternReference.NodeRewardEntry
import LanternProofs.RISCV64.NodeColumnsHeld.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeColumnsHeld

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeColumnsHeld
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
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
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 56 ∨ off = 184 ∨ off = 192) :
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

private theorem Ready.even (h : Ready e k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 184) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 184)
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

private theorem setReg (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 184)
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
    (even : k%2 = 0) (lim : k+4 ≤ 184)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 56 ∨ off = 184 ∨ off = 192)
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (readAt rd base (BitVec.ofNat 12 off))) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n input mem hf al ram allowed
    rd off ok (by rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have ret : Retired e.canRead u s 4 (readAt rd base (BitVec.ofNat 12 off)) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ (by rcases small with rfl|rfl|rfl|rfl <;> decide) cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem close (ha : admitted e m a) (h : Ready e k u s)
    (ok : contract.result m a (s.reg 10).toNat s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q))
    (evenK : k%2 = 0) (lim : k+2 ≤ 184) (room : k+4 ≤ 184 ∨ k%4 = 2)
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

private theorem branch (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 184)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved


private theorem finish (ha : admitted e m a) (h : Ready e 52 u s) (ok : contract.result m a 0 s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q)) :
    Runs e m a u s [quiet e 52,quiet e 54] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 52 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by decide) (decode52 _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e 54 v b := by
    refine ⟨advanceAt (s := s) (i := 52) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y z t
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y z t)
  have frag : Fragment e u s v b (quiet e 52) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by decide) (decode54 _ bd))


private theorem store44 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 44 u s) (n : Nat) (value : s.reg 29 = addr n) (hv : n < 2^64) :
    let post := store64Mem s.mem (addr a.out) (addr n)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e 44 a.out) ∧ Ready e 48 v dest ∧
      NodeRewardEntry.Write s.mem a.out n dest.mem := by
  have ptr : s.reg 13 + (0#12).signExtend 64 = addr a.out := by
    rw [(h.unchanged 13 (by decide)).trans (show e.cpu.reg 13 = addr a.out from ha.2.1.argRegs 3 (by simp [argsList]))]
    change addr a.out + addr 0 = addr (a.out+0)
    exact (BitVec.ofNat_add ..).symm
  let post := store64Mem s.mem (addr a.out) (addr n)
  let dest := { cpuAdvance s 4 with mem := post }
  have fit := he.outFits
  unfold Fits at fit
  have hf : Fits a.out 8 := by unfold Fits; omega
  have aligned : (addr a.out).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    have := he.outAligned
    omega
  have win : RAMWindow (addr a.out) 8 := by
    have hw := ha.2.2.2.2.2.offset (k := 0) (size := 8) (by decide)
    rw [← BitVec.ofNat_add] at hw
    exact hw
  have rt : Retired e.canRead u s 4 (publish 29 0) :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 29 13 0
      (ptr.symm ▸ win) (ptr.symm ▸ aligned)
  have cpu : cpuStep s (publish 29 0) = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13 + (0#12).signExtend 64) (s.reg 29) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s (publish 29 0),none⟩ : Event) = writeLog e 44 a.out :=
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
    exact (frame _ (fun w => ha.2.1.dataApart _ (show Within a.out 16 _ by unfold Within at *;omega) hi)).trans (h.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 h (by decide) (by decide) (publish 29 0) (by decide) (decode44 _ h.board)
    rt rfl cpu obs (j := 48) (advanceAt (s := s) (i := 44) h.pc 4) code h.saved
  exact ⟨v,frag,rdy,⟨hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,frame⟩

private theorem store48 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 48 u s) (n : Nat) (value : s.reg 30 = addr n) (hv : n < 2^64) :
    let post := store64Mem s.mem (addr (a.out+8)) (addr n)
    let dest := { cpuAdvance s 4 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e 48 (a.out+8)) ∧ Ready e 52 v dest ∧
      NodeRewardEntry.Write s.mem (a.out+8) n dest.mem := by
  have ptr : s.reg 13 + (8#12).signExtend 64 = addr (a.out+8) := by
    rw [(h.unchanged 13 (by decide)).trans (show e.cpu.reg 13 = addr a.out from ha.2.1.argRegs 3 (by simp [argsList]))]
    change addr a.out + addr 8 = addr (a.out+8)
    exact (BitVec.ofNat_add ..).symm
  let post := store64Mem s.mem (addr (a.out+8)) (addr n)
  let dest := { cpuAdvance s 4 with mem := post }
  have fit := he.outFits
  unfold Fits at fit
  have hf : Fits (a.out+8) 8 := by unfold Fits; omega
  have aligned : (addr (a.out+8)).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (a.out+8) < 2^64)]
    have := he.outAligned
    omega
  have win : RAMWindow (addr (a.out+8)) 8 := by
    have hw := ha.2.2.2.2.2.offset (k := 8) (size := 8) (by decide)
    rw [← BitVec.ofNat_add] at hw
    exact hw
  have rt : Retired e.canRead u s 4 (publish 30 8) :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 30 13 8
      (ptr.symm ▸ win) (ptr.symm ▸ aligned)
  have cpu : cpuStep s (publish 30 8) = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13 + (8#12).signExtend 64) (s.reg 30) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s (publish 30 8),none⟩ : Event) = writeLog e 48 (a.out+8) :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 8]) ptr,rfl⟩
  have frame : ∀ q, ¬Within (a.out+8) 8 q → post q = s.mem q := store64Mem_outside _ _ _ hf
  have code : Placed e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have hw := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun w => ha.2.1.dataApart _ (show Within a.out 16 _ by unfold Within at *;omega) hi)).trans (h.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 h (by decide) (by decide) (publish 30 8) (by decide) (decode48 _ h.board)
    rt rfl cpu obs (j := 52) (advanceAt (s := s) (i := 48) h.pc 4) code h.saved
  exact ⟨v,frag,rdy,⟨hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,frame⟩

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]




def scan (e : Env) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 12 (a.query+8) :: quiet e 16 :: readLog e 20 (a.query+184) ::
      readLog e 24 (a.query+192) :: quiet e 28 :: quiet e 32 :: quiet e 36 :: quiet e 40 ::
      writeLog e 44 a.out :: writeLog e 48 (a.out+8) :: quiet e 52 :: quiet e 54 :: []
  | i, n+1 => readLog e 12 (a.query+8) :: quiet e 16 ::
      readLog e 56 (atIndex a i+0) :: readLog e 60 (a.root+0) :: quiet e 64 ::
      readLog e 68 (atIndex a i+8) :: readLog e 72 (a.root+8) :: quiet e 76 ::
      quiet e 80 :: readLog e 84 (atIndex a i+16) :: readLog e 88 (a.root+16) ::
      quiet e 92 :: quiet e 96 :: readLog e 100 (atIndex a i+24) ::
      readLog e 104 (a.root+24) :: quiet e 108 :: quiet e 112 ::
      readLog e 116 (atIndex a i+56) :: quiet e 120 :: quiet e 124 ::
      readLog e 128 (atIndex a i+32) :: quiet e 132 :: quiet e 136 ::
      quiet e 140 :: quiet e 144 :: quiet e 148 ::
      quiet e 152 :: quiet e 156 :: quiet e 160 ::
      quiet e 164 :: quiet e 168 :: quiet e 172 :: quiet e 176 :: quiet e 180 :: scan e a (i+1) n

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 4 :: quiet e 8 :: scan e a 0 a.count

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ {u : SailMachine} {s : CPU}, Ready e 12 u s → s.mem = m → s.reg 5 = addr i →
    s.reg 10 = addr (atIndex a i) → ∀ v w, s.reg 29 = v → s.reg 30 = w → search m a i n v w = ref m a →
    Runs e m a u s (scan e a i n)

private theorem seqz (x : Addr) :
    (if x.toNat < ((1#12).signExtend 64).toNat then 1#64 else 0#64) =
      (if x = 0 then 1#64 else 0#64) := by
  change (if x.toNat < 1 then 1#64 else 0#64) = _
  simp [Nat.lt_one_iff,← BitVec.toNat_inj]

private theorem commit (ha : admitted e m a) (he : Entry m a)
    {s44 : CPU} (H44 : Ready e 44 u s44) (mem : s44.mem = m) (l h : Addr)
    (low : s44.reg 29 = l) (high : s44.reg 30 = h) (ok : (l.toNat,h.toNat) = ref m a) :
    Runs e m a u s44 [writeLog e 44 a.out,writeLog e 48 (a.out+8),quiet e 52,quiet e 54] := by
  obtain ⟨u44,step44,H48,w⟩ := store44 ha he H44 l.toNat
    (by rw [low];simp) l.isLt
  obtain ⟨u48,step48,H52,v⟩ := store48 ha he H48 h.toNat
    (by change s44.reg 30 = addr h.toNat;rw [high];simp) h.isLt
  have fit := he.outFits
  unfold Fits at fit
  have last := finish ha H52 (by
    refine ⟨?_,?_⟩
    · change result m a _ _
      rw [result,← ok]
      exact ⟨rfl,v.keep w.holds (by unfold Fits;omega) (by unfold Apart;omega),v.holds⟩
    · intro q hq
      change ¬Within a.out 16 q at hq
      exact (v.frame q (by unfold Within at *;omega)).trans
        ((w.frame q (by unfold Within at *;omega)).trans (congrFun mem q)))
  exact step44.pre (step48.pre (last))

private theorem conclude (ha : admitted e m a) (he : Entry m a)
    {s20 : CPU} (H20 : Ready e 20 u s20) (mem : s20.mem = m)
    (lo hi : Addr) (low : s20.reg 29 = lo) (high : s20.reg 30 = hi)
    (ok : answer m a lo hi = ref m a) :
    Runs e m a u s20 (readLog e 20 (a.query+184) :: readLog e 24 (a.query+192) ::
      quiet e 28 :: quiet e 32 :: quiet e 36 :: quiet e 40 ::
      writeLog e 44 a.out :: writeLog e 48 (a.out+8) :: quiet e 52 :: quiet e 54 :: []) := by
  obtain ⟨u20,step20,H24⟩ := read ha H20 (by decide) (by decide) 12 a.query 200
    ((H20.unchanged 12 (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList]))) mem
    he.queryFit he.queryAligned ha.2.2.2.1 (fun _ w => Or.inr (Or.inl w)) 6 184
    (by decide) (by decide) (by decide) (by decide) (decode20 _ H20.board)
  let s24 := cpuPut (cpuAdvance s20 4) 6 (addr (u64At m (a.query+184)))
  obtain ⟨u24,step24,H28⟩ := read ha H24 (by decide) (by decide) 12 a.query 200
    ((H24.unchanged 12 (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList]))) mem
    he.queryFit he.queryAligned ha.2.2.2.1 (fun _ w => Or.inr (Or.inl w)) 7 192
    (by decide) (by decide) (by decide) (by decide) (decode24 _ H24.board)
  let s28 := cpuPut (cpuAdvance s24 4) 7 (addr (u64At m (a.query+192)))
  obtain ⟨u28,step28,H32⟩ := setReg H28 (by decide) (by decide) (immediate 29 29 4095 .XORI)
    (by decide) (decode28 _ H28.board) (retireXORI _ _ H28.agree H28.board _ _ _) rfl
    29 (lo ^^^ BitVec.allOnes 64) (by decide) (by
      change cpuPut (cpuAdvance s28 4) 29 (s28.reg 29 ^^^ BitVec.allOnes 64) = _
      simp (config := {decide := true}) only [s28, s24, putSelf, putOther, low] <;> rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 29 (lo ^^^ BitVec.allOnes 64)
  obtain ⟨u32,step32,H36⟩ := setReg H32 (by decide) (by decide) (immediate 30 30 4095 .XORI)
    (by decide) (decode32 _ H32.board) (retireXORI _ _ H32.agree H32.board _ _ _) rfl
    30 (hi ^^^ BitVec.allOnes 64) (by decide) (by
      change cpuPut (cpuAdvance s32 4) 30 (s32.reg 30 ^^^ BitVec.allOnes 64) = _
      simp (config := {decide := true}) only [s32, s28, s24, putSelf, putOther, high] <;> rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 30 (hi ^^^ BitVec.allOnes 64)
  obtain ⟨u36,step36,H40⟩ := setReg H36 (by decide) (by decide) (alu 29 29 6 .AND)
    (by decide) (decode36 _ H36.board) (retireAND _ _ H36.agree H36.board _ _ _) rfl
    29 ((lo ^^^ BitVec.allOnes 64) &&& sample m a false) (by decide) (by
      change cpuPut (cpuAdvance s36 4) 29 (s36.reg 29 &&& s36.reg 6) = _
      simp (config := {decide := true}) only [s36, s32, s28, s24, putSelf, putOther] <;> rfl)
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 29 ((lo ^^^ BitVec.allOnes 64) &&& sample m a false)
  obtain ⟨u40,step40,H44⟩ := setReg H40 (by decide) (by decide) (alu 30 30 7 .AND)
    (by decide) (decode40 _ H40.board) (retireAND _ _ H40.agree H40.board _ _ _) rfl
    30 ((hi ^^^ BitVec.allOnes 64) &&& sample m a true) (by decide) (by
      change cpuPut (cpuAdvance s40 4) 30 (s40.reg 30 &&& s40.reg 7) = _
      simp (config := {decide := true}) only [s40, s36, s32, s28, s24, putSelf, putOther] <;> rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 30 ((hi ^^^ BitVec.allOnes 64) &&& sample m a true)
  let l := (lo ^^^ BitVec.allOnes 64) &&& sample m a false
  let h := (hi ^^^ BitVec.allOnes 64) &&& sample m a true
  have last := commit ha he H44 mem l h
    (by simp (config := {decide := true}) only [s44,s40,putOther,putSelf,l])
    (putSelf s40 4 30 _ (by decide)) ok
  exact step20.pre (step24.pre (step28.pre (step32.pre (step36.pre (step40.pre (last))))))

private theorem scan156 (_ha : admitted e m a) (he : Entry m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    {s156 : CPU} (H156 : Ready e 156 u s156) (mem : s156.mem = m)
    (ix : s156.reg 5 = addr i) (row : s156.reg 10 = addr (atIndex a i))
    (acc hi : Addr) (bits : s156.reg 29 = acc) (high : s156.reg 30 = hi)
    (ok : search m a (i+1) n acc (hi ||| bit m a i true) = ref m a)
    (diff : s156.reg 6 = diff m a i) (idx : s156.reg 7 = indexWord m a i)
    (upper : s156.reg 28 = ((indexWord m a i >>> (6 : Nat)) ^^^ 1#64)) :
    Runs e m a u s156 (quiet e 156 :: quiet e 160 :: quiet e 164 :: quiet e 168 ::
      quiet e 172 :: quiet e 176 :: quiet e 180 :: scan e a (i+1) n) := by
  obtain ⟨u156,step156,H160⟩ := setReg H156 (by decide) (by decide) (alu 6 6 28 .OR)
    (by decide) (decode156 _ H156.board) (retireOR _ _ H156.agree H156.board _ _ _) rfl
    6 (mismatch m a i true) (by decide) (by
      change cpuPut (cpuAdvance s156 4) 6 (s156.reg 6 ||| s156.reg 28) = _
      simp (config := {decide := true}) only [putSelf, putOther, diff, upper] <;> rfl)
    (ev := quiet e 156) (Event.mk.injEq .. |>.mpr ⟨H156.pc,H156.sp,rfl,rfl⟩)
  let s160 := cpuPut (cpuAdvance s156 4) 6 (mismatch m a i true)
  obtain ⟨u160,step160,H164⟩ := setReg H160 (by decide) (by decide) (immediate 6 6 1 .SLTIU)
    (by decide) (decode160 _ H160.board) (retireSLTIU _ _ H160.agree H160.board _ _ _) rfl
    6 (if mismatch m a i true = 0 then 1#64 else 0#64) (by decide) (by
      change cpuPut (cpuAdvance s160 4) 6 (if (s160.reg 6).toNat < ((1#12).signExtend 64).toNat then 1#64 else 0#64) = _
      simp (config := {decide := true}) only [s160, putSelf, putOther, seqz] <;> rfl)
    (ev := quiet e 160) (Event.mk.injEq .. |>.mpr ⟨H160.pc,H160.sp,rfl,rfl⟩)
  let s164 := cpuPut (cpuAdvance s160 4) 6 (if mismatch m a i true = 0 then 1#64 else 0#64)
  obtain ⟨u164,step164,H168⟩ := setReg H164 (by decide) (by decide) (alu 6 6 7 .SLL)
    (by decide) (decode164 _ H164.board) (retireSLL _ _ H164.agree H164.board _ _ _) rfl
    6 (bit m a i true) (by decide) (by
      change cpuPut (cpuAdvance s164 4) 6 (s164.reg 6 <<< ((s164.reg 7).toNat % 64)) = _
      simp (config := {decide := true}) only [s164, s160, putSelf, putOther, idx] <;> rfl)
    (ev := quiet e 164) (Event.mk.injEq .. |>.mpr ⟨H164.pc,H164.sp,rfl,rfl⟩)
  let s168 := cpuPut (cpuAdvance s164 4) 6 (bit m a i true)
  obtain ⟨u168,step168,H172⟩ := setReg H168 (by decide) (by decide) (alu 30 30 6 .OR)
    (by decide) (decode168 _ H168.board) (retireOR _ _ H168.agree H168.board _ _ _) rfl
    30 (hi ||| bit m a i true) (by decide) (by
      change cpuPut (cpuAdvance s168 4) 30 (s168.reg 30 ||| s168.reg 6) = _
      simp (config := {decide := true}) only [s168, s164, s160, putSelf, putOther, high] <;> rfl)
    (ev := quiet e 168) (Event.mk.injEq .. |>.mpr ⟨H168.pc,H168.sp,rfl,rfl⟩)
  let s172 := cpuPut (cpuAdvance s168 4) 30 (hi ||| bit m a i true)
  obtain ⟨u172,step172,H176⟩ := setReg H172 (by decide) (by decide) (addi 10 10 72)
    (by decide) (decode172 _ H172.board) (retireAddi _ _ H172.agree H172.board _ _ _) rfl
    10 (addr (atIndex a (i+1))) (by decide) (by
      change cpuPut (cpuAdvance s172 4) 10 (s172.reg 10 + addr a.stride) = _
      simp (config := {decide := true}) only [s172, s168, s164, s160, putSelf, putOther, row, ← BitVec.ofNat_add, nextIndex] <;> rfl)
    (ev := quiet e 172) (Event.mk.injEq .. |>.mpr ⟨H172.pc,H172.sp,rfl,rfl⟩)
  let s176 := cpuPut (cpuAdvance s172 4) 10 (addr (atIndex a (i+1)))
  obtain ⟨u176,step176,H180⟩ := setReg H176 (by decide) (by decide) (addi 5 5 1)
    (by decide) (decode176 _ H176.board) (retireAddi _ _ H176.agree H176.board _ _ _) rfl
    5 (addr (i+1)) (by decide) (by
      change cpuPut (cpuAdvance s176 4) 5 (s176.reg 5 + addr 1) = _
      simp (config := {decide := true}) only [s176, s172, s168, s164, s160, putSelf, putOther, ix, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 176) (Event.mk.injEq .. |>.mpr ⟨H176.pc,H176.sp,rfl,rfl⟩)
  let s180 := cpuPut (cpuAdvance s176 4) 5 (addr (i+1))
  have index : s180.reg 5 = addr (i+1) := putSelf s176 4 5 _ (by decide)
  have nonzero : s180.reg 5 ≠ s180.reg 0 := by
    rw [index]
    intro eq
    have e0 := congrArg BitVec.toNat eq
    change (addr (i+1)).toNat = 0 at e0
    have := countBound he
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i+1 < 2^64)] at e0
    omega
  have target : s180.pc + (8024#13).signExtend 64 = pcAt e 12 := by
    rw [H180.pc,pcAt,BitVec.add_assoc]; rfl
  have jump : cpuStep s180 (br 5 0 8024 .BNE) = {s180 with pc := pcAt e 12} := by
    change (if decide (s180.reg 5 ≠ s180.reg 0) then {s180 with pc := s180.pc + (8024#13).signExtend 64}
      else cpuAdvance s180 4) = _
    rw [ite_eq_left (decide_eq_true nonzero),target]
  obtain ⟨v,step180,H12⟩ := branch H180 (by decide) (by decide) (br 5 0 8024 .BNE)
    (by decide) (decode180 _ H180.board)
    (retireBne _ _ H180.agree H180.board 5 0 8024 (by decide) (H180.even (by decide) (by decide)))
    rfl 12 jump rfl
  have ptr : s180.reg 10 = addr (atIndex a (i+1)) := by
    simp (config := {decide := true}) only [s180,s176,putSelf,putOther]
  have saved : s180.reg 29 = acc := by
    simp (config := {decide := true}) only [s180, s176, s172, s168, s164, s160, putSelf, putOther, bits]
  have held : s180.reg 30 = hi ||| bit m a i true := by
    simp (config := {decide := true}) only [s180, s176, s172, s168, s164, s160, putSelf, putOther]
  have last := next H12 mem index ptr _ _ saved held ok
  exact step156.pre (step160.pre (step164.pre (step168.pre (step172.pre (step176.pre (step180.pre (last)))))))

private theorem scan140 (ha : admitted e m a) (he : Entry m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    {s140 : CPU} (H140 : Ready e 140 u s140) (mem : s140.mem = m)
    (ix : s140.reg 5 = addr i) (row : s140.reg 10 = addr (atIndex a i))
    (acc hi : Addr) (bits : s140.reg 29 = acc) (high : s140.reg 30 = hi)
    (ok : search m a i (n+1) acc hi = ref m a)
    (matchLow : s140.reg 31 = mismatch m a i false) (hd : s140.reg 6 = diff m a i)
    (hs : s140.reg 28 = indexWord m a i >>> (6 : Nat)) (idx : s140.reg 7 = indexWord m a i) :
    Runs e m a u s140 (quiet e 140 :: quiet e 144 :: quiet e 148 ::
      quiet e 152 :: quiet e 156 :: quiet e 160 ::
      quiet e 164 :: quiet e 168 :: quiet e 172 :: quiet e 176 :: quiet e 180 :: scan e a (i+1) n) := by
  obtain ⟨u140,step140,H144⟩ := setReg H140 (by decide) (by decide) (immediate 31 31 1 .SLTIU)
    (by decide) (decode140 _ H140.board) (retireSLTIU _ _ H140.agree H140.board _ _ _) rfl
    31 (if mismatch m a i false = 0 then 1#64 else 0#64) (by decide) (by
      change cpuPut (cpuAdvance s140 4) 31 (if (s140.reg 31).toNat < ((1#12).signExtend 64).toNat then 1#64 else 0#64) = _
      simp (config := {decide := true}) only [putSelf, putOther, seqz, matchLow] <;> rfl)
    (ev := quiet e 140) (Event.mk.injEq .. |>.mpr ⟨H140.pc,H140.sp,rfl,rfl⟩)
  let s144 := cpuPut (cpuAdvance s140 4) 31 (if mismatch m a i false = 0 then 1#64 else 0#64)
  obtain ⟨u144,step144,H148⟩ := setReg H144 (by decide) (by decide) (alu 31 31 7 .SLL)
    (by decide) (decode144 _ H144.board) (retireSLL _ _ H144.agree H144.board _ _ _) rfl
    31 (bit m a i false) (by decide) (by
      change cpuPut (cpuAdvance s144 4) 31 (s144.reg 31 <<< ((s144.reg 7).toNat % 64)) = _
      simp (config := {decide := true}) only [s144, putSelf, putOther, idx] <;> rfl)
    (ev := quiet e 144) (Event.mk.injEq .. |>.mpr ⟨H144.pc,H144.sp,rfl,rfl⟩)
  let s148 := cpuPut (cpuAdvance s144 4) 31 (bit m a i false)
  obtain ⟨u148,step148,H152⟩ := setReg H148 (by decide) (by decide) (alu 29 29 31 .OR)
    (by decide) (decode148 _ H148.board) (retireOR _ _ H148.agree H148.board _ _ _) rfl
    29 (acc ||| bit m a i false) (by decide) (by
      change cpuPut (cpuAdvance s148 4) 29 (s148.reg 29 ||| s148.reg 31) = _
      simp (config := {decide := true}) only [s148, s144, putSelf, putOther, bits] <;> rfl)
    (ev := quiet e 148) (Event.mk.injEq .. |>.mpr ⟨H148.pc,H148.sp,rfl,rfl⟩)
  let s152 := cpuPut (cpuAdvance s148 4) 29 (acc ||| bit m a i false)
  obtain ⟨u152,step152,H156⟩ := setReg H152 (by decide) (by decide) (immediate 28 28 1 .XORI)
    (by decide) (decode152 _ H152.board) (retireXORI _ _ H152.agree H152.board _ _ _) rfl
    28 ((indexWord m a i >>> (6 : Nat)) ^^^ 1#64) (by decide) (by
      change cpuPut (cpuAdvance s152 4) 28 (s152.reg 28 ^^^ 1#64) = _
      simp (config := {decide := true}) only [s152, s148, s144, putSelf, putOther, hs] <;> rfl)
    (ev := quiet e 152) (Event.mk.injEq .. |>.mpr ⟨H152.pc,H152.sp,rfl,rfl⟩)
  let s156 := cpuPut (cpuAdvance s152 4) 28 ((indexWord m a i >>> (6 : Nat)) ^^^ 1#64)
  have last := scan156 ha he i n lt next H156 mem
    (by simp (config := {decide := true}) only [s156, s152, s148, s144, putSelf, putOther, ix])
    (by simp (config := {decide := true}) only [s156, s152, s148, s144, putSelf, putOther, row])
    (acc ||| bit m a i false) hi (by simp (config := {decide := true}) only [s156, s152, s148, s144, putSelf, putOther])
    (by simp (config := {decide := true}) only [s156, s152, s148, s144, putSelf, putOther, high]) ((more _ _ _ _ _ _).symm.trans ok)
    (by simp (config := {decide := true}) only [s156, s152, s148, s144, putSelf, putOther, hd])
    (by simp (config := {decide := true}) only [s156, s152, s148, s144, putSelf, putOther, idx])
    (by simp (config := {decide := true}) only [s156, s152, s148, s144, putSelf, putOther, hs])
  exact step140.pre (step144.pre (step148.pre (step152.pre (last))))

private theorem scan116 (ha : admitted e m a) (he : Entry m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    {s116 : CPU} (H116 : Ready e 116 u s116) (mem : s116.mem = m)
    (ix : s116.reg 5 = addr i) (row : s116.reg 10 = addr (atIndex a i))
    (acc hi : Addr) (bits : s116.reg 29 = acc) (high : s116.reg 30 = hi)
    (ok : search m a i (n+1) acc hi = ref m a)
    (diff : s116.reg 6 = rootDiff m (atIndex a i) a.root) :
    Runs e m a u s116 (readLog e 116 (atIndex a i+56) :: quiet e 120 :: quiet e 124 ::
      readLog e 128 (atIndex a i+32) :: quiet e 132 :: quiet e 136 ::
      quiet e 140 :: quiet e 144 :: quiet e 148 ::
      quiet e 152 :: quiet e 156 :: quiet e 160 ::
      quiet e 164 :: quiet e 168 :: quiet e 172 :: quiet e 176 :: quiet e 180 :: scan e a (i+1) n) := by

  have space : i*a.stride+72 ≤ a.count*a.stride := by unfold Args.stride;omega
  have fits : Fits (atIndex a i) 72 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 72 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset space
  have allow (q) (hq : Within (atIndex a i) 72 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  obtain ⟨u116,step116,H120⟩ := read ha H116 (by decide) (by decide) 10 (atIndex a i) 72
    (by exact row) mem fits (alignedAt he i) win allow 7 56
    (by decide) (by decide) (by decide) (by decide) (decode116 _ H116.board)
  let s120 := cpuPut (cpuAdvance s116 4) 7 (addr (u64At m ((atIndex a i)+56)))
  obtain ⟨u120,step120,H124⟩ := setReg H120 (by decide) (by decide) (immediate 7 7 2 .XORI)
    (by decide) (decode120 _ H120.board) (retireXORI _ _ H120.agree H120.board _ _ _) rfl
    7 (addr (u64At m (atIndex a i + 56)) ^^^ 2#64) (by decide) (by
      change cpuPut (cpuAdvance s120 4) 7 (s120.reg 7 ^^^ 2#64) = _
      simp (config := {decide := true}) only [s120, putSelf, putOther])
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  let s124 := cpuPut (cpuAdvance s120 4) 7 (addr (u64At m (atIndex a i + 56)) ^^^ 2#64)
  obtain ⟨u124,step124,H128⟩ := setReg H124 (by decide) (by decide) (alu 6 6 7 .OR)
    (by decide) (decode124 _ H124.board) (retireOR _ _ H124.agree H124.board _ _ _) rfl
    6 (rootDiff m (atIndex a i) a.root ||| (addr (u64At m (atIndex a i + 56)) ^^^ 2#64)) (by decide) (by
      change cpuPut (cpuAdvance s124 4) 6 (s124.reg 6 ||| s124.reg 7) = _
      simp (config := {decide := true}) only [s124, s120, putSelf, putOther, diff])
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s128 := cpuPut (cpuAdvance s124 4) 6 (rootDiff m (atIndex a i) a.root ||| (addr (u64At m (atIndex a i + 56)) ^^^ 2#64))
  obtain ⟨u128,step128,H132⟩ := read ha H128 (by decide) (by decide) 10 (atIndex a i) 72
    (by simp (config := {decide := true}) only [s128, s124, s120, putSelf, putOther, row]) mem fits (alignedAt he i) win allow 7 32
    (by decide) (by decide) (by decide) (by decide) (decode128 _ H128.board)
  let s132 := cpuPut (cpuAdvance s128 4) 7 (addr (u64At m ((atIndex a i)+32)))
  obtain ⟨u132,step132,H136⟩ := setReg H132 (by decide) (by decide) (shift 28 7 6 .SRLI)
    (by decide) (decode132 _ H132.board) (retireSrl _ _ H132.agree H132.board _ _ _) rfl
    28 (indexWord m a i >>> (6 : Nat)) (by decide) (by
      change cpuPut (cpuAdvance s132 4) 28 (s132.reg 7 >>> (6 : Nat)) = _
      simp (config := {decide := true}) only [s132, s128, s124, s120, putSelf, putOther];rfl)
    (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
  let s136 := cpuPut (cpuAdvance s132 4) 28 (indexWord m a i >>> (6 : Nat))
  obtain ⟨u136,step136,H140⟩ := setReg H136 (by decide) (by decide) (alu 31 6 28 .OR)
    (by decide) (decode136 _ H136.board) (retireOR _ _ H136.agree H136.board _ _ _) rfl
    31 (mismatch m a i false) (by decide) (by
      change cpuPut (cpuAdvance s136 4) 31 (s136.reg 6 ||| s136.reg 28) = _
      simp (config := {decide := true}) only [s136, s132, s128, s124, s120, putSelf, putOther, mismatch, show addr (part false) = 0#64 from rfl, BitVec.xor_zero] <;> rfl)
    (ev := quiet e 136) (Event.mk.injEq .. |>.mpr ⟨H136.pc,H136.sp,rfl,rfl⟩)
  let s140 := cpuPut (cpuAdvance s136 4) 31 (mismatch m a i false)
  have last := scan140 ha he i n lt next H140 mem
    (by simp (config := {decide := true}) only [s140, s136, s132, s128, s124, s120, putSelf, putOther, ix])
    (by simp (config := {decide := true}) only [s140, s136, s132, s128, s124, s120, putSelf, putOther, row])
    acc hi (by simp (config := {decide := true}) only [s140, s136, s132, s128, s124, s120, putSelf, putOther, bits])
    (by simp (config := {decide := true}) only [s140, s136, s132, s128, s124, s120, putSelf, putOther, high])
    ok (by simp (config := {decide := true}) only [s140, s136, s132, s128, s124, s120, putSelf, putOther] <;> rfl)
    (by simp (config := {decide := true}) only [s140, s136, s132, s128, s124, s120, putSelf, putOther] <;> rfl)
    (by simp (config := {decide := true}) only [s140, s136, s132, s128, s124, s120, putSelf, putOther] <;> rfl)
    (by simp (config := {decide := true}) only [s140, s136, s132, s128, s124, s120, putSelf, putOther] <;> rfl)
  exact step116.pre (step120.pre (step124.pre (step128.pre (step132.pre (step136.pre (last))))))

private theorem scan84 (ha : admitted e m a) (he : Entry m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    {s84 : CPU} (H84 : Ready e 84 u s84) (mem : s84.mem = m)
    (ix : s84.reg 5 = addr i) (row : s84.reg 10 = addr (atIndex a i))
    (acc hi : Addr) (bits : s84.reg 29 = acc) (high : s84.reg 30 = hi)
    (ok : search m a i (n+1) acc hi = ref m a)
    (diff : s84.reg 6 = (lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8))) :
    Runs e m a u s84 (readLog e 84 (atIndex a i+16) :: readLog e 88 (a.root+16) :: quiet e 92 ::
      quiet e 96 :: readLog e 100 (atIndex a i+24) :: readLog e 104 (a.root+24) ::
      quiet e 108 :: quiet e 112 :: readLog e 116 (atIndex a i+56) ::
      quiet e 120 :: quiet e 124 :: readLog e 128 (atIndex a i+32) ::
      quiet e 132 :: quiet e 136 :: quiet e 140 ::
      quiet e 144 :: quiet e 148 :: quiet e 152 ::
      quiet e 156 :: quiet e 160 ::
      quiet e 164 :: quiet e 168 :: quiet e 172 :: quiet e 176 :: quiet e 180 :: scan e a (i+1) n) := by
  have root : s84.reg 11 = addr a.root :=
    (H84.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))

  have space : i*a.stride+72 ≤ a.count*a.stride := by unfold Args.stride;omega
  have fits : Fits (atIndex a i) 72 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 72 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset space
  have allow (q) (hq : Within (atIndex a i) 72 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  obtain ⟨u84,step84,H88⟩ := read ha H84 (by decide) (by decide) 10 (atIndex a i) 72
    (by exact row) mem fits (alignedAt he i) win allow 7 16
    (by decide) (by decide) (by decide) (by decide) (decode84 _ H84.board)
  let s88 := cpuPut (cpuAdvance s84 4) 7 (addr (u64At m ((atIndex a i)+16)))
  obtain ⟨u88,step88,H92⟩ := read ha H88 (by decide) (by decide) 11 a.root 32
    (by simp (config := {decide := true}) only [s88, putSelf, putOther, root]) mem he.rootFit he.rootAligned ha.2.2.2.2.1 (fun _ w => Or.inr (Or.inr w)) 28 16
    (by decide) (by decide) (by decide) (by decide) (decode88 _ H88.board)
  let s92 := cpuPut (cpuAdvance s88 4) 28 (addr (u64At m (a.root+16)))
  obtain ⟨u92,step92,H96⟩ := setReg H92 (by decide) (by decide) (alu 7 7 28 .XOR)
    (by decide) (decode92 _ H92.board) (retireXOR _ _ H92.agree H92.board _ _ _) rfl
    7 (lane m (atIndex a i + 16) (a.root + 16)) (by decide) (by
      change cpuPut (cpuAdvance s92 4) 7 (s92.reg 7 ^^^ s92.reg 28) = _
      simp (config := {decide := true}) only [s92, s88, putSelf, putOther];rfl)
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 7 (lane m (atIndex a i + 16) (a.root + 16))
  obtain ⟨u96,step96,H100⟩ := setReg H96 (by decide) (by decide) (alu 6 6 7 .OR)
    (by decide) (decode96 _ H96.board) (retireOR _ _ H96.agree H96.board _ _ _) rfl
    6 ((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) ||| lane m (atIndex a i+16) (a.root+16)) (by decide) (by
      change cpuPut (cpuAdvance s96 4) 6 (s96.reg 6 ||| s96.reg 7) = _
      simp (config := {decide := true}) only [s96, s92, s88, putSelf, putOther, diff])
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 6 ((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) ||| lane m (atIndex a i+16) (a.root+16))
  obtain ⟨u100,step100,H104⟩ := read ha H100 (by decide) (by decide) 10 (atIndex a i) 72
    (by simp (config := {decide := true}) only [s100, s96, s92, s88, putSelf, putOther, row]) mem fits (alignedAt he i) win allow 7 24
    (by decide) (by decide) (by decide) (by decide) (decode100 _ H100.board)
  let s104 := cpuPut (cpuAdvance s100 4) 7 (addr (u64At m ((atIndex a i)+24)))
  obtain ⟨u104,step104,H108⟩ := read ha H104 (by decide) (by decide) 11 a.root 32
    (by simp (config := {decide := true}) only [s104, s100, s96, s92, s88, putSelf, putOther, root]) mem he.rootFit he.rootAligned ha.2.2.2.2.1 (fun _ w => Or.inr (Or.inr w)) 28 24
    (by decide) (by decide) (by decide) (by decide) (decode104 _ H104.board)
  let s108 := cpuPut (cpuAdvance s104 4) 28 (addr (u64At m (a.root+24)))
  obtain ⟨u108,step108,H112⟩ := setReg H108 (by decide) (by decide) (alu 7 7 28 .XOR)
    (by decide) (decode108 _ H108.board) (retireXOR _ _ H108.agree H108.board _ _ _) rfl
    7 (lane m (atIndex a i + 24) (a.root + 24)) (by decide) (by
      change cpuPut (cpuAdvance s108 4) 7 (s108.reg 7 ^^^ s108.reg 28) = _
      simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putSelf, putOther];rfl)
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 7 (lane m (atIndex a i + 24) (a.root + 24))
  obtain ⟨u112,step112,H116⟩ := setReg H112 (by decide) (by decide) (alu 6 6 7 .OR)
    (by decide) (decode112 _ H112.board) (retireOR _ _ H112.agree H112.board _ _ _) rfl
    6 (((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) ||| lane m (atIndex a i+16) (a.root+16)) ||| lane m (atIndex a i+24) (a.root+24)) (by decide) (by
      change cpuPut (cpuAdvance s112 4) 6 (s112.reg 6 ||| s112.reg 7) = _
      simp (config := {decide := true}) only [s112, s108, s104, s100, s96, s92, s88, putSelf, putOther, diff])
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 6 (((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) ||| lane m (atIndex a i+16) (a.root+16)) ||| lane m (atIndex a i+24) (a.root+24))
  have last := scan116 ha he i n lt next H116 mem
    (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, s92, s88, putSelf, putOther, ix])
    (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, s92, s88, putSelf, putOther, row])
    acc hi (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, s92, s88, putSelf, putOther, bits])
    (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, s92, s88, putSelf, putOther, high])
    ok (by simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, s92, s88, putSelf, putOther] <;> rfl)
  exact step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (step104.pre (step108.pre (step112.pre (last))))))))

private theorem scan56 (ha : admitted e m a) (he : Entry m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    {s56 : CPU} (H56 : Ready e 56 u s56) (mem : s56.mem = m)
    (ix : s56.reg 5 = addr i) (row : s56.reg 10 = addr (atIndex a i))
    (acc hi : Addr) (bits : s56.reg 29 = acc) (high : s56.reg 30 = hi)
    (ok : search m a i (n+1) acc hi = ref m a) :
    Runs e m a u s56 (readLog e 56 (atIndex a i+0) :: readLog e 60 (a.root+0) :: quiet e 64 ::
      readLog e 68 (atIndex a i+8) :: readLog e 72 (a.root+8) :: quiet e 76 ::
      quiet e 80 :: readLog e 84 (atIndex a i+16) :: readLog e 88 (a.root+16) ::
      quiet e 92 :: quiet e 96 :: readLog e 100 (atIndex a i+24) ::
      readLog e 104 (a.root+24) :: quiet e 108 :: quiet e 112 ::
      readLog e 116 (atIndex a i+56) :: quiet e 120 :: quiet e 124 ::
      readLog e 128 (atIndex a i+32) :: quiet e 132 :: quiet e 136 ::
      quiet e 140 :: quiet e 144 :: quiet e 148 ::
      quiet e 152 :: quiet e 156 :: quiet e 160 ::
      quiet e 164 :: quiet e 168 :: quiet e 172 :: quiet e 176 :: quiet e 180 :: scan e a (i+1) n) := by
  have root : s56.reg 11 = addr a.root :=
    (H56.unchanged 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))

  have space : i*a.stride+72 ≤ a.count*a.stride := by unfold Args.stride;omega
  have fits : Fits (atIndex a i) 72 := by
    have := he.tableFit
    unfold atIndex
    unfold Fits at this ⊢
    omega
  have win : RAMWindow (addr (atIndex a i)) 72 := by
    rw [atIndex,show addr (a.table + i * a.stride) = addr a.table + addr (i * a.stride) from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset space
  have allow (q) (hq : Within (atIndex a i) 72 q) : contract.readable m a q := by
    apply Or.inl
    unfold Within at hq ⊢
    unfold atIndex at hq
    omega
  obtain ⟨u56,step56,H60⟩ := read ha H56 (by decide) (by decide) 10 (atIndex a i) 72
    (by exact row) mem fits (alignedAt he i) win allow 6 0
    (by decide) (by decide) (by decide) (by decide) (decode56 _ H56.board)
  let s60 := cpuPut (cpuAdvance s56 4) 6 (addr (u64At m ((atIndex a i)+0)))
  obtain ⟨u60,step60,H64⟩ := read ha H60 (by decide) (by decide) 11 a.root 32
    (by simp (config := {decide := true}) only [s60, putSelf, putOther, root]) mem he.rootFit he.rootAligned ha.2.2.2.2.1 (fun _ w => Or.inr (Or.inr w)) 7 0
    (by decide) (by decide) (by decide) (by decide) (decode60 _ H60.board)
  let s64 := cpuPut (cpuAdvance s60 4) 7 (addr (u64At m (a.root+0)))
  obtain ⟨u64,step64,H68⟩ := setReg H64 (by decide) (by decide) (alu 6 6 7 .XOR)
    (by decide) (decode64 _ H64.board) (retireXOR _ _ H64.agree H64.board _ _ _) rfl
    6 (lane m (atIndex a i) a.root) (by decide) (by
      change cpuPut (cpuAdvance s64 4) 6 (s64.reg 6 ^^^ s64.reg 7) = _
      simp (config := {decide := true}) only [s64, s60, putSelf, putOther];rfl)
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 6 (lane m (atIndex a i) a.root)
  obtain ⟨u68,step68,H72⟩ := read ha H68 (by decide) (by decide) 10 (atIndex a i) 72
    (by simp (config := {decide := true}) only [s68, s64, s60, putSelf, putOther, row]) mem fits (alignedAt he i) win allow 7 8
    (by decide) (by decide) (by decide) (by decide) (decode68 _ H68.board)
  let s72 := cpuPut (cpuAdvance s68 4) 7 (addr (u64At m ((atIndex a i)+8)))
  obtain ⟨u72,step72,H76⟩ := read ha H72 (by decide) (by decide) 11 a.root 32
    (by simp (config := {decide := true}) only [s72, s68, s64, s60, putSelf, putOther, root]) mem he.rootFit he.rootAligned ha.2.2.2.2.1 (fun _ w => Or.inr (Or.inr w)) 28 8
    (by decide) (by decide) (by decide) (by decide) (decode72 _ H72.board)
  let s76 := cpuPut (cpuAdvance s72 4) 28 (addr (u64At m (a.root+8)))
  obtain ⟨u76,step76,H80⟩ := setReg H76 (by decide) (by decide) (alu 7 7 28 .XOR)
    (by decide) (decode76 _ H76.board) (retireXOR _ _ H76.agree H76.board _ _ _) rfl
    7 (lane m (atIndex a i + 8) (a.root + 8)) (by decide) (by
      change cpuPut (cpuAdvance s76 4) 7 (s76.reg 7 ^^^ s76.reg 28) = _
      simp (config := {decide := true}) only [s76, s72, s68, s64, s60, putSelf, putOther];rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 7 (lane m (atIndex a i + 8) (a.root + 8))
  obtain ⟨u80,step80,H84⟩ := setReg H80 (by decide) (by decide) (alu 6 6 7 .OR)
    (by decide) (decode80 _ H80.board) (retireOR _ _ H80.agree H80.board _ _ _) rfl
    6 (lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) (by decide) (by
      change cpuPut (cpuAdvance s80 4) 6 (s80.reg 6 ||| s80.reg 7) = _
      simp (config := {decide := true}) only [s80, s76, s72, s68, s64, s60, putSelf, putOther])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 6 (lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8))
  have last := scan84 ha he i n lt next H84 mem
    (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, ix])
    (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, row])
    acc hi (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, bits])
    (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, putSelf, putOther, high])
    ok (by simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, putSelf, putOther] <;> rfl)
  exact step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (step76.pre (step80.pre (last)))))))


private theorem loop (ha : admitted e m a) (he : Entry m a)
    (n i : Nat) (total : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i <;> (
    intro u s12 H12 mem ix row acc hi bits high ok
    have query : s12.reg 12 = addr a.query :=
      (H12.unchanged 12 (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList]))
    obtain ⟨u12,step12,H16⟩ := read ha H12 (by decide) (by decide) 12 a.query 200
      (by exact query) mem he.queryFit he.queryAligned ha.2.2.2.1 (fun _ w => Or.inr (Or.inl w)) 6 8
      (by decide) (by decide) (by decide) (by decide) (decode12 _ H12.board)
    let s16 := cpuPut (cpuAdvance s12 4) 6 (addr (u64At m (a.query+8)))
    have target : s16.pc + (40#13).signExtend 64 = pcAt e 56 := by
      rw [H16.pc,pcAt,BitVec.add_assoc];rfl
    have low : Sail.BitVec.access (s16.pc + (40#13).signExtend 64) 0 = 0#1 := by
      apply access0_of_mod2
      rw [target,pcAt,pcNat H16.code (by decide)]
      have := H16.code.aligned
      omega
    have limit : s16.reg 6 = addr a.count := by rw [← he.countEq]; exact putSelf s12 4 6 _ (by decide)
    have count : s16.reg 5 = addr i := (putOther s12 4 6 5 _ (by decide)).trans ix
    have ptr : s16.reg 10 = addr (atIndex a i) := (putOther s12 4 6 10 _ (by decide)).trans row
    have bitmap : s16.reg 29 = acc := (putOther s12 4 6 29 _ (by decide)).trans bits
    have top : s16.reg 30 = hi := (putOther s12 4 6 30 _ (by decide)).trans high
    have cond : cpuStep s16 (br 5 6 40 .BLTU) =
        if i < a.count then {s16 with pc := pcAt e 56} else {s16 with pc := pcAt e 20} := by
      have bound := countBound he
      change (if decide ((s16.reg 5).toNat < (s16.reg 6).toNat) then {s16 with pc := s16.pc + (40#13).signExtend 64}
        else cpuAdvance s16 4) = _
      have adv : cpuAdvance s16 4 = {s16 with pc := pcAt e 20} := by
        have p := advanceAt (s := s16) (i := 16) H16.pc 4
        change {s16 with pc := (cpuAdvance s16 4).pc} = _
        rw [p];rfl
      simp only [count,limit,decide_eq_true_eq,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : i < 2^64),target,adv]
    have jump := branch H16 (by decide) (by decide) (br 5 6 40 .BLTU)
      (by decide) (decode16 _ H16.board) (retireBltu _ _ H16.agree H16.board 5 6 40 low) rfl)
  · obtain ⟨v,step16,H20⟩ := jump 20 (cond.trans (ite_eq_right (by omega))) rfl
    exact step12.pre (step16.pre (conclude ha he H20 mem acc hi bitmap top ok))
  · rename_i n ih
    obtain ⟨v,step16,H56⟩ := jump 56 (cond.trans (ite_eq_left (by omega))) rfl
    exact step12.pre (step16.pre (scan56 ha he i n (by omega) (ih (i+1) (by omega))
      H56 mem count ptr acc hi bitmap top ok))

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
  obtain ⟨u0,step0,H4⟩ := setReg H0 (by decide) (by decide) (addi 5 0 0)
    (by decide) (decode0 _ H0.board) (retireAddi _ _ H0.agree H0.board _ _ _) rfl
    5 0 (by decide) rfl
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s0 4) 5 0
  obtain ⟨u4,step4,H8⟩ := setReg H4 (by decide) (by decide) (addi 29 0 0)
    (by decide) (decode4 _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    29 0 (by decide) rfl
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 29 0
  obtain ⟨u8,step8,H12⟩ := setReg H8 (by decide) (by decide) (addi 30 0 0)
    (by decide) (decode8 _ H8.board) (retireAddi _ _ H8.agree H8.board _ _ _) rfl
    30 0 (by decide) rfl
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 30 0
  have row : s12.reg 10 = addr (atIndex a 0) := by
    simp (config := {decide := true}) only [s12,s8,s4,putOther,atIndex,Nat.zero_mul,Nat.add_zero]
    exact h.argRegs 0 (by simp [argsList])
  have at0 : s12.reg 5 = addr 0 := by
    simp (config := {decide := true}) only [s12,s8,s4,putOther,putSelf]
  have run := loop ha he a.count 0 (Nat.zero_add _) H12 (funext h.memory) at0 row 0 0
    (by simp (config := {decide := true}) only [s12,s8,putOther,putSelf]) (putSelf s8 4 30 _ (by decide)) (ref_eq he).symm
  obtain ⟨f,hw,ret,sys,w,frame⟩ := step0.pre (step4.pre (step8.pre run))
  exact ⟨⟨f,hw,⟨ret,sys⟩,w,frame⟩⟩

end Lantern.Proofs.RISCV64.NodeColumnsHeld
