import LanternProofs.RISCV64.lantern_node_aggregate.Body
import LanternProofs.RISCV64.ProduceTakesSlashing.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.ProduceTakesSlashing

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceTakesSlashing
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl retireSll)
open lantern_store_size (retireBne retireBltu retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 5 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 10 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 16 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 80 ∨ off = 88) :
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 17 → r ≠ 30 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 31 →  s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u



private theorem Ready.sp {e : Env} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (hr : r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 10 ∧ r ≠ 29 ∧ r ≠ 28 ∧ r ≠ 17 ∧ r ≠ 30 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 31) : s.reg r = e.cpu.reg r := by
  obtain ⟨n5,n6,n7,n10,n29,n28,n11,n13,n14,n15,n16,n31⟩ := hr
  exact h.saved r n5 n6 n7 n10 n29 n28 n11 n13 n14 n15 n16 n31

private theorem Ready.even (h : Ready e k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 236) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 236)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 29 → r ≠ 28 → r ≠ 17 → r ≠ 30 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 31 →  t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 236)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 29 ∨ dst = 28 ∨ dst = 17 ∨ dst = 30 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst = 31)
    (cpu : cpuStep s op = cpuPut (cpuAdvance s 4) dst val)
    (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev) :
    let dest := cpuPut (cpuAdvance s 4) dst val
    ∃ v, Fragment e u s v dest ev ∧ Ready e (k+4) v dest := by
  refine exec32 h even lim op wide dec rt nr cpu obs ?_ ?_ ?_
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact advanceAt (s := s) (i := k) h.pc 4
  · rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.code
  intro r h5 h6 h7 h10 h13 h28 w11 w13 w14 w15 w16 w31
  have ne : r ≠ dst := by rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (putOther _ _ _ _ _ ne).trans (h.saved _ h5 h6 h7 h10 h13 h28 w11 w13 w14 w15 w16 w31)

private theorem read (ha : admitted e m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 236)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 80 ∨ off = 88)
    (small : rd = 5 ∨ rd = 17 ∨ rd = 28 ∨ rd = 31)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (readAt rd base (BitVec.ofNat 12 off))) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n input mem hf al ram allowed
    rd off ok (by rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have ret : Retired e.canRead u s 4 (readAt rd base (BitVec.ofNat 12 off)) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ (by rcases small with rfl|rfl|rfl|rfl <;> decide) cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem close (ha : admitted e m a) (h : Ready e k u s)
    (ok : contract.result m a (s.reg 10).toNat s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q))
    (evenK : k%2 = 0) (lim : k+4 ≤ 236)
    (wide : isRVC (half k) = false) (dec : Dec32 u k wideRet) :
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

private theorem branch (h : Ready e k u s) (even : k%2 = 0) (lim : k+4 ≤ 236)
    (op : instruction) (wide : isRVC (half k) = false)
    (dec : Dec32 u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



private theorem finishStatus (ha : admitted e m a) (h : Ready e 228 u s)
    (ok : contract.result m a 0 s.mem ∧ (∀ q, ¬contract.writable m a q → s.mem q = m q)) :
    Runs e m a u s [quiet e 228,quiet e 232] := by
  obtain ⟨v,frag,rdy⟩ := setReg h (by decide) (by decide) (addi 10 0 0) (by decide)
    (decode228 _ h.board) (retireAddi _ _ h.agree h.board 10 0 0) rfl 10 0 (by decide)
    rfl (ev := quiet e 228) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact frag.pre (close ha rdy (by exact ok) (by decide) (by decide) (by decide) (decode232 _ rdy.board))

private theorem commit224 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 224 u s) (mem : s.mem = m) (value : s.reg 5 = addr (ref a))
    (hv : ref a < 2^64) :
    Runs e m a u s [writeLog e 224 a.out,quiet e 228,quiet e 232] := by
  have ptr : s.reg 13 + (0#12).signExtend 64 = addr a.out :=
    (BitVec.add_zero _).trans ((h.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList])))
  let post := store64Mem s.mem (addr a.out) (addr (ref a))
  let dest := { cpuAdvance s 4 with mem := post }
  have hf := he.outFits
  have aligned : (addr a.out).toNat % 8 = 0 := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    exact he.outAligned
  have rt : Retired e.canRead u s 4 publish :=
    NodeForkLimit.retire_store_8 u s h.agree h.board 4 5 13 0
      (ptr.symm ▸ ha.2.2.2.2.2) (ptr.symm ▸ aligned)
  have cpu : cpuStep s publish = dest := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13 + (0#12).signExtend 64) (s.reg 5) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s publish,none⟩ : Event) = writeLog e 224 a.out :=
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
  obtain ⟨v,frag,rdy⟩ := exec32 h (by decide) (by decide) publish (by decide) (decode224 _ h.board)
    rt rfl cpu obs (j := 228) (advanceAt (s := s) (i := 224) h.pc 4) code h.saved
  exact frag.pre (finishStatus ha rdy ⟨⟨rfl,hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,
    fun x hx => (frame x hx).trans (congrFun mem x)⟩)


def shortLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,4⟩],none⟩
private theorem loadShort (ha : admitted e m a) (he : Entry m a) (h : Ready e k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 236) (mem : s.mem = m)
    (rd rs : Reg) (imm : BitVec 12) (p : Nat) (ptr : s.reg rs + imm.signExtend 64 = addr p)
    (fit : a.bytes ≤ p ∧ p+4 ≤ a.bytes + a.size) (al : p % 4 = 0)
    (small : rd = 5 ∨ rd = 7 ∨ rd = 15)
    (wide : isRVC (half k) = false) (dec : Dec32 u k (lwu rd rs imm)) :
    let t := cpuPut (cpuAdvance s 4) rd (addr (u32At m p))
    ∃ v, Fragment e u s v t (shortLog e k p) ∧ Ready e (k+4) v t := by
  have hf := he.bytesFit
  unfold Fits at hf
  have win : RAMWindow (s.reg rs + imm.signExtend 64) 4 := by
    rw [ptr,show addr p = addr a.bytes + addr (p-a.bytes) by rw [← BitVec.ofNat_add];congr 1;omega]
    exact ha.2.2.2.1.offset (by omega)
  have aligned : (s.reg rs + imm.signExtend 64).toNat % 4 = 0 := by
    rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),al]
  have perm : canReadSpan e.canRead (s.reg rs + imm.signExtend 64) 4 = true := by
    rw [ptr]
    apply bytePermissions
    intro j hj
    apply ha.2.1.readPerm
    apply Or.inl
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p+j < 2^64)]
    omega
  have rt : Retired e.canRead u s 4 (lwu rd rs imm) :=
    lantern_node_aggregate.retire_load_4 u s h.agree h.board 4 rs rd imm win aligned perm
  apply setReg h even lim _ wide dec rt rfl rd _ (by rcases small with rfl|rfl|rfl <;> decide)
  · change cpuPut _ _ ((read32Mem s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64) = _
    rw [ptr,mem]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,lantern_node_aggregate.readOffsetNat m p (by unfold Fits;omega),BitVec.toNat_ofNat]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk false x 4]) ptr,rfl⟩

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



private theorem regPC (s : CPU) (p : Addr) (r : Reg) : ({s with pc := p} : CPU).reg r = s.reg r := rfl

private theorem joinWords (m : Lantern.Reference.Memory) (p : Nat) :
    addr (u32At m p) ||| (addr (u32At m (p+4)) <<< (32 : Nat)) = addr (u64At m p) := by
  have low : u32At m p < 2^32 := GetMaxPayloadGasLimit.readLE_lt m p 4
  have high : u32At m (p+4) < 2^32 := GetMaxPayloadGasLimit.readLE_lt m (p+4) 4
  have eq : u64At m p = 2^32 * u32At m (p+4) + u32At m p := by
    simp only [u64At,u32At,readLE,Nat.add_assoc,Nat.reduceAdd]
    omega
  have fit := SeenSize.u64At_lt m p
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.or_comm,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : u32At m (p+4) < 2^64),
    Nat.mod_eq_of_lt (by omega : u32At m p < 2^64),Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt (by omega : u32At m (p+4) * 2^32 < 2^64),Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt low,eq]


def observe (e : Env) (a : Args) (r : Row) : Event :=
  ⟨pcAt e (4*r.1),e.cpu.reg 2,match r.2 with
    | .quiet => []
    | .src d k => [⟨false,addr (a.bytes+d),k⟩]
    | .len d => [⟨false,addr (a.lengths+d),8⟩]
    | .draftWord d => [⟨false,addr (a.records+d),8⟩]
    | .flag => [⟨true,addr a.out,8⟩], none⟩

def footprint (e : Env) (a : Args) := (path .rv a).map (observe e a)

private theorem addrVal {x : Nat} (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

private def W (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Obligation :=
  fun k n rows => match k with
  | .p0 => ∀ (u : SailMachine) (s : CPU), Ready e 0 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 11 = addr (a.lengths) → s.reg 12 = addr (a.records) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p1 => ∀ (u : SailMachine) (s : CPU), Ready e 12 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 11 = addr (a.lengths) → s.reg 12 = addr (a.records) →
      s.reg 17 = addr (a.size) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p2 => ∀ (u : SailMachine) (s : CPU), Ready e 20 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 11 = addr (a.lengths) → s.reg 12 = addr (a.records) →
      s.reg 17 = addr (a.size) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p3 => ∀ (u : SailMachine) (s : CPU), Ready e 32 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 11 = addr (a.lengths) → s.reg 12 = addr (a.records) →
      s.reg 17 = addr (a.size) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p4 => ∀ (u : SailMachine) (s : CPU), Ready e 44 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 11 = addr (a.lengths) → s.reg 12 = addr (a.records) →
      s.reg 17 = addr (a.size) → s.reg 15 = addr (a.mid) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p5 => ∀ (u : SailMachine) (s : CPU), Ready e 56 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 11 = addr (a.lengths) → s.reg 12 = addr (a.records) →
      s.reg 17 = addr (a.size) → s.reg 15 = addr (a.mid) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p6 => ∀ (u : SailMachine) (s : CPU), Ready e 64 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 11 = addr (a.lengths) → s.reg 12 = addr (a.records) →
      s.reg 17 = addr (a.size) → s.reg 15 = addr (a.mid) → s.reg 16 = addr (a.mid+228) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p7 => ∀ (u : SailMachine) (s : CPU), Ready e 76 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 11 = addr (a.lengths) → s.reg 12 = addr (a.records) →
      s.reg 17 = addr (a.size) → s.reg 15 = addr (a.mid) → s.reg 16 = addr (a.mid+228) →
      s.reg 6 = addr (228) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p8 => ∀ (u : SailMachine) (s : CPU), Ready e 88 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 11 = addr (a.lengths) → s.reg 12 = addr (a.records) →
      s.reg 17 = addr (a.size) → s.reg 15 = addr (a.mid) → s.reg 16 = addr (a.mid+228) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p9 i j => ∀ (u : SailMachine) (s : CPU), Ready e 96 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p10 i j => ∀ (u : SailMachine) (s : CPU), Ready e 100 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p11 i j => ∀ (u : SailMachine) (s : CPU), Ready e 104 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p12 i j x y => ∀ (u : SailMachine) (s : CPU), Ready e 136 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) → s.reg 7 = addr (x) → s.reg 28 = addr (y) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p13 i j x => ∀ (u : SailMachine) (s : CPU), Ready e 140 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) → s.reg 7 = addr (x) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p14 i j x p => ∀ (u : SailMachine) (s : CPU), Ready e 144 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) → s.reg 7 = addr (x) → s.reg 29 = addr (p) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p15 i j x p => ∀ (u : SailMachine) (s : CPU), Ready e 148 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) → s.reg 7 = addr (x) → s.reg 29 = addr (p) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p16 i j x p => ∀ (u : SailMachine) (s : CPU), Ready e 164 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) → s.reg 7 = addr (x) → s.reg 29 = addr (p) →
      s.reg 30 = addr (a.records+p) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p17 i j x p => ∀ (u : SailMachine) (s : CPU), Ready e 172 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) → s.reg 7 = addr (x) → s.reg 29 = addr (p) →
      s.reg 30 = addr (a.records+p) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p18 i j => ∀ (u : SailMachine) (s : CPU), Ready e 192 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p19 i j => ∀ (u : SailMachine) (s : CPU), Ready e 196 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p20 i j => ∀ (u : SailMachine) (s : CPU), Ready e 204 u s → s.mem = m →
      s.reg 10 = addr (a.bytes) → s.reg 12 = addr (a.records) → s.reg 17 = addr (a.size) →
      s.reg 15 = addr (a.mid) → s.reg 31 = addr (used a.draft) → s.reg 14 = addr (i) →
      s.reg 16 = addr (j) →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p21 => ∀ (u : SailMachine) (s : CPU), Ready e 212 u s → s.mem = m →
      n = ref a → Runs e m a u s (rows.map (observe e a))
  | .p22 => ∀ (u : SailMachine) (s : CPU), Ready e 220 u s → s.mem = m →
      n = ref a → Runs e m a u s (rows.map (observe e a))


private theorem tailWindow {b n d : Nat} (win : RAMWindow (addr b) n)
    (h : d ≤ n) : RAMWindow (addr (b+d)) (n-d) := by
  rw [show addr (b+d) = addr b + addr d from BitVec.ofNat_add ..]
  exact win.offset (by omega)

private theorem tailWithin {b n d : Nat} {q : Address} (h : Within (b+d) (n-d) q) :
    Within b n q := by
  unfold Within at *
  omega

private theorem checkSizeTo21 (ha : admitted e m a) (he : Entry m a) (test : a.size < 464)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p0) vout (checkSize .rv ++ tail) := by
  intro u0 s0 H0 mem R10 R11 R12 answer
  obtain ⟨u1,F1,H1⟩ := read ha (s := s0) H0 (by decide) (by decide) 11 a.lengths 16 R11 mem he.lengthsFit he.lengthsAligned ha.2.2.1
    (fun _ hq => Or.inr (Or.inl hq)) 17 0 (by omega) (by decide) (by decide)
    (by decide) (decode0 _ H0.board)
  have D1 : addr (u64At m (a.lengths+0)) = addr (a.size) := by simp only [Nat.add_zero,he.sizeEq]
  rw [D1] at F1 H1
  let s1 := cpuPut (cpuAdvance s0 4) 17 (addr (a.size))
  obtain ⟨u2,F2,H2⟩ := setReg (s := s1) H1 (by decide) (by decide) (addi 5 0 464)
    (by decide) (decode4 _ H1.board) (retireAddi _ s1 H1.agree H1.board 5 0 464) rfl
    5 (addr (464)) (by decide) rfl
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  let s2 := cpuPut (cpuAdvance s1 4) 5 (addr (464))
  have small := he.small
  have V17 : s2.reg 17 = addr (a.size) := by
    simp (config := {decide := true}) only [s2, s1, putSelf, putOther, regPC] <;> rfl
  have V5 : s2.reg 5 = addr (464) := by
    simp (config := {decide := true}) only [s2, s1, putSelf, putOther, regPC] <;> rfl
  have test2 : ((s2.reg 17).toNat < (s2.reg 5).toNat) := by
    rw [V17,V5]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.size) < 2^64), addrVal (by omega : (464) < 2^64)]
    omega
  obtain ⟨u3,F3,H3⟩ := branch (s := s2) H2 (by decide) (by decide) (br 17 5 204 .BLTU)
    (by decide) (decode8 _ H2.board) (retireBltu _ s2 H2.agree H2.board 17 5 204 (by
        apply access0_of_mod2
        change (s2.pc + (204#13).signExtend 64).toNat % 2 = 0
        rw [H2.pc,pcAt,BitVec.add_assoc,show addr 8 + (204#13).signExtend 64 = addr 212 from rfl,
          pcNat H2.code (by decide)]
        have := H2.code.aligned
        omega)) rfl 212 (by
      change (if decide ((s2.reg 17).toNat < (s2.reg 5).toNat) then {s2 with pc := s2.pc + (204#13).signExtend 64} else cpuAdvance s2 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test2]
      rw [H2.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s3 := {s2 with pc := pcAt e 212}
  exact F1.pre (F2.pre (F3.pre (rest u3 s3 H3 mem answer)))

private theorem checkSizeTo1 (ha : admitted e m a) (he : Entry m a) (test : ¬(a.size < 464))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p1) vout tail) :
    (W e m a) (.p0) vout (checkSize .rv ++ tail) := by
  intro u0 s0 H0 mem R10 R11 R12 answer
  obtain ⟨u1,F1,H1⟩ := read ha (s := s0) H0 (by decide) (by decide) 11 a.lengths 16 R11 mem he.lengthsFit he.lengthsAligned ha.2.2.1
    (fun _ hq => Or.inr (Or.inl hq)) 17 0 (by omega) (by decide) (by decide)
    (by decide) (decode0 _ H0.board)
  have D1 : addr (u64At m (a.lengths+0)) = addr (a.size) := by simp only [Nat.add_zero,he.sizeEq]
  rw [D1] at F1 H1
  let s1 := cpuPut (cpuAdvance s0 4) 17 (addr (a.size))
  obtain ⟨u2,F2,H2⟩ := setReg (s := s1) H1 (by decide) (by decide) (addi 5 0 464)
    (by decide) (decode4 _ H1.board) (retireAddi _ s1 H1.agree H1.board 5 0 464) rfl
    5 (addr (464)) (by decide) rfl
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  let s2 := cpuPut (cpuAdvance s1 4) 5 (addr (464))
  have small := he.small
  have V17 : s2.reg 17 = addr (a.size) := by
    simp (config := {decide := true}) only [s2, s1, putSelf, putOther, regPC] <;> rfl
  have V5 : s2.reg 5 = addr (464) := by
    simp (config := {decide := true}) only [s2, s1, putSelf, putOther, regPC] <;> rfl
  have test2 : ¬((s2.reg 17).toNat < (s2.reg 5).toNat) := by
    rw [V17,V5]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.size) < 2^64), addrVal (by omega : (464) < 2^64)]
    omega
  obtain ⟨u3,F3,H3⟩ := branch (s := s2) H2 (by decide) (by decide) (br 17 5 204 .BLTU)
    (by decide) (decode8 _ H2.board) (retireBltu _ s2 H2.agree H2.board 17 5 204 (by
        apply access0_of_mod2
        change (s2.pc + (204#13).signExtend 64).toNat % 2 = 0
        rw [H2.pc,pcAt,BitVec.add_assoc,show addr 8 + (204#13).signExtend 64 = addr 212 from rfl,
          pcNat H2.code (by decide)]
        have := H2.code.aligned
        omega)) rfl 12 (by
      change (if decide ((s2.reg 17).toNat < (s2.reg 5).toNat) then {s2 with pc := s2.pc + (204#13).signExtend 64} else cpuAdvance s2 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test2]
      exact congrArg (fun pc => {s2 with pc := pc}) (advanceAt (s := s2) H2.pc 4)) rfl
  let s3 := {s2 with pc := pcAt e 12}
  exact F1.pre (F2.pre (F3.pre (rest u3 s3 H3 mem
    (by simp (config := {decide := true}) only [s3, s2, s1, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s3, s2, s1, putSelf, putOther, regPC, R11] <;> rfl)
    (by simp (config := {decide := true}) only [s3, s2, s1, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s3, s2, s1, putSelf, putOther, regPC] <;> rfl) answer)))

private theorem checkAlignmentTo21 (_ha : admitted e m a) (_he : Entry m a) (test : a.size % 8 ≠ 0)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p1) vout (checkAlignment .rv ++ tail) := by
  intro u3 s3 H3 mem R10 R11 R12 R17 answer
  obtain ⟨u4,F4,H4⟩ := setReg (s := s3) H3 (by decide) (by decide) (immediate 5 17 7 .ANDI)
    (by decide) (decode12 _ H3.board) (lantern_seen_size.retireAndi _ s3 H3.agree H3.board 5 17 7) rfl
    5 (addr (a.size % 8)) (by decide) (by
      change cpuPut (cpuAdvance s3 4) 5 (s3.reg 17 &&& 7#64) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R17, lowBits] <;> rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s3 4) 5 (addr (a.size % 8))
  have V5 : s4.reg 5 = addr (a.size % 8) := by
    simp (config := {decide := true}) only [s4, putSelf, putOther, regPC] <;> rfl
  have V0 : s4.reg 0 = addr (0) := rfl
  have test4 : (s4.reg 5 ≠ s4.reg 0) := by
    rw [V5,V0]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.size % 8) < 2^64), addrVal (by omega : (0) < 2^64)]
    omega
  obtain ⟨u5,F5,H5⟩ := branch (s := s4) H4 (by decide) (by decide) (br 5 0 196 .BNE)
    (by decide) (decode16 _ H4.board) (retireBne _ s4 H4.agree H4.board 5 0 196 (by decide) (H4.even (by decide) (by decide))) rfl 212 (by
      change (if decide (s4.reg 5 ≠ s4.reg 0) then {s4 with pc := s4.pc + (196#13).signExtend 64} else cpuAdvance s4 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test4]
      rw [H4.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s5 := {s4 with pc := pcAt e 212}
  exact F4.pre (F5.pre (rest u5 s5 H5 mem answer))

private theorem checkAlignmentTo2 (_ha : admitted e m a) (_he : Entry m a) (test : ¬(a.size % 8 ≠ 0))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p2) vout tail) :
    (W e m a) (.p1) vout (checkAlignment .rv ++ tail) := by
  intro u3 s3 H3 mem R10 R11 R12 R17 answer
  obtain ⟨u4,F4,H4⟩ := setReg (s := s3) H3 (by decide) (by decide) (immediate 5 17 7 .ANDI)
    (by decide) (decode12 _ H3.board) (lantern_seen_size.retireAndi _ s3 H3.agree H3.board 5 17 7) rfl
    5 (addr (a.size % 8)) (by decide) (by
      change cpuPut (cpuAdvance s3 4) 5 (s3.reg 17 &&& 7#64) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R17, lowBits] <;> rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s3 4) 5 (addr (a.size % 8))
  have V5 : s4.reg 5 = addr (a.size % 8) := by
    simp (config := {decide := true}) only [s4, putSelf, putOther, regPC] <;> rfl
  have V0 : s4.reg 0 = addr (0) := rfl
  have test4 : ¬(s4.reg 5 ≠ s4.reg 0) := by
    rw [V5,V0]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.size % 8) < 2^64), addrVal (by omega : (0) < 2^64)]
    omega
  obtain ⟨u5,F5,H5⟩ := branch (s := s4) H4 (by decide) (by decide) (br 5 0 196 .BNE)
    (by decide) (decode16 _ H4.board) (retireBne _ s4 H4.agree H4.board 5 0 196 (by decide) (H4.even (by decide) (by decide))) rfl 20 (by
      change (if decide (s4.reg 5 ≠ s4.reg 0) then {s4 with pc := s4.pc + (196#13).signExtend 64} else cpuAdvance s4 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test4]
      exact congrArg (fun pc => {s4 with pc := pc}) (advanceAt (s := s4) H4.pc 4)) rfl
  let s5 := {s4 with pc := pcAt e 20}
  exact F4.pre (F5.pre (rest u5 s5 H5 mem
    (by simp (config := {decide := true}) only [s5, s4, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s4, putSelf, putOther, regPC, R11] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s4, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s5, s4, putSelf, putOther, regPC, R17] <;> rfl) answer))

private theorem checkFirstTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : a.firstOffset ≠ 8)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p2) vout (checkFirst .rv ++ tail) := by
  intro u5 s5 H5 mem R10 R11 R12 R17 answer
  obtain ⟨u6,F6,H6⟩ := loadShort ha he (s := s5) H5 (by decide) (by decide) mem
    5 10 0 (a.bytes) (by
      change s5.reg 10 + addr 0 = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R10, ← BitVec.ofNat_add, Nat.add_zero])
    (by omega) (by have := he.bytesAligned;omega) (by decide)
    (by decide) (decode20 _ H5.board)
  have D6 : addr (u32At m (a.bytes)) = addr (a.firstOffset) := by simp only [Nat.add_zero,(he.offsets h0).1]
  rw [D6] at F6 H6
  let s6 := cpuPut (cpuAdvance s5 4) 5 (addr (a.firstOffset))
  obtain ⟨u7,F7,H7⟩ := setReg (s := s6) H6 (by decide) (by decide) (addi 6 0 8)
    (by decide) (decode24 _ H6.board) (retireAddi _ s6 H6.agree H6.board 6 0 8) rfl
    6 (addr (8)) (by decide) rfl
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  let s7 := cpuPut (cpuAdvance s6 4) 6 (addr (8))
  have small := u32At_lt m a.bytes
  rw [(he.offsets h0).1] at small
  have V5 : s7.reg 5 = addr (a.firstOffset) := by
    simp (config := {decide := true}) only [s7, s6, putSelf, putOther, regPC] <;> rfl
  have V6 : s7.reg 6 = addr (8) := by
    simp (config := {decide := true}) only [s7, s6, putSelf, putOther, regPC] <;> rfl
  have test7 : (s7.reg 5 ≠ s7.reg 6) := by
    rw [V5,V6]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.firstOffset) < 2^64), addrVal (by omega : (8) < 2^64)]
    omega
  obtain ⟨u8,F8,H8⟩ := branch (s := s7) H7 (by decide) (by decide) (br 5 6 184 .BNE)
    (by decide) (decode28 _ H7.board) (retireBne _ s7 H7.agree H7.board 5 6 184 (by decide) (H7.even (by decide) (by decide))) rfl 212 (by
      change (if decide (s7.reg 5 ≠ s7.reg 6) then {s7 with pc := s7.pc + (184#13).signExtend 64} else cpuAdvance s7 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test7]
      rw [H7.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s8 := {s7 with pc := pcAt e 212}
  exact F6.pre (F7.pre (F8.pre (rest u8 s8 H8 mem answer)))

private theorem checkFirstTo3 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : ¬(a.firstOffset ≠ 8))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p3) vout tail) :
    (W e m a) (.p2) vout (checkFirst .rv ++ tail) := by
  intro u5 s5 H5 mem R10 R11 R12 R17 answer
  obtain ⟨u6,F6,H6⟩ := loadShort ha he (s := s5) H5 (by decide) (by decide) mem
    5 10 0 (a.bytes) (by
      change s5.reg 10 + addr 0 = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R10, ← BitVec.ofNat_add, Nat.add_zero])
    (by omega) (by have := he.bytesAligned;omega) (by decide)
    (by decide) (decode20 _ H5.board)
  have D6 : addr (u32At m (a.bytes)) = addr (a.firstOffset) := by simp only [Nat.add_zero,(he.offsets h0).1]
  rw [D6] at F6 H6
  let s6 := cpuPut (cpuAdvance s5 4) 5 (addr (a.firstOffset))
  obtain ⟨u7,F7,H7⟩ := setReg (s := s6) H6 (by decide) (by decide) (addi 6 0 8)
    (by decide) (decode24 _ H6.board) (retireAddi _ s6 H6.agree H6.board 6 0 8) rfl
    6 (addr (8)) (by decide) rfl
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  let s7 := cpuPut (cpuAdvance s6 4) 6 (addr (8))
  have small := u32At_lt m a.bytes
  rw [(he.offsets h0).1] at small
  have V5 : s7.reg 5 = addr (a.firstOffset) := by
    simp (config := {decide := true}) only [s7, s6, putSelf, putOther, regPC] <;> rfl
  have V6 : s7.reg 6 = addr (8) := by
    simp (config := {decide := true}) only [s7, s6, putSelf, putOther, regPC] <;> rfl
  have test7 : ¬(s7.reg 5 ≠ s7.reg 6) := by
    rw [V5,V6]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.firstOffset) < 2^64), addrVal (by omega : (8) < 2^64)]
    omega
  obtain ⟨u8,F8,H8⟩ := branch (s := s7) H7 (by decide) (by decide) (br 5 6 184 .BNE)
    (by decide) (decode28 _ H7.board) (retireBne _ s7 H7.agree H7.board 5 6 184 (by decide) (H7.even (by decide) (by decide))) rfl 32 (by
      change (if decide (s7.reg 5 ≠ s7.reg 6) then {s7 with pc := s7.pc + (184#13).signExtend 64} else cpuAdvance s7 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test7]
      exact congrArg (fun pc => {s7 with pc := pc}) (advanceAt (s := s7) H7.pc 4)) rfl
  let s8 := {s7 with pc := pcAt e 32}
  exact F6.pre (F7.pre (F8.pre (rest u8 s8 H8 mem
    (by simp (config := {decide := true}) only [s8, s7, s6, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s8, s7, s6, putSelf, putOther, regPC, R11] <;> rfl)
    (by simp (config := {decide := true}) only [s8, s7, s6, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s8, s7, s6, putSelf, putOther, regPC, R17] <;> rfl) answer)))

private theorem checkMiddleTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : a.mid < 236)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p3) vout (checkMiddle .rv ++ tail) := by
  intro u8 s8 H8 mem R10 R11 R12 R17 answer
  obtain ⟨u9,F9,H9⟩ := loadShort ha he (s := s8) H8 (by decide) (by decide) mem
    15 10 4 (a.bytes+4) (by
      change s8.reg 10 + addr 4 = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R10, ← BitVec.ofNat_add, Nat.add_zero])
    (by omega) (by have := he.bytesAligned;omega) (by decide)
    (by decide) (decode32 _ H8.board)
  have D9 : addr (u32At m (a.bytes+4)) = addr (a.mid) := by simp only [Nat.add_zero,(he.offsets h0).2]
  rw [D9] at F9 H9
  let s9 := cpuPut (cpuAdvance s8 4) 15 (addr (a.mid))
  obtain ⟨u10,F10,H10⟩ := setReg (s := s9) H9 (by decide) (by decide) (addi 5 0 236)
    (by decide) (decode36 _ H9.board) (retireAddi _ s9 H9.agree H9.board 5 0 236) rfl
    5 (addr (236)) (by decide) rfl
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  let s10 := cpuPut (cpuAdvance s9 4) 5 (addr (236))
  have small := u32At_lt m (a.bytes+4)
  rw [(he.offsets h0).2] at small
  have V15 : s10.reg 15 = addr (a.mid) := by
    simp (config := {decide := true}) only [s10, s9, putSelf, putOther, regPC] <;> rfl
  have V5 : s10.reg 5 = addr (236) := by
    simp (config := {decide := true}) only [s10, s9, putSelf, putOther, regPC] <;> rfl
  have test10 : ((s10.reg 15).toNat < (s10.reg 5).toNat) := by
    rw [V15,V5]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid) < 2^64), addrVal (by omega : (236) < 2^64)]
    omega
  obtain ⟨u11,F11,H11⟩ := branch (s := s10) H10 (by decide) (by decide) (br 15 5 172 .BLTU)
    (by decide) (decode40 _ H10.board) (retireBltu _ s10 H10.agree H10.board 15 5 172 (by
        apply access0_of_mod2
        change (s10.pc + (172#13).signExtend 64).toNat % 2 = 0
        rw [H10.pc,pcAt,BitVec.add_assoc,show addr 40 + (172#13).signExtend 64 = addr 212 from rfl,
          pcNat H10.code (by decide)]
        have := H10.code.aligned
        omega)) rfl 212 (by
      change (if decide ((s10.reg 15).toNat < (s10.reg 5).toNat) then {s10 with pc := s10.pc + (172#13).signExtend 64} else cpuAdvance s10 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test10]
      rw [H10.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s11 := {s10 with pc := pcAt e 212}
  exact F9.pre (F10.pre (F11.pre (rest u11 s11 H11 mem answer)))

private theorem checkMiddleTo4 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : ¬(a.mid < 236))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p4) vout tail) :
    (W e m a) (.p3) vout (checkMiddle .rv ++ tail) := by
  intro u8 s8 H8 mem R10 R11 R12 R17 answer
  obtain ⟨u9,F9,H9⟩ := loadShort ha he (s := s8) H8 (by decide) (by decide) mem
    15 10 4 (a.bytes+4) (by
      change s8.reg 10 + addr 4 = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R10, ← BitVec.ofNat_add, Nat.add_zero])
    (by omega) (by have := he.bytesAligned;omega) (by decide)
    (by decide) (decode32 _ H8.board)
  have D9 : addr (u32At m (a.bytes+4)) = addr (a.mid) := by simp only [Nat.add_zero,(he.offsets h0).2]
  rw [D9] at F9 H9
  let s9 := cpuPut (cpuAdvance s8 4) 15 (addr (a.mid))
  obtain ⟨u10,F10,H10⟩ := setReg (s := s9) H9 (by decide) (by decide) (addi 5 0 236)
    (by decide) (decode36 _ H9.board) (retireAddi _ s9 H9.agree H9.board 5 0 236) rfl
    5 (addr (236)) (by decide) rfl
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  let s10 := cpuPut (cpuAdvance s9 4) 5 (addr (236))
  have small := u32At_lt m (a.bytes+4)
  rw [(he.offsets h0).2] at small
  have V15 : s10.reg 15 = addr (a.mid) := by
    simp (config := {decide := true}) only [s10, s9, putSelf, putOther, regPC] <;> rfl
  have V5 : s10.reg 5 = addr (236) := by
    simp (config := {decide := true}) only [s10, s9, putSelf, putOther, regPC] <;> rfl
  have test10 : ¬((s10.reg 15).toNat < (s10.reg 5).toNat) := by
    rw [V15,V5]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid) < 2^64), addrVal (by omega : (236) < 2^64)]
    omega
  obtain ⟨u11,F11,H11⟩ := branch (s := s10) H10 (by decide) (by decide) (br 15 5 172 .BLTU)
    (by decide) (decode40 _ H10.board) (retireBltu _ s10 H10.agree H10.board 15 5 172 (by
        apply access0_of_mod2
        change (s10.pc + (172#13).signExtend 64).toNat % 2 = 0
        rw [H10.pc,pcAt,BitVec.add_assoc,show addr 40 + (172#13).signExtend 64 = addr 212 from rfl,
          pcNat H10.code (by decide)]
        have := H10.code.aligned
        omega)) rfl 44 (by
      change (if decide ((s10.reg 15).toNat < (s10.reg 5).toNat) then {s10 with pc := s10.pc + (172#13).signExtend 64} else cpuAdvance s10 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test10]
      exact congrArg (fun pc => {s10 with pc := pc}) (advanceAt (s := s10) H10.pc 4)) rfl
  let s11 := {s10 with pc := pcAt e 44}
  exact F9.pre (F10.pre (F11.pre (rest u11 s11 H11 mem
    (by simp (config := {decide := true}) only [s11, s10, s9, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, putSelf, putOther, regPC, R11] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, putSelf, putOther, regPC] <;> rfl) answer)))

private theorem checkResidueTo21 (_ha : admitted e m a) (_he : Entry m a)
    (_h0 : a.mid < 2^32) (test : a.mid % 8 ≠ 4)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p4) vout (checkResidue .rv ++ tail) := by
  intro u11 s11 H11 mem R10 R11 R12 R17 R15 answer
  obtain ⟨u12,F12,H12⟩ := setReg (s := s11) H11 (by decide) (by decide) (immediate 5 15 7 .ANDI)
    (by decide) (decode44 _ H11.board) (lantern_seen_size.retireAndi _ s11 H11.agree H11.board 5 15 7) rfl
    5 (addr (a.mid % 8)) (by decide) (by
      change cpuPut (cpuAdvance s11 4) 5 (s11.reg 15 &&& 7#64) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R15, lowBits] <;> rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s11 4) 5 (addr (a.mid % 8))
  obtain ⟨u13,F13,H13⟩ := setReg (s := s12) H12 (by decide) (by decide) (addi 6 0 4)
    (by decide) (decode48 _ H12.board) (retireAddi _ s12 H12.agree H12.board 6 0 4) rfl
    6 (addr (4)) (by decide) rfl
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s13 := cpuPut (cpuAdvance s12 4) 6 (addr (4))
  have V5 : s13.reg 5 = addr (a.mid % 8) := by
    simp (config := {decide := true}) only [s13, s12, putSelf, putOther, regPC] <;> rfl
  have V6 : s13.reg 6 = addr (4) := by
    simp (config := {decide := true}) only [s13, s12, putSelf, putOther, regPC] <;> rfl
  have test13 : (s13.reg 5 ≠ s13.reg 6) := by
    rw [V5,V6]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid % 8) < 2^64), addrVal (by omega : (4) < 2^64)]
    omega
  obtain ⟨u14,F14,H14⟩ := branch (s := s13) H13 (by decide) (by decide) (br 5 6 160 .BNE)
    (by decide) (decode52 _ H13.board) (retireBne _ s13 H13.agree H13.board 5 6 160 (by decide) (H13.even (by decide) (by decide))) rfl 212 (by
      change (if decide (s13.reg 5 ≠ s13.reg 6) then {s13 with pc := s13.pc + (160#13).signExtend 64} else cpuAdvance s13 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test13]
      rw [H13.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s14 := {s13 with pc := pcAt e 212}
  exact F12.pre (F13.pre (F14.pre (rest u14 s14 H14 mem answer)))

private theorem checkResidueTo5 (_ha : admitted e m a) (_he : Entry m a)
    (_h0 : a.mid < 2^32) (test : ¬(a.mid % 8 ≠ 4))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p5) vout tail) :
    (W e m a) (.p4) vout (checkResidue .rv ++ tail) := by
  intro u11 s11 H11 mem R10 R11 R12 R17 R15 answer
  obtain ⟨u12,F12,H12⟩ := setReg (s := s11) H11 (by decide) (by decide) (immediate 5 15 7 .ANDI)
    (by decide) (decode44 _ H11.board) (lantern_seen_size.retireAndi _ s11 H11.agree H11.board 5 15 7) rfl
    5 (addr (a.mid % 8)) (by decide) (by
      change cpuPut (cpuAdvance s11 4) 5 (s11.reg 15 &&& 7#64) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R15, lowBits] <;> rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s11 4) 5 (addr (a.mid % 8))
  obtain ⟨u13,F13,H13⟩ := setReg (s := s12) H12 (by decide) (by decide) (addi 6 0 4)
    (by decide) (decode48 _ H12.board) (retireAddi _ s12 H12.agree H12.board 6 0 4) rfl
    6 (addr (4)) (by decide) rfl
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s13 := cpuPut (cpuAdvance s12 4) 6 (addr (4))
  have V5 : s13.reg 5 = addr (a.mid % 8) := by
    simp (config := {decide := true}) only [s13, s12, putSelf, putOther, regPC] <;> rfl
  have V6 : s13.reg 6 = addr (4) := by
    simp (config := {decide := true}) only [s13, s12, putSelf, putOther, regPC] <;> rfl
  have test13 : ¬(s13.reg 5 ≠ s13.reg 6) := by
    rw [V5,V6]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid % 8) < 2^64), addrVal (by omega : (4) < 2^64)]
    omega
  obtain ⟨u14,F14,H14⟩ := branch (s := s13) H13 (by decide) (by decide) (br 5 6 160 .BNE)
    (by decide) (decode52 _ H13.board) (retireBne _ s13 H13.agree H13.board 5 6 160 (by decide) (H13.even (by decide) (by decide))) rfl 56 (by
      change (if decide (s13.reg 5 ≠ s13.reg 6) then {s13 with pc := s13.pc + (160#13).signExtend 64} else cpuAdvance s13 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test13]
      exact congrArg (fun pc => {s13 with pc := pc}) (advanceAt (s := s13) H13.pc 4)) rfl
  let s14 := {s13 with pc := pcAt e 56}
  exact F12.pre (F13.pre (F14.pre (rest u14 s14 H14 mem
    (by simp (config := {decide := true}) only [s14, s13, s12, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s14, s13, s12, putSelf, putOther, regPC, R11] <;> rfl)
    (by simp (config := {decide := true}) only [s14, s13, s12, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s14, s13, s12, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s14, s13, s12, putSelf, putOther, regPC, R15] <;> rfl) answer)))

private theorem checkEndTo21 (_ha : admitted e m a) (he : Entry m a)
    (h0 : a.mid < 2^32) (test : a.size < a.mid+228)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p5) vout (checkEnd .rv ++ tail) := by
  intro u14 s14 H14 mem R10 R11 R12 R17 R15 answer
  obtain ⟨u15,F15,H15⟩ := setReg (s := s14) H14 (by decide) (by decide) (addi 16 15 228)
    (by decide) (decode56 _ H14.board) (retireAddi _ s14 H14.agree H14.board 16 15 228) rfl
    16 (addr (a.mid+(228))) (by decide) (by
      change cpuPut (cpuAdvance s14 4) 16 (s14.reg 15 + addr 228) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R15, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  let s15 := cpuPut (cpuAdvance s14 4) 16 (addr (a.mid+(228)))
  have small := he.small
  have V17 : s15.reg 17 = addr (a.size) := by
    simp (config := {decide := true}) only [s15, putSelf, putOther, regPC, R17] <;> rfl
  have V16 : s15.reg 16 = addr (a.mid+(228)) := by
    simp (config := {decide := true}) only [s15, putSelf, putOther, regPC] <;> rfl
  have test15 : ((s15.reg 17).toNat < (s15.reg 16).toNat) := by
    rw [V17,V16]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.size) < 2^64), addrVal (by omega : (a.mid+(228)) < 2^64)]
    omega
  obtain ⟨u16,F16,H16⟩ := branch (s := s15) H15 (by decide) (by decide) (br 17 16 152 .BLTU)
    (by decide) (decode60 _ H15.board) (retireBltu _ s15 H15.agree H15.board 17 16 152 (by
        apply access0_of_mod2
        change (s15.pc + (152#13).signExtend 64).toNat % 2 = 0
        rw [H15.pc,pcAt,BitVec.add_assoc,show addr 60 + (152#13).signExtend 64 = addr 212 from rfl,
          pcNat H15.code (by decide)]
        have := H15.code.aligned
        omega)) rfl 212 (by
      change (if decide ((s15.reg 17).toNat < (s15.reg 16).toNat) then {s15 with pc := s15.pc + (152#13).signExtend 64} else cpuAdvance s15 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test15]
      rw [H15.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s16 := {s15 with pc := pcAt e 212}
  exact F15.pre (F16.pre (rest u16 s16 H16 mem answer))

private theorem checkEndTo6 (_ha : admitted e m a) (he : Entry m a)
    (h0 : a.mid < 2^32) (test : ¬(a.size < a.mid+228))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p6) vout tail) :
    (W e m a) (.p5) vout (checkEnd .rv ++ tail) := by
  intro u14 s14 H14 mem R10 R11 R12 R17 R15 answer
  obtain ⟨u15,F15,H15⟩ := setReg (s := s14) H14 (by decide) (by decide) (addi 16 15 228)
    (by decide) (decode56 _ H14.board) (retireAddi _ s14 H14.agree H14.board 16 15 228) rfl
    16 (addr (a.mid+(228))) (by decide) (by
      change cpuPut (cpuAdvance s14 4) 16 (s14.reg 15 + addr 228) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R15, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  let s15 := cpuPut (cpuAdvance s14 4) 16 (addr (a.mid+(228)))
  have small := he.small
  have V17 : s15.reg 17 = addr (a.size) := by
    simp (config := {decide := true}) only [s15, putSelf, putOther, regPC, R17] <;> rfl
  have V16 : s15.reg 16 = addr (a.mid+(228)) := by
    simp (config := {decide := true}) only [s15, putSelf, putOther, regPC] <;> rfl
  have test15 : ¬((s15.reg 17).toNat < (s15.reg 16).toNat) := by
    rw [V17,V16]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.size) < 2^64), addrVal (by omega : (a.mid+(228)) < 2^64)]
    omega
  obtain ⟨u16,F16,H16⟩ := branch (s := s15) H15 (by decide) (by decide) (br 17 16 152 .BLTU)
    (by decide) (decode60 _ H15.board) (retireBltu _ s15 H15.agree H15.board 17 16 152 (by
        apply access0_of_mod2
        change (s15.pc + (152#13).signExtend 64).toNat % 2 = 0
        rw [H15.pc,pcAt,BitVec.add_assoc,show addr 60 + (152#13).signExtend 64 = addr 212 from rfl,
          pcNat H15.code (by decide)]
        have := H15.code.aligned
        omega)) rfl 64 (by
      change (if decide ((s15.reg 17).toNat < (s15.reg 16).toNat) then {s15 with pc := s15.pc + (152#13).signExtend 64} else cpuAdvance s15 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test15]
      exact congrArg (fun pc => {s15 with pc := pc}) (advanceAt (s := s15) H15.pc 4)) rfl
  let s16 := {s15 with pc := pcAt e 64}
  exact F15.pre (F16.pre (rest u16 s16 H16 mem
    (by simp (config := {decide := true}) only [s16, s15, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s16, s15, putSelf, putOther, regPC, R11] <;> rfl)
    (by simp (config := {decide := true}) only [s16, s15, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s16, s15, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s16, s15, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s16, s15, putSelf, putOther, regPC] <;> rfl) answer))

private theorem checkInnerTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : a.inside1 ≠ 228)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p6) vout (checkInner .rv ++ tail) := by
  intro u16 s16 H16 mem R10 R11 R12 R17 R15 R16 answer
  obtain ⟨u17,F17,H17⟩ := loadShort ha he (s := s16) H16 (by decide) (by decide) mem
    5 10 8 (a.bytes+8) (by
      change s16.reg 10 + addr 8 = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R10, ← BitVec.ofNat_add, Nat.add_zero])
    (by unfold outer at h0;omega) (by have := he.bytesAligned;unfold outer at h0;omega) (by decide)
    (by decide) (decode64 _ H16.board)
  have D17 : addr (u32At m (a.bytes+8)) = addr (a.inside1) := by simp only [Nat.add_zero,(he.inner h0).1]
  rw [D17] at F17 H17
  let s17 := cpuPut (cpuAdvance s16 4) 5 (addr (a.inside1))
  obtain ⟨u18,F18,H18⟩ := setReg (s := s17) H17 (by decide) (by decide) (addi 6 0 228)
    (by decide) (decode68 _ H17.board) (retireAddi _ s17 H17.agree H17.board 6 0 228) rfl
    6 (addr (228)) (by decide) rfl
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  let s18 := cpuPut (cpuAdvance s17 4) 6 (addr (228))
  have small := u32At_lt m (a.bytes+8)
  rw [(he.inner h0).1] at small
  have V5 : s18.reg 5 = addr (a.inside1) := by
    simp (config := {decide := true}) only [s18, s17, putSelf, putOther, regPC] <;> rfl
  have V6 : s18.reg 6 = addr (228) := by
    simp (config := {decide := true}) only [s18, s17, putSelf, putOther, regPC] <;> rfl
  have test18 : (s18.reg 5 ≠ s18.reg 6) := by
    rw [V5,V6]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside1) < 2^64), addrVal (by omega : (228) < 2^64)]
    omega
  obtain ⟨u19,F19,H19⟩ := branch (s := s18) H18 (by decide) (by decide) (br 5 6 140 .BNE)
    (by decide) (decode72 _ H18.board) (retireBne _ s18 H18.agree H18.board 5 6 140 (by decide) (H18.even (by decide) (by decide))) rfl 212 (by
      change (if decide (s18.reg 5 ≠ s18.reg 6) then {s18 with pc := s18.pc + (140#13).signExtend 64} else cpuAdvance s18 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test18]
      rw [H18.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s19 := {s18 with pc := pcAt e 212}
  exact F17.pre (F18.pre (F19.pre (rest u19 s19 H19 mem answer)))

private theorem checkInnerTo7 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : ¬(a.inside1 ≠ 228))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p7) vout tail) :
    (W e m a) (.p6) vout (checkInner .rv ++ tail) := by
  intro u16 s16 H16 mem R10 R11 R12 R17 R15 R16 answer
  obtain ⟨u17,F17,H17⟩ := loadShort ha he (s := s16) H16 (by decide) (by decide) mem
    5 10 8 (a.bytes+8) (by
      change s16.reg 10 + addr 8 = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R10, ← BitVec.ofNat_add, Nat.add_zero])
    (by unfold outer at h0;omega) (by have := he.bytesAligned;unfold outer at h0;omega) (by decide)
    (by decide) (decode64 _ H16.board)
  have D17 : addr (u32At m (a.bytes+8)) = addr (a.inside1) := by simp only [Nat.add_zero,(he.inner h0).1]
  rw [D17] at F17 H17
  let s17 := cpuPut (cpuAdvance s16 4) 5 (addr (a.inside1))
  obtain ⟨u18,F18,H18⟩ := setReg (s := s17) H17 (by decide) (by decide) (addi 6 0 228)
    (by decide) (decode68 _ H17.board) (retireAddi _ s17 H17.agree H17.board 6 0 228) rfl
    6 (addr (228)) (by decide) rfl
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  let s18 := cpuPut (cpuAdvance s17 4) 6 (addr (228))
  have small := u32At_lt m (a.bytes+8)
  rw [(he.inner h0).1] at small
  have V5 : s18.reg 5 = addr (a.inside1) := by
    simp (config := {decide := true}) only [s18, s17, putSelf, putOther, regPC] <;> rfl
  have V6 : s18.reg 6 = addr (228) := by
    simp (config := {decide := true}) only [s18, s17, putSelf, putOther, regPC] <;> rfl
  have test18 : ¬(s18.reg 5 ≠ s18.reg 6) := by
    rw [V5,V6]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside1) < 2^64), addrVal (by omega : (228) < 2^64)]
    omega
  obtain ⟨u19,F19,H19⟩ := branch (s := s18) H18 (by decide) (by decide) (br 5 6 140 .BNE)
    (by decide) (decode72 _ H18.board) (retireBne _ s18 H18.agree H18.board 5 6 140 (by decide) (H18.even (by decide) (by decide))) rfl 76 (by
      change (if decide (s18.reg 5 ≠ s18.reg 6) then {s18 with pc := s18.pc + (140#13).signExtend 64} else cpuAdvance s18 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test18]
      exact congrArg (fun pc => {s18 with pc := pc}) (advanceAt (s := s18) H18.pc 4)) rfl
  let s19 := {s18 with pc := pcAt e 76}
  exact F17.pre (F18.pre (F19.pre (rest u19 s19 H19 mem
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R11] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC, R16] <;> rfl)
    (by simp (config := {decide := true}) only [s19, s18, s17, putSelf, putOther, regPC] <;> rfl) answer)))

private theorem checkSecondTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : a.inside2 ≠ 228)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p7) vout (checkSecond a .rv ++ tail) := by
  intro u19 s19 H19 mem R10 R11 R12 R17 R15 R16 R6 answer
  obtain ⟨u20,F20,H20⟩ := setReg (s := s19) H19 (by decide) (by decide) (alu 5 10 15 .ADD)
    (by decide) (decode76 _ H19.board) (retireAdd _ s19 H19.agree H19.board 5 10 15) rfl
    5 (addr (a.bytes+(a.mid))) (by decide) (by
      change cpuPut (cpuAdvance s19 4) 5 (s19.reg 10 + s19.reg 15) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R10, R15, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s19 4) 5 (addr (a.bytes+(a.mid)))
  obtain ⟨u21,F21,H21⟩ := loadShort ha he (s := s20) H20 (by decide) (by decide) mem
    5 5 0 (a.bytes+a.mid) (by
      change s20.reg 5 + addr 0 = _
      simp (config := {decide := true}) only [s20, putSelf, putOther, regPC, ← BitVec.ofNat_add, Nat.add_zero])
    (by unfold outer at h0;omega) (by have := he.bytesAligned;unfold outer at h0;omega) (by decide)
    (by decide) (decode80 _ H20.board)
  have D21 : addr (u32At m (a.bytes+a.mid)) = addr (a.inside2) := by simp only [Nat.add_zero,(he.inner h0).2]
  rw [D21] at F21 H21
  let s21 := cpuPut (cpuAdvance s20 4) 5 (addr (a.inside2))
  have small := u32At_lt m (a.bytes+a.mid)
  rw [(he.inner h0).2] at small
  have V5 : s21.reg 5 = addr (a.inside2) := by
    simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC] <;> rfl
  have V6 : s21.reg 6 = addr (228) := by
    simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC, R6] <;> rfl
  have test21 : (s21.reg 5 ≠ s21.reg 6) := by
    rw [V5,V6]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside2) < 2^64), addrVal (by omega : (228) < 2^64)]
    omega
  obtain ⟨u22,F22,H22⟩ := branch (s := s21) H21 (by decide) (by decide) (br 5 6 128 .BNE)
    (by decide) (decode84 _ H21.board) (retireBne _ s21 H21.agree H21.board 5 6 128 (by decide) (H21.even (by decide) (by decide))) rfl 212 (by
      change (if decide (s21.reg 5 ≠ s21.reg 6) then {s21 with pc := s21.pc + (128#13).signExtend 64} else cpuAdvance s21 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test21]
      rw [H21.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s22 := {s21 with pc := pcAt e 212}
  exact F20.pre (F21.pre (F22.pre (rest u22 s22 H22 mem answer)))

private theorem checkSecondTo8 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : ¬(a.inside2 ≠ 228))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p8) vout tail) :
    (W e m a) (.p7) vout (checkSecond a .rv ++ tail) := by
  intro u19 s19 H19 mem R10 R11 R12 R17 R15 R16 R6 answer
  obtain ⟨u20,F20,H20⟩ := setReg (s := s19) H19 (by decide) (by decide) (alu 5 10 15 .ADD)
    (by decide) (decode76 _ H19.board) (retireAdd _ s19 H19.agree H19.board 5 10 15) rfl
    5 (addr (a.bytes+(a.mid))) (by decide) (by
      change cpuPut (cpuAdvance s19 4) 5 (s19.reg 10 + s19.reg 15) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R10, R15, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s19 4) 5 (addr (a.bytes+(a.mid)))
  obtain ⟨u21,F21,H21⟩ := loadShort ha he (s := s20) H20 (by decide) (by decide) mem
    5 5 0 (a.bytes+a.mid) (by
      change s20.reg 5 + addr 0 = _
      simp (config := {decide := true}) only [s20, putSelf, putOther, regPC, ← BitVec.ofNat_add, Nat.add_zero])
    (by unfold outer at h0;omega) (by have := he.bytesAligned;unfold outer at h0;omega) (by decide)
    (by decide) (decode80 _ H20.board)
  have D21 : addr (u32At m (a.bytes+a.mid)) = addr (a.inside2) := by simp only [Nat.add_zero,(he.inner h0).2]
  rw [D21] at F21 H21
  let s21 := cpuPut (cpuAdvance s20 4) 5 (addr (a.inside2))
  have small := u32At_lt m (a.bytes+a.mid)
  rw [(he.inner h0).2] at small
  have V5 : s21.reg 5 = addr (a.inside2) := by
    simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC] <;> rfl
  have V6 : s21.reg 6 = addr (228) := by
    simp (config := {decide := true}) only [s21, s20, putSelf, putOther, regPC, R6] <;> rfl
  have test21 : ¬(s21.reg 5 ≠ s21.reg 6) := by
    rw [V5,V6]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside2) < 2^64), addrVal (by omega : (228) < 2^64)]
    omega
  obtain ⟨u22,F22,H22⟩ := branch (s := s21) H21 (by decide) (by decide) (br 5 6 128 .BNE)
    (by decide) (decode84 _ H21.board) (retireBne _ s21 H21.agree H21.board 5 6 128 (by decide) (H21.even (by decide) (by decide))) rfl 88 (by
      change (if decide (s21.reg 5 ≠ s21.reg 6) then {s21 with pc := s21.pc + (128#13).signExtend 64} else cpuAdvance s21 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test21]
      exact congrArg (fun pc => {s21 with pc := pc}) (advanceAt (s := s21) H21.pc 4)) rfl
  let s22 := {s21 with pc := pcAt e 88}
  exact F20.pre (F21.pre (F22.pre (rest u22 s22 H22 mem
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R11] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s22, s21, s20, putSelf, putOther, regPC, R16] <;> rfl) answer)))

private theorem setStartTo9 (ha : admitted e m a) (he : Entry m a)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p9 236 (a.mid+228)) vout tail) :
    (W e m a) (.p8) vout (setStart .rv ++ tail) := by
  intro u22 s22 H22 mem R10 R11 R12 R17 R15 R16 answer
  obtain ⟨u23,F23,H23⟩ := setReg (s := s22) H22 (by decide) (by decide) (addi 14 0 236)
    (by decide) (decode88 _ H22.board) (retireAddi _ s22 H22.agree H22.board 14 0 236) rfl
    14 (addr (236)) (by decide) rfl
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  let s23 := cpuPut (cpuAdvance s22 4) 14 (addr (236))
  obtain ⟨u24,F24,H24⟩ := read ha (s := s23) H23 (by decide) (by decide) 11 a.lengths 16 R11 mem he.lengthsFit he.lengthsAligned ha.2.2.1
    (fun _ hq => Or.inr (Or.inl hq)) 31 8 (by omega) (by decide) (by decide)
    (by decide) (decode92 _ H23.board)
  have D24 : addr (u64At m (a.lengths+8)) = addr (used a.draft) := by simp only [Nat.add_zero,he.usedEq]
  rw [D24] at F24 H24
  let s24 := cpuPut (cpuAdvance s23 4) 31 (addr (used a.draft))
  exact F23.pre (F24.pre (rest u24 s24 H24 mem
    (by simp (config := {decide := true}) only [s24, s23, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, putSelf, putOther, regPC] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, putSelf, putOther, regPC] <;> rfl)
    (by simp (config := {decide := true}) only [s24, s23, putSelf, putOther, regPC, R16] <;> rfl) answer))

private theorem leftEndTo21 (_ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    (_h0 : 464 ≤ a.size) (h1 : a.mid < 2^32) (h2 : i < 2^64) (test : a.mid ≤ i)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p9 i j) vout (leftEnd .rv ++ tail) := by
  intro u24 s24 H24 mem R10 R12 R17 R15 R31 R14 R16 answer
  have V14 : s24.reg 14 = addr (i) := R14
  have V15 : s24.reg 15 = addr (a.mid) := R15
  have test24 : ((s24.reg 15).toNat ≤ (s24.reg 14).toNat) := by
    rw [V14,V15]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (i) < 2^64), addrVal (by omega : (a.mid) < 2^64)]
    omega
  obtain ⟨u25,F25,H25⟩ := branch (s := s24) H24 (by decide) (by decide) (br 14 15 116 .BGEU)
    (by decide) (decode96 _ H24.board) (retireBgeu _ s24 H24.agree H24.board 14 15 116 (by decide) (H24.even (by decide) (by decide))) rfl 212 (by
      change (if decide ((s24.reg 15).toNat ≤ (s24.reg 14).toNat) then {s24 with pc := s24.pc + (116#13).signExtend 64} else cpuAdvance s24 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test24]
      rw [H24.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s25 := {s24 with pc := pcAt e 212}
  exact F25.pre (rest u25 s25 H25 mem answer)

private theorem leftEndTo10 (_ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    (_h0 : 464 ≤ a.size) (h1 : a.mid < 2^32) (h2 : i < 2^64) (test : ¬(a.mid ≤ i))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p10 i j) vout tail) :
    (W e m a) (.p9 i j) vout (leftEnd .rv ++ tail) := by
  intro u24 s24 H24 mem R10 R12 R17 R15 R31 R14 R16 answer
  have V14 : s24.reg 14 = addr (i) := R14
  have V15 : s24.reg 15 = addr (a.mid) := R15
  have test24 : ¬((s24.reg 15).toNat ≤ (s24.reg 14).toNat) := by
    rw [V14,V15]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (i) < 2^64), addrVal (by omega : (a.mid) < 2^64)]
    omega
  obtain ⟨u25,F25,H25⟩ := branch (s := s24) H24 (by decide) (by decide) (br 14 15 116 .BGEU)
    (by decide) (decode96 _ H24.board) (retireBgeu _ s24 H24.agree H24.board 14 15 116 (by decide) (H24.even (by decide) (by decide))) rfl 100 (by
      change (if decide ((s24.reg 15).toNat ≤ (s24.reg 14).toNat) then {s24 with pc := s24.pc + (116#13).signExtend 64} else cpuAdvance s24 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test24]
      exact congrArg (fun pc => {s24 with pc := pc}) (advanceAt (s := s24) H24.pc 4)) rfl
  let s25 := {s24 with pc := pcAt e 100}
  exact F25.pre (rest u25 s25 H25 mem
    (by simp (config := {decide := true}) only [s25, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s25, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s25, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s25, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s25, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s25, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s25, putSelf, putOther, regPC, R16] <;> rfl) answer)

private theorem rightEndTo21 (_ha : admitted e m a) (he : Entry m a) {i j : Nat}
    (h0 : j < 2^64) (test : a.size ≤ j)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p10 i j) vout (rightEnd .rv ++ tail) := by
  intro u25 s25 H25 mem R10 R12 R17 R15 R31 R14 R16 answer
  have small := he.small
  have V16 : s25.reg 16 = addr (j) := R16
  have V17 : s25.reg 17 = addr (a.size) := R17
  have test25 : ((s25.reg 17).toNat ≤ (s25.reg 16).toNat) := by
    rw [V16,V17]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (j) < 2^64), addrVal (by omega : (a.size) < 2^64)]
    omega
  obtain ⟨u26,F26,H26⟩ := branch (s := s25) H25 (by decide) (by decide) (br 16 17 112 .BGEU)
    (by decide) (decode100 _ H25.board) (retireBgeu _ s25 H25.agree H25.board 16 17 112 (by decide) (H25.even (by decide) (by decide))) rfl 212 (by
      change (if decide ((s25.reg 17).toNat ≤ (s25.reg 16).toNat) then {s25 with pc := s25.pc + (112#13).signExtend 64} else cpuAdvance s25 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test25]
      rw [H25.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s26 := {s25 with pc := pcAt e 212}
  exact F26.pre (rest u26 s26 H26 mem answer)

private theorem rightEndTo11 (_ha : admitted e m a) (he : Entry m a) {i j : Nat}
    (h0 : j < 2^64) (test : ¬(a.size ≤ j))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p11 i j) vout tail) :
    (W e m a) (.p10 i j) vout (rightEnd .rv ++ tail) := by
  intro u25 s25 H25 mem R10 R12 R17 R15 R31 R14 R16 answer
  have small := he.small
  have V16 : s25.reg 16 = addr (j) := R16
  have V17 : s25.reg 17 = addr (a.size) := R17
  have test25 : ¬((s25.reg 17).toNat ≤ (s25.reg 16).toNat) := by
    rw [V16,V17]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (j) < 2^64), addrVal (by omega : (a.size) < 2^64)]
    omega
  obtain ⟨u26,F26,H26⟩ := branch (s := s25) H25 (by decide) (by decide) (br 16 17 112 .BGEU)
    (by decide) (decode100 _ H25.board) (retireBgeu _ s25 H25.agree H25.board 16 17 112 (by decide) (H25.even (by decide) (by decide))) rfl 104 (by
      change (if decide ((s25.reg 17).toNat ≤ (s25.reg 16).toNat) then {s25 with pc := s25.pc + (112#13).signExtend 64} else cpuAdvance s25 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test25]
      exact congrArg (fun pc => {s25 with pc := pc}) (advanceAt (s := s25) H25.pc 4)) rfl
  let s26 := {s25 with pc := pcAt e 104}
  exact F26.pre (rest u26 s26 H26 mem
    (by simp (config := {decide := true}) only [s26, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s26, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s26, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s26, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s26, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s26, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s26, putSelf, putOther, regPC, R16] <;> rfl) answer)

private theorem loadPairTo19 (ha : admitted e m a) (he : Entry m a) {i j x y : Nat}
    (h0 : i+8 ≤ a.size) (h1 : j+8 ≤ a.size) (h2 : i % 8 = 4) (h3 : j % 8 = 0) (h4 : u64At m (a.bytes+ i) = (x)) (h5 : u64At m (a.bytes+j) = (y)) (test : x < y)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p19 i j) vout tail) :
    (W e m a) (.p11 i j) vout (loadPair i j .rv ++ tail) := by
  intro u26 s26 H26 mem R10 R12 R17 R15 R31 R14 R16 answer
  obtain ⟨u27,F27,H27⟩ := setReg (s := s26) H26 (by decide) (by decide) (alu 5 10 14 .ADD)
    (by decide) (decode104 _ H26.board) (retireAdd _ s26 H26.agree H26.board 5 10 14) rfl
    5 (addr (a.bytes+(i))) (by decide) (by
      change cpuPut (cpuAdvance s26 4) 5 (s26.reg 10 + s26.reg 14) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R10, R14, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  let s27 := cpuPut (cpuAdvance s26 4) 5 (addr (a.bytes+(i)))
  obtain ⟨u28,F28,H28⟩ := loadShort ha he (s := s27) H27 (by decide) (by decide) mem
    7 5 0 (a.bytes+ i) (by
      change s27.reg 5 + addr 0 = _
      simp (config := {decide := true}) only [s27, putSelf, putOther, regPC, ← BitVec.ofNat_add, Nat.add_zero])
    (by omega) (by have := he.bytesAligned;omega) (by decide)
    (by decide) (decode108 _ H27.board)
  let s28 := cpuPut (cpuAdvance s27 4) 7 (addr (u32At m (a.bytes+ i)))
  obtain ⟨u29,F29,H29⟩ := loadShort ha he (s := s28) H28 (by decide) (by decide) mem
    5 5 4 (a.bytes+ i+4) (by
      change s28.reg 5 + addr 4 = _
      simp (config := {decide := true}) only [s28, s27, putSelf, putOther, regPC, ← BitVec.ofNat_add, Nat.add_zero])
    (by omega) (by have := he.bytesAligned;omega) (by decide)
    (by decide) (decode112 _ H28.board)
  let s29 := cpuPut (cpuAdvance s28 4) 5 (addr (u32At m (a.bytes+ i+4)))
  obtain ⟨u30,F30,H30⟩ := setReg (s := s29) H29 (by decide) (by decide) (shift 5 5 32 .SLLI)
    (by decide) (decode116 _ H29.board) (retireSll _ s29 H29.agree H29.board 5 5 32) rfl
    5 (addr (u32At m (a.bytes+ i+4)) <<< (32 : Nat)) (by decide) (by
      change cpuPut (cpuAdvance s29 4) 5 (s29.reg 5 <<< (32 : Nat)) = _
      simp (config := {decide := true}) only [s29, s28, s27, putSelf, putOther, regPC] <;> rfl)
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  let s30 := cpuPut (cpuAdvance s29 4) 5 (addr (u32At m (a.bytes+ i+4)) <<< (32 : Nat))
  obtain ⟨u31,F31,H31⟩ := setReg (s := s30) H30 (by decide) (by decide) (alu 7 7 5 .OR)
    (by decide) (decode120 _ H30.board) (NodeEth1Period.retireOr _ s30 H30.agree H30.board 7 7 5) rfl
    7 (addr (x)) (by decide) (by
      change cpuPut (cpuAdvance s30 4) 7 (s30.reg 7 ||| s30.reg 5) = _
      simp (config := {decide := true}) only [s30, s29, s28, s27, putSelf, putOther, regPC, joinWords,h4] <;> rfl)
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
  let s31 := cpuPut (cpuAdvance s30 4) 7 (addr (x))
  obtain ⟨u32,F32,H32⟩ := setReg (s := s31) H31 (by decide) (by decide) (alu 5 10 16 .ADD)
    (by decide) (decode124 _ H31.board) (retireAdd _ s31 H31.agree H31.board 5 10 16) rfl
    5 (addr (a.bytes+(j))) (by decide) (by
      change cpuPut (cpuAdvance s31 4) 5 (s31.reg 10 + s31.reg 16) = _
      simp (config := {decide := true}) only [s31, s30, s29, s28, s27, putSelf, putOther, regPC, R10, R16, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s31 4) 5 (addr (a.bytes+(j)))
  obtain ⟨u33,F33,H33⟩ := read ha (s := s32) H32 (by decide) (by decide) 5 (a.bytes+j) (a.size-j)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC]) mem
    (by have := he.bytesFit; unfold Fits at *;omega)
    (by have := he.bytesAligned;omega) (tailWindow ha.2.2.2.1 (by omega))
    (fun _ hq => Or.inl (tailWithin hq)) 28 0 (by omega) (by decide) (by decide)
    (by decide) (decode128 _ H32.board)
  have D33 : addr (u64At m (a.bytes+j+0)) = addr (y) := by simp only [Nat.add_zero,h5]
  rw [D33] at F33 H33
  let s33 := cpuPut (cpuAdvance s32 4) 28 (addr (y))
  have sx := SeenSize.u64At_lt m (a.bytes+ i)
  have sy := SeenSize.u64At_lt m (a.bytes+j)
  rw [h4] at sx
  rw [h5] at sy
  have V7 : s33.reg 7 = addr (x) := by
    simp (config := {decide := true}) only [s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC] <;> rfl
  have V28 : s33.reg 28 = addr (y) := by
    simp (config := {decide := true}) only [s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC] <;> rfl
  have test33 : ((s33.reg 7).toNat < (s33.reg 28).toNat) := by
    rw [V7,V28]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (x) < 2^64), addrVal (by omega : (y) < 2^64)]
    omega
  obtain ⟨u34,F34,H34⟩ := branch (s := s33) H33 (by decide) (by decide) (br 7 28 64 .BLTU)
    (by decide) (decode132 _ H33.board) (retireBltu _ s33 H33.agree H33.board 7 28 64 (by
        apply access0_of_mod2
        change (s33.pc + (64#13).signExtend 64).toNat % 2 = 0
        rw [H33.pc,pcAt,BitVec.add_assoc,show addr 132 + (64#13).signExtend 64 = addr 196 from rfl,
          pcNat H33.code (by decide)]
        have := H33.code.aligned
        omega)) rfl 196 (by
      change (if decide ((s33.reg 7).toNat < (s33.reg 28).toNat) then {s33 with pc := s33.pc + (64#13).signExtend 64} else cpuAdvance s33 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test33]
      rw [H33.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s34 := {s33 with pc := pcAt e 196}
  exact F27.pre (F28.pre (F29.pre (F30.pre (F31.pre (F32.pre (F33.pre (F34.pre (rest u34 s34 H34 mem
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R16] <;> rfl) answer))))))))

private theorem loadPairTo12 (ha : admitted e m a) (he : Entry m a) {i j x y : Nat}
    (h0 : i+8 ≤ a.size) (h1 : j+8 ≤ a.size) (h2 : i % 8 = 4) (h3 : j % 8 = 0) (h4 : u64At m (a.bytes+ i) = (x)) (h5 : u64At m (a.bytes+j) = (y)) (test : ¬(x < y))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p12 i j x y) vout tail) :
    (W e m a) (.p11 i j) vout (loadPair i j .rv ++ tail) := by
  intro u26 s26 H26 mem R10 R12 R17 R15 R31 R14 R16 answer
  obtain ⟨u27,F27,H27⟩ := setReg (s := s26) H26 (by decide) (by decide) (alu 5 10 14 .ADD)
    (by decide) (decode104 _ H26.board) (retireAdd _ s26 H26.agree H26.board 5 10 14) rfl
    5 (addr (a.bytes+(i))) (by decide) (by
      change cpuPut (cpuAdvance s26 4) 5 (s26.reg 10 + s26.reg 14) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R10, R14, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  let s27 := cpuPut (cpuAdvance s26 4) 5 (addr (a.bytes+(i)))
  obtain ⟨u28,F28,H28⟩ := loadShort ha he (s := s27) H27 (by decide) (by decide) mem
    7 5 0 (a.bytes+ i) (by
      change s27.reg 5 + addr 0 = _
      simp (config := {decide := true}) only [s27, putSelf, putOther, regPC, ← BitVec.ofNat_add, Nat.add_zero])
    (by omega) (by have := he.bytesAligned;omega) (by decide)
    (by decide) (decode108 _ H27.board)
  let s28 := cpuPut (cpuAdvance s27 4) 7 (addr (u32At m (a.bytes+ i)))
  obtain ⟨u29,F29,H29⟩ := loadShort ha he (s := s28) H28 (by decide) (by decide) mem
    5 5 4 (a.bytes+ i+4) (by
      change s28.reg 5 + addr 4 = _
      simp (config := {decide := true}) only [s28, s27, putSelf, putOther, regPC, ← BitVec.ofNat_add, Nat.add_zero])
    (by omega) (by have := he.bytesAligned;omega) (by decide)
    (by decide) (decode112 _ H28.board)
  let s29 := cpuPut (cpuAdvance s28 4) 5 (addr (u32At m (a.bytes+ i+4)))
  obtain ⟨u30,F30,H30⟩ := setReg (s := s29) H29 (by decide) (by decide) (shift 5 5 32 .SLLI)
    (by decide) (decode116 _ H29.board) (retireSll _ s29 H29.agree H29.board 5 5 32) rfl
    5 (addr (u32At m (a.bytes+ i+4)) <<< (32 : Nat)) (by decide) (by
      change cpuPut (cpuAdvance s29 4) 5 (s29.reg 5 <<< (32 : Nat)) = _
      simp (config := {decide := true}) only [s29, s28, s27, putSelf, putOther, regPC] <;> rfl)
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  let s30 := cpuPut (cpuAdvance s29 4) 5 (addr (u32At m (a.bytes+ i+4)) <<< (32 : Nat))
  obtain ⟨u31,F31,H31⟩ := setReg (s := s30) H30 (by decide) (by decide) (alu 7 7 5 .OR)
    (by decide) (decode120 _ H30.board) (NodeEth1Period.retireOr _ s30 H30.agree H30.board 7 7 5) rfl
    7 (addr (x)) (by decide) (by
      change cpuPut (cpuAdvance s30 4) 7 (s30.reg 7 ||| s30.reg 5) = _
      simp (config := {decide := true}) only [s30, s29, s28, s27, putSelf, putOther, regPC, joinWords,h4] <;> rfl)
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
  let s31 := cpuPut (cpuAdvance s30 4) 7 (addr (x))
  obtain ⟨u32,F32,H32⟩ := setReg (s := s31) H31 (by decide) (by decide) (alu 5 10 16 .ADD)
    (by decide) (decode124 _ H31.board) (retireAdd _ s31 H31.agree H31.board 5 10 16) rfl
    5 (addr (a.bytes+(j))) (by decide) (by
      change cpuPut (cpuAdvance s31 4) 5 (s31.reg 10 + s31.reg 16) = _
      simp (config := {decide := true}) only [s31, s30, s29, s28, s27, putSelf, putOther, regPC, R10, R16, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s31 4) 5 (addr (a.bytes+(j)))
  obtain ⟨u33,F33,H33⟩ := read ha (s := s32) H32 (by decide) (by decide) 5 (a.bytes+j) (a.size-j)
    (by simp (config := {decide := true}) only [s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC]) mem
    (by have := he.bytesFit; unfold Fits at *;omega)
    (by have := he.bytesAligned;omega) (tailWindow ha.2.2.2.1 (by omega))
    (fun _ hq => Or.inl (tailWithin hq)) 28 0 (by omega) (by decide) (by decide)
    (by decide) (decode128 _ H32.board)
  have D33 : addr (u64At m (a.bytes+j+0)) = addr (y) := by simp only [Nat.add_zero,h5]
  rw [D33] at F33 H33
  let s33 := cpuPut (cpuAdvance s32 4) 28 (addr (y))
  have sx := SeenSize.u64At_lt m (a.bytes+ i)
  have sy := SeenSize.u64At_lt m (a.bytes+j)
  rw [h4] at sx
  rw [h5] at sy
  have V7 : s33.reg 7 = addr (x) := by
    simp (config := {decide := true}) only [s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC] <;> rfl
  have V28 : s33.reg 28 = addr (y) := by
    simp (config := {decide := true}) only [s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC] <;> rfl
  have test33 : ¬((s33.reg 7).toNat < (s33.reg 28).toNat) := by
    rw [V7,V28]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (x) < 2^64), addrVal (by omega : (y) < 2^64)]
    omega
  obtain ⟨u34,F34,H34⟩ := branch (s := s33) H33 (by decide) (by decide) (br 7 28 64 .BLTU)
    (by decide) (decode132 _ H33.board) (retireBltu _ s33 H33.agree H33.board 7 28 64 (by
        apply access0_of_mod2
        change (s33.pc + (64#13).signExtend 64).toNat % 2 = 0
        rw [H33.pc,pcAt,BitVec.add_assoc,show addr 132 + (64#13).signExtend 64 = addr 196 from rfl,
          pcNat H33.code (by decide)]
        have := H33.code.aligned
        omega)) rfl 136 (by
      change (if decide ((s33.reg 7).toNat < (s33.reg 28).toNat) then {s33 with pc := s33.pc + (64#13).signExtend 64} else cpuAdvance s33 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test33]
      exact congrArg (fun pc => {s33 with pc := pc}) (advanceAt (s := s33) H33.pc 4)) rfl
  let s34 := {s33 with pc := pcAt e 136}
  exact F27.pre (F28.pre (F29.pre (F30.pre (F31.pre (F32.pre (F33.pre (F34.pre (rest u34 s34 H34 mem
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC, R16] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC] <;> rfl)
    (by simp (config := {decide := true}) only [s34, s33, s32, s31, s30, s29, s28, s27, putSelf, putOther, regPC] <;> rfl) answer))))))))

private theorem compareGreaterTo20 (_ha : admitted e m a) (_he : Entry m a) {i j x y : Nat}
    (h0 : x < 2^64) (h1 : y < 2^64) (test : y < x)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p20 i j) vout tail) :
    (W e m a) (.p12 i j x y) vout (compareGreater .rv ++ tail) := by
  intro u34 s34 H34 mem R10 R12 R17 R15 R31 R14 R16 R7 R28 answer
  have V28 : s34.reg 28 = addr (y) := R28
  have V7 : s34.reg 7 = addr (x) := R7
  have test34 : ((s34.reg 28).toNat < (s34.reg 7).toNat) := by
    rw [V28,V7]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (y) < 2^64), addrVal (by omega : (x) < 2^64)]
    omega
  obtain ⟨u35,F35,H35⟩ := branch (s := s34) H34 (by decide) (by decide) (br 28 7 68 .BLTU)
    (by decide) (decode136 _ H34.board) (retireBltu _ s34 H34.agree H34.board 28 7 68 (by
        apply access0_of_mod2
        change (s34.pc + (68#13).signExtend 64).toNat % 2 = 0
        rw [H34.pc,pcAt,BitVec.add_assoc,show addr 136 + (68#13).signExtend 64 = addr 204 from rfl,
          pcNat H34.code (by decide)]
        have := H34.code.aligned
        omega)) rfl 204 (by
      change (if decide ((s34.reg 28).toNat < (s34.reg 7).toNat) then {s34 with pc := s34.pc + (68#13).signExtend 64} else cpuAdvance s34 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test34]
      rw [H34.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s35 := {s34 with pc := pcAt e 204}
  exact F35.pre (rest u35 s35 H35 mem
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R16] <;> rfl) answer)

private theorem compareGreaterTo13 (_ha : admitted e m a) (_he : Entry m a) {i j x y : Nat}
    (h0 : x < 2^64) (h1 : y < 2^64) (test : ¬(y < x))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p13 i j x) vout tail) :
    (W e m a) (.p12 i j x y) vout (compareGreater .rv ++ tail) := by
  intro u34 s34 H34 mem R10 R12 R17 R15 R31 R14 R16 R7 R28 answer
  have V28 : s34.reg 28 = addr (y) := R28
  have V7 : s34.reg 7 = addr (x) := R7
  have test34 : ¬((s34.reg 28).toNat < (s34.reg 7).toNat) := by
    rw [V28,V7]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (y) < 2^64), addrVal (by omega : (x) < 2^64)]
    omega
  obtain ⟨u35,F35,H35⟩ := branch (s := s34) H34 (by decide) (by decide) (br 28 7 68 .BLTU)
    (by decide) (decode136 _ H34.board) (retireBltu _ s34 H34.agree H34.board 28 7 68 (by
        apply access0_of_mod2
        change (s34.pc + (68#13).signExtend 64).toNat % 2 = 0
        rw [H34.pc,pcAt,BitVec.add_assoc,show addr 136 + (68#13).signExtend 64 = addr 204 from rfl,
          pcNat H34.code (by decide)]
        have := H34.code.aligned
        omega)) rfl 140 (by
      change (if decide ((s34.reg 28).toNat < (s34.reg 7).toNat) then {s34 with pc := s34.pc + (68#13).signExtend 64} else cpuAdvance s34 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test34]
      exact congrArg (fun pc => {s34 with pc := pc}) (advanceAt (s := s34) H34.pc 4)) rfl
  let s35 := {s34 with pc := pcAt e 140}
  exact F35.pre (rest u35 s35 H35 mem
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R16] <;> rfl)
    (by simp (config := {decide := true}) only [s35, putSelf, putOther, regPC, R7] <;> rfl) answer)

private theorem resetRecordsTo14 (_ha : admitted e m a) (_he : Entry m a) {i j x : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p14 i j x 0) vout tail) :
    (W e m a) (.p13 i j x) vout (resetRecords .rv ++ tail) := by
  intro u35 s35 H35 mem R10 R12 R17 R15 R31 R14 R16 R7 answer
  obtain ⟨u36,F36,H36⟩ := setReg (s := s35) H35 (by decide) (by decide) (addi 29 0 0)
    (by decide) (decode140 _ H35.board) (retireAddi _ s35 H35.agree H35.board 29 0 0) rfl
    29 (addr (0)) (by decide) rfl
    (ev := quiet e 140) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s35 4) 29 (addr (0))
  exact F36.pre (rest u36 s36 H36 mem
    (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, R16] <;> rfl)
    (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC, R7] <;> rfl)
    (by simp (config := {decide := true}) only [s36, putSelf, putOther, regPC] <;> rfl) answer)

private theorem recordEndTo22 (_ha : admitted e m a) (he : Entry m a) {i j x p : Nat} (test : p = used a.draft)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p22) vout tail) :
    (W e m a) (.p14 i j x p) vout (recordEnd .rv ++ tail) := by
  intro u36 s36 H36 mem R10 R12 R17 R15 R31 R14 R16 R7 R29 answer
  have small := he.draftSmall
  have V29 : s36.reg 29 = addr (p) := R29
  have V31 : s36.reg 31 = addr (used a.draft) := R31
  have test36 : ((s36.reg 31).toNat ≤ (s36.reg 29).toNat) := by
    rw [V29,V31]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (p) < 2^64), addrVal (by omega : (used a.draft) < 2^64)]
    omega
  obtain ⟨u37,F37,H37⟩ := branch (s := s36) H36 (by decide) (by decide) (br 29 31 76 .BGEU)
    (by decide) (decode144 _ H36.board) (retireBgeu _ s36 H36.agree H36.board 29 31 76 (by decide) (H36.even (by decide) (by decide))) rfl 220 (by
      change (if decide ((s36.reg 31).toNat ≤ (s36.reg 29).toNat) then {s36 with pc := s36.pc + (76#13).signExtend 64} else cpuAdvance s36 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test36]
      rw [H36.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s37 := {s36 with pc := pcAt e 220}
  exact F37.pre (rest u37 s37 H37 mem answer)

private theorem recordEndTo15 (_ha : admitted e m a) (he : Entry m a) {i j x p : Nat} (test : p < used a.draft)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p15 i j x p) vout tail) :
    (W e m a) (.p14 i j x p) vout (recordEnd .rv ++ tail) := by
  intro u36 s36 H36 mem R10 R12 R17 R15 R31 R14 R16 R7 R29 answer
  have small := he.draftSmall
  have V29 : s36.reg 29 = addr (p) := R29
  have V31 : s36.reg 31 = addr (used a.draft) := R31
  have test36 : ¬((s36.reg 31).toNat ≤ (s36.reg 29).toNat) := by
    rw [V29,V31]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (p) < 2^64), addrVal (by omega : (used a.draft) < 2^64)]
    omega
  obtain ⟨u37,F37,H37⟩ := branch (s := s36) H36 (by decide) (by decide) (br 29 31 76 .BGEU)
    (by decide) (decode144 _ H36.board) (retireBgeu _ s36 H36.agree H36.board 29 31 76 (by decide) (H36.even (by decide) (by decide))) rfl 148 (by
      change (if decide ((s36.reg 31).toNat ≤ (s36.reg 29).toNat) then {s36 with pc := s36.pc + (76#13).signExtend 64} else cpuAdvance s36 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test36]
      exact congrArg (fun pc => {s36 with pc := pc}) (advanceAt (s := s36) H36.pc 4)) rfl
  let s37 := {s36 with pc := pcAt e 148}
  exact F37.pre (rest u37 s37 H37 mem
    (by simp (config := {decide := true}) only [s37, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s37, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s37, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s37, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s37, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s37, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s37, putSelf, putOther, regPC, R16] <;> rfl)
    (by simp (config := {decide := true}) only [s37, putSelf, putOther, regPC, R7] <;> rfl)
    (by simp (config := {decide := true}) only [s37, putSelf, putOther, regPC, R29] <;> rfl) answer)

private theorem loadTopicTo17 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+8 ≤ used a.draft) (h1 : p % 8 = 0) (h2 : u64At m (a.records+p) = v) (test : v ≠ 5)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p17 i j x p) vout tail) :
    (W e m a) (.p15 i j x p) vout (loadTopic p .rv ++ tail) := by
  intro u37 s37 H37 mem R10 R12 R17 R15 R31 R14 R16 R7 R29 answer
  obtain ⟨u38,F38,H38⟩ := setReg (s := s37) H37 (by decide) (by decide) (alu 30 12 29 .ADD)
    (by decide) (decode148 _ H37.board) (retireAdd _ s37 H37.agree H37.board 30 12 29) rfl
    30 (addr (a.records+(p))) (by decide) (by
      change cpuPut (cpuAdvance s37 4) 30 (s37.reg 12 + s37.reg 29) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R12, R29, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 148) (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩)
  let s38 := cpuPut (cpuAdvance s37 4) 30 (addr (a.records+(p)))
  obtain ⟨u39,F39,H39⟩ := read ha (s := s38) H38 (by decide) (by decide) 30 (a.records+p) (used a.draft-p)
    (by simp (config := {decide := true}) only [s38, putSelf, putOther, regPC]) mem
    (by have := he.recordsFit; unfold Fits at *;omega)
    (by have := he.recordsAligned;omega) (tailWindow ha.2.2.2.2.1 (by omega))
    (fun _ hq => Or.inr (Or.inr (tailWithin hq))) 5 0 (by omega) (by decide) (by decide)
    (by decide) (decode152 _ H38.board)
  have D39 : addr (u64At m (a.records+p+0)) = addr (v) := by simp only [Nat.add_zero,h2]
  rw [D39] at F39 H39
  let s39 := cpuPut (cpuAdvance s38 4) 5 (addr (v))
  obtain ⟨u40,F40,H40⟩ := setReg (s := s39) H39 (by decide) (by decide) (addi 6 0 5)
    (by decide) (decode156 _ H39.board) (retireAddi _ s39 H39.agree H39.board 6 0 5) rfl
    6 (addr (5)) (by decide) rfl
    (ev := quiet e 156) (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s39 4) 6 (addr (5))
  have small := SeenSize.u64At_lt m (a.records+p)
  rw [h2] at small
  have V5 : s40.reg 5 = addr (v) := by
    simp (config := {decide := true}) only [s40, s39, s38, putSelf, putOther, regPC] <;> rfl
  have V6 : s40.reg 6 = addr (5) := by
    simp (config := {decide := true}) only [s40, s39, s38, putSelf, putOther, regPC] <;> rfl
  have test40 : (s40.reg 5 ≠ s40.reg 6) := by
    rw [V5,V6]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (5) < 2^64)]
    omega
  obtain ⟨u41,F41,H41⟩ := branch (s := s40) H40 (by decide) (by decide) (br 5 6 12 .BNE)
    (by decide) (decode160 _ H40.board) (retireBne _ s40 H40.agree H40.board 5 6 12 (by decide) (H40.even (by decide) (by decide))) rfl 172 (by
      change (if decide (s40.reg 5 ≠ s40.reg 6) then {s40 with pc := s40.pc + (12#13).signExtend 64} else cpuAdvance s40 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test40]
      rw [H40.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s41 := {s40 with pc := pcAt e 172}
  exact F38.pre (F39.pre (F40.pre (F41.pre (rest u41 s41 H41 mem
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R16] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R7] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R29] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC] <;> rfl) answer))))

private theorem loadTopicTo16 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+8 ≤ used a.draft) (h1 : p % 8 = 0) (h2 : u64At m (a.records+p) = v) (test : ¬(v ≠ 5))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p16 i j x p) vout tail) :
    (W e m a) (.p15 i j x p) vout (loadTopic p .rv ++ tail) := by
  intro u37 s37 H37 mem R10 R12 R17 R15 R31 R14 R16 R7 R29 answer
  obtain ⟨u38,F38,H38⟩ := setReg (s := s37) H37 (by decide) (by decide) (alu 30 12 29 .ADD)
    (by decide) (decode148 _ H37.board) (retireAdd _ s37 H37.agree H37.board 30 12 29) rfl
    30 (addr (a.records+(p))) (by decide) (by
      change cpuPut (cpuAdvance s37 4) 30 (s37.reg 12 + s37.reg 29) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R12, R29, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 148) (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩)
  let s38 := cpuPut (cpuAdvance s37 4) 30 (addr (a.records+(p)))
  obtain ⟨u39,F39,H39⟩ := read ha (s := s38) H38 (by decide) (by decide) 30 (a.records+p) (used a.draft-p)
    (by simp (config := {decide := true}) only [s38, putSelf, putOther, regPC]) mem
    (by have := he.recordsFit; unfold Fits at *;omega)
    (by have := he.recordsAligned;omega) (tailWindow ha.2.2.2.2.1 (by omega))
    (fun _ hq => Or.inr (Or.inr (tailWithin hq))) 5 0 (by omega) (by decide) (by decide)
    (by decide) (decode152 _ H38.board)
  have D39 : addr (u64At m (a.records+p+0)) = addr (v) := by simp only [Nat.add_zero,h2]
  rw [D39] at F39 H39
  let s39 := cpuPut (cpuAdvance s38 4) 5 (addr (v))
  obtain ⟨u40,F40,H40⟩ := setReg (s := s39) H39 (by decide) (by decide) (addi 6 0 5)
    (by decide) (decode156 _ H39.board) (retireAddi _ s39 H39.agree H39.board 6 0 5) rfl
    6 (addr (5)) (by decide) rfl
    (ev := quiet e 156) (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s39 4) 6 (addr (5))
  have small := SeenSize.u64At_lt m (a.records+p)
  rw [h2] at small
  have V5 : s40.reg 5 = addr (v) := by
    simp (config := {decide := true}) only [s40, s39, s38, putSelf, putOther, regPC] <;> rfl
  have V6 : s40.reg 6 = addr (5) := by
    simp (config := {decide := true}) only [s40, s39, s38, putSelf, putOther, regPC] <;> rfl
  have test40 : ¬(s40.reg 5 ≠ s40.reg 6) := by
    rw [V5,V6]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (5) < 2^64)]
    omega
  obtain ⟨u41,F41,H41⟩ := branch (s := s40) H40 (by decide) (by decide) (br 5 6 12 .BNE)
    (by decide) (decode160 _ H40.board) (retireBne _ s40 H40.agree H40.board 5 6 12 (by decide) (H40.even (by decide) (by decide))) rfl 164 (by
      change (if decide (s40.reg 5 ≠ s40.reg 6) then {s40 with pc := s40.pc + (12#13).signExtend 64} else cpuAdvance s40 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test40]
      exact congrArg (fun pc => {s40 with pc := pc}) (advanceAt (s := s40) H40.pc 4)) rfl
  let s41 := {s40 with pc := pcAt e 164}
  exact F38.pre (F39.pre (F40.pre (F41.pre (rest u41 s41 H41 mem
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R16] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R7] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC, R29] <;> rfl)
    (by simp (config := {decide := true}) only [s41, s40, s39, s38, putSelf, putOther, regPC] <;> rfl) answer))))

private theorem readProposerTo18 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+32 ≤ used a.draft) (h1 : p % 8 = 0) (h2 : u64At m (a.records+p+24) = v) (h3 : x < 2^64) (test : v = (x))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p18 i j) vout tail) :
    (W e m a) (.p16 i j x p) vout (readProposer p .rv ++ tail) := by
  intro u41 s41 H41 mem R10 R12 R17 R15 R31 R14 R16 R7 R29 R30 answer
  obtain ⟨u42,F42,H42⟩ := read ha (s := s41) H41 (by decide) (by decide) 30 (a.records+p) (used a.draft-p)
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, R30]) mem
    (by have := he.recordsFit; unfold Fits at *;omega)
    (by have := he.recordsAligned;omega) (tailWindow ha.2.2.2.2.1 (by omega))
    (fun _ hq => Or.inr (Or.inr (tailWithin hq))) 5 24 (by omega) (by decide) (by decide)
    (by decide) (decode164 _ H41.board)
  have D42 : addr (u64At m (a.records+p+24)) = addr (v) := by simp only [Nat.add_zero,h2]
  rw [D42] at F42 H42
  let s42 := cpuPut (cpuAdvance s41 4) 5 (addr (v))
  have small := SeenSize.u64At_lt m (a.records+p+24)
  rw [h2] at small
  have V5 : s42.reg 5 = addr (v) := by
    simp (config := {decide := true}) only [s42, putSelf, putOther, regPC] <;> rfl
  have V7 : s42.reg 7 = addr (x) := by
    simp (config := {decide := true}) only [s42, putSelf, putOther, regPC, R7] <;> rfl
  have test42 : (s42.reg 5 = s42.reg 7) := by
    rw [V5,V7]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (x) < 2^64)]
    omega
  obtain ⟨u43,F43,H43⟩ := branch (s := s42) H42 (by decide) (by decide) (br 5 7 24 .BEQ)
    (by decide) (decode168 _ H42.board) (retireBeq _ s42 H42.agree H42.board 5 7 24 (by decide) (H42.even (by decide) (by decide))) rfl 192 (by
      change (if decide (s42.reg 5 = s42.reg 7) then {s42 with pc := s42.pc + (24#13).signExtend 64} else cpuAdvance s42 4) = _
      simp only [decide_eq_true_eq, ite_eq_left test42]
      rw [H42.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s43 := {s42 with pc := pcAt e 192}
  exact F42.pre (F43.pre (rest u43 s43 H43 mem
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R16] <;> rfl) answer))

private theorem readProposerTo17 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+32 ≤ used a.draft) (h1 : p % 8 = 0) (h2 : u64At m (a.records+p+24) = v) (h3 : x < 2^64) (test : ¬(v = (x)))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p17 i j x p) vout tail) :
    (W e m a) (.p16 i j x p) vout (readProposer p .rv ++ tail) := by
  intro u41 s41 H41 mem R10 R12 R17 R15 R31 R14 R16 R7 R29 R30 answer
  obtain ⟨u42,F42,H42⟩ := read ha (s := s41) H41 (by decide) (by decide) 30 (a.records+p) (used a.draft-p)
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, R30]) mem
    (by have := he.recordsFit; unfold Fits at *;omega)
    (by have := he.recordsAligned;omega) (tailWindow ha.2.2.2.2.1 (by omega))
    (fun _ hq => Or.inr (Or.inr (tailWithin hq))) 5 24 (by omega) (by decide) (by decide)
    (by decide) (decode164 _ H41.board)
  have D42 : addr (u64At m (a.records+p+24)) = addr (v) := by simp only [Nat.add_zero,h2]
  rw [D42] at F42 H42
  let s42 := cpuPut (cpuAdvance s41 4) 5 (addr (v))
  have small := SeenSize.u64At_lt m (a.records+p+24)
  rw [h2] at small
  have V5 : s42.reg 5 = addr (v) := by
    simp (config := {decide := true}) only [s42, putSelf, putOther, regPC] <;> rfl
  have V7 : s42.reg 7 = addr (x) := by
    simp (config := {decide := true}) only [s42, putSelf, putOther, regPC, R7] <;> rfl
  have test42 : ¬(s42.reg 5 = s42.reg 7) := by
    rw [V5,V7]
    simp only [ne_eq,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (x) < 2^64)]
    omega
  obtain ⟨u43,F43,H43⟩ := branch (s := s42) H42 (by decide) (by decide) (br 5 7 24 .BEQ)
    (by decide) (decode168 _ H42.board) (retireBeq _ s42 H42.agree H42.board 5 7 24 (by decide) (H42.even (by decide) (by decide))) rfl 172 (by
      change (if decide (s42.reg 5 = s42.reg 7) then {s42 with pc := s42.pc + (24#13).signExtend 64} else cpuAdvance s42 4) = _
      simp only [decide_eq_true_eq, ite_eq_right test42]
      exact congrArg (fun pc => {s42 with pc := pc}) (advanceAt (s := s42) H42.pc 4)) rfl
  let s43 := {s42 with pc := pcAt e 172}
  exact F42.pre (F43.pre (rest u43 s43 H43 mem
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R16] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R7] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R29] <;> rfl)
    (by simp (config := {decide := true}) only [s43, s42, putSelf, putOther, regPC, R30] <;> rfl) answer))

private theorem skipRecordTo14 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+16 ≤ used a.draft) (h1 : p % 8 = 0) (h2 : u64At m (a.records+p+8) = v) (_h3 : v < 2^32)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p14 i j x (p + (16 + roundUp8 v))) vout tail) :
    (W e m a) (.p17 i j x p) vout (skipRecord p .rv ++ tail) := by
  intro u43 s43 H43 mem R10 R12 R17 R15 R31 R14 R16 R7 R29 R30 answer
  obtain ⟨u44,F44,H44⟩ := read ha (s := s43) H43 (by decide) (by decide) 30 (a.records+p) (used a.draft-p)
    (by simp (config := {decide := true}) only [putSelf, putOther, regPC, R30]) mem
    (by have := he.recordsFit; unfold Fits at *;omega)
    (by have := he.recordsAligned;omega) (tailWindow ha.2.2.2.2.1 (by omega))
    (fun _ hq => Or.inr (Or.inr (tailWithin hq))) 5 8 (by omega) (by decide) (by decide)
    (by decide) (decode172 _ H43.board)
  have D44 : addr (u64At m (a.records+p+8)) = addr (v) := by simp only [Nat.add_zero,h2]
  rw [D44] at F44 H44
  let s44 := cpuPut (cpuAdvance s43 4) 5 (addr (v))
  obtain ⟨u45,F45,H45⟩ := setReg (s := s44) H44 (by decide) (by decide) (addi 5 5 23)
    (by decide) (decode176 _ H44.board) (retireAddi _ s44 H44.agree H44.board 5 5 23) rfl
    5 (addr (v+(23))) (by decide) (by
      change cpuPut (cpuAdvance s44 4) 5 (s44.reg 5 + addr 23) = _
      simp (config := {decide := true}) only [s44, putSelf, putOther, regPC, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 176) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s45 := cpuPut (cpuAdvance s44 4) 5 (addr (v+(23)))
  obtain ⟨u46,F46,H46⟩ := setReg (s := s45) H45 (by decide) (by decide) (immediate 5 5 4088 .ANDI)
    (by decide) (decode180 _ H45.board) (lantern_seen_size.retireAndi _ s45 H45.agree H45.board 5 5 4088) rfl
    5 (addr (16 + roundUp8 v)) (by decide) (by
      change cpuPut (cpuAdvance s45 4) 5 (s45.reg 5 &&& (-8#64)) = _
      simp (config := {decide := true}) only [s45, s44, putSelf, putOther, regPC, padded] <;> rfl)
    (ev := quiet e 180) (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩)
  let s46 := cpuPut (cpuAdvance s45 4) 5 (addr (16 + roundUp8 v))
  obtain ⟨u47,F47,H47⟩ := setReg (s := s46) H46 (by decide) (by decide) (alu 29 29 5 .ADD)
    (by decide) (decode184 _ H46.board) (retireAdd _ s46 H46.agree H46.board 29 29 5) rfl
    29 (addr (p+(16 + roundUp8 v))) (by decide) (by
      change cpuPut (cpuAdvance s46 4) 29 (s46.reg 29 + s46.reg 5) = _
      simp (config := {decide := true}) only [s46, s45, s44, putSelf, putOther, regPC, R29, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 184) (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  let s47 := cpuPut (cpuAdvance s46 4) 29 (addr (p+(16 + roundUp8 v)))
  obtain ⟨u48,F48,H48⟩ := branch (s := s47) H47 (by decide) (by decide) (jump (-44))
    (by decide) (decode188 _ H47.board) (retireJump _ s47 H47.agree H47.board (-44) (by decide) (H47.even (by decide) (by decide))) rfl 144 (by
      change {s47 with pc := s47.pc + ((-44) : BitVec 21).signExtend 64} = _
      rw [H47.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s48 := {s47 with pc := pcAt e 144}
  exact F44.pre (F45.pre (F46.pre (F47.pre (F48.pre (rest u48 s48 H48 mem
    (by simp (config := {decide := true}) only [s48, s47, s46, s45, s44, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s48, s47, s46, s45, s44, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s48, s47, s46, s45, s44, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s48, s47, s46, s45, s44, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s48, s47, s46, s45, s44, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s48, s47, s46, s45, s44, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s48, s47, s46, s45, s44, putSelf, putOther, regPC, R16] <;> rfl)
    (by simp (config := {decide := true}) only [s48, s47, s46, s45, s44, putSelf, putOther, regPC, R7] <;> rfl)
    (by simp (config := {decide := true}) only [s48, s47, s46, s45, s44, putSelf, putOther, regPC, R29] <;> rfl) answer)))))

private theorem bothTickTo19 (_ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p19 i (j+8)) vout tail) :
    (W e m a) (.p18 i j) vout (bothTick .rv ++ tail) := by
  intro u48 s48 H48 mem R10 R12 R17 R15 R31 R14 R16 answer
  obtain ⟨u49,F49,H49⟩ := setReg (s := s48) H48 (by decide) (by decide) (addi 16 16 8)
    (by decide) (decode192 _ H48.board) (retireAddi _ s48 H48.agree H48.board 16 16 8) rfl
    16 (addr (j+(8))) (by decide) (by
      change cpuPut (cpuAdvance s48 4) 16 (s48.reg 16 + addr 8) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R16, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 192) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s49 := cpuPut (cpuAdvance s48 4) 16 (addr (j+(8)))
  exact F49.pre (rest u49 s49 H49 mem
    (by simp (config := {decide := true}) only [s49, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s49, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s49, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s49, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s49, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s49, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s49, putSelf, putOther, regPC, R16] <;> rfl) answer)

private theorem leftTickTo9 (_ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p9 (i+8) j) vout tail) :
    (W e m a) (.p19 i j) vout (leftTick .rv ++ tail) := by
  intro u49 s49 H49 mem R10 R12 R17 R15 R31 R14 R16 answer
  obtain ⟨u50,F50,H50⟩ := setReg (s := s49) H49 (by decide) (by decide) (addi 14 14 8)
    (by decide) (decode196 _ H49.board) (retireAddi _ s49 H49.agree H49.board 14 14 8) rfl
    14 (addr (i+(8))) (by decide) (by
      change cpuPut (cpuAdvance s49 4) 14 (s49.reg 14 + addr 8) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R14, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 196) (Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,rfl,rfl⟩)
  let s50 := cpuPut (cpuAdvance s49 4) 14 (addr (i+(8)))
  obtain ⟨u51,F51,H51⟩ := branch (s := s50) H50 (by decide) (by decide) (jump (-104))
    (by decide) (decode200 _ H50.board) (retireJump _ s50 H50.agree H50.board (-104) (by decide) (H50.even (by decide) (by decide))) rfl 96 (by
      change {s50 with pc := s50.pc + ((-104) : BitVec 21).signExtend 64} = _
      rw [H50.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s51 := {s50 with pc := pcAt e 96}
  exact F50.pre (F51.pre (rest u51 s51 H51 mem
    (by simp (config := {decide := true}) only [s51, s50, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s51, s50, putSelf, putOther, regPC, R16] <;> rfl) answer))

private theorem rightTickTo9 (_ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p9 i (j+8)) vout tail) :
    (W e m a) (.p20 i j) vout (rightTick .rv ++ tail) := by
  intro u51 s51 H51 mem R10 R12 R17 R15 R31 R14 R16 answer
  obtain ⟨u52,F52,H52⟩ := setReg (s := s51) H51 (by decide) (by decide) (addi 16 16 8)
    (by decide) (decode204 _ H51.board) (retireAddi _ s51 H51.agree H51.board 16 16 8) rfl
    16 (addr (j+(8))) (by decide) (by
      change cpuPut (cpuAdvance s51 4) 16 (s51.reg 16 + addr 8) = _
      simp (config := {decide := true}) only [putSelf, putOther, regPC, R16, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 204) (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s51 4) 16 (addr (j+(8)))
  obtain ⟨u53,F53,H53⟩ := branch (s := s52) H52 (by decide) (by decide) (jump (-112))
    (by decide) (decode208 _ H52.board) (retireJump _ s52 H52.agree H52.board (-112) (by decide) (H52.even (by decide) (by decide))) rfl 96 (by
      change {s52 with pc := s52.pc + ((-112) : BitVec 21).signExtend 64} = _
      rw [H52.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s53 := {s52 with pc := pcAt e 96}
  exact F52.pre (F53.pre (rest u53 s53 H53 mem
    (by simp (config := {decide := true}) only [s53, s52, putSelf, putOther, regPC, R10] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, putSelf, putOther, regPC, R12] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, putSelf, putOther, regPC, R17] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, putSelf, putOther, regPC, R15] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, putSelf, putOther, regPC, R31] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, putSelf, putOther, regPC, R14] <;> rfl)
    (by simp (config := {decide := true}) only [s53, s52, putSelf, putOther, regPC, R16] <;> rfl) answer))

private theorem miss (ha : admitted e m a) (he : Entry m a) : (W e m a) .p21 0 (doneRows .rv) := by
  intro u53 s53 H53 mem answer
  obtain ⟨u54,F54,H54⟩ := setReg (s := s53) H53 (by decide) (by decide) (addi 5 0 0)
    (by decide) (decode212 _ H53.board) (retireAddi _ s53 H53.agree H53.board 5 0 0) rfl
    5 (addr (0)) (by decide) rfl
    (ev := quiet e 212) (Event.mk.injEq .. |>.mpr ⟨H53.pc,H53.sp,rfl,rfl⟩)
  let s54 := cpuPut (cpuAdvance s53 4) 5 (addr (0))
  obtain ⟨u55,F55,H55⟩ := branch (s := s54) H54 (by decide) (by decide) (jump (8))
    (by decide) (decode216 _ H54.board) (retireJump _ s54 H54.agree H54.board (8) (by decide) (H54.even (by decide) (by decide))) rfl 224 (by
      change {s54 with pc := s54.pc + ((8) : BitVec 21).signExtend 64} = _
      rw [H54.pc,pcAt,BitVec.add_assoc];rfl) rfl
  let s55 := {s54 with pc := pcAt e 224}
  exact F54.pre (F55.pre (commit224 ha he H55 mem (by rw [← answer]; simp (config := {decide := true}) only [s55, s54, putSelf, putOther, regPC] <;> rfl) (by rw [← answer];decide)))

private theorem hit (ha : admitted e m a) (he : Entry m a) : (W e m a) .p22 1 (accept .rv ++ publishFlag .rv) := by
  intro u55 s55 H55 mem answer
  obtain ⟨u56,F56,H56⟩ := setReg (s := s55) H55 (by decide) (by decide) (addi 5 0 1)
    (by decide) (decode220 _ H55.board) (retireAddi _ s55 H55.agree H55.board 5 0 1) rfl
    5 (addr (1)) (by decide) rfl
    (ev := quiet e 220) (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s55 4) 5 (addr (1))
  exact F56.pre (commit224 ha he H56 mem (by rw [← answer]; simp (config := {decide := true}) only [s56, putSelf, putOther, regPC] <;> rfl) (by rw [← answer];decide))

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e a)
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

  have H0 : Ready e 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem := funext h.memory
  have st : Steps a m .rv (W e m a) :=
    ⟨checkSizeTo21 ha he,
     checkSizeTo1 ha he,
     checkAlignmentTo21 ha he,
     checkAlignmentTo2 ha he,
     checkFirstTo21 ha he,
     checkFirstTo3 ha he,
     checkMiddleTo21 ha he,
     checkMiddleTo4 ha he,
     checkResidueTo21 ha he,
     checkResidueTo5 ha he,
     checkEndTo21 ha he,
     checkEndTo6 ha he,
     checkInnerTo21 ha he,
     checkInnerTo7 ha he,
     checkSecondTo21 ha he,
     checkSecondTo8 ha he,
     setStartTo9 ha he,
     leftEndTo21 ha he,
     leftEndTo10 ha he,
     rightEndTo21 ha he,
     rightEndTo11 ha he,
     loadPairTo19 ha he,
     loadPairTo12 ha he,
     compareGreaterTo20 ha he,
     compareGreaterTo13 ha he,
     resetRecordsTo14 ha he,
     recordEndTo22 ha he,
     recordEndTo15 ha he,
     loadTopicTo17 ha he,
     loadTopicTo16 ha he,
     readProposerTo18 ha he,
     readProposerTo17 ha he,
     skipRecordTo14 ha he,
     bothTickTo19 ha he,
     leftTickTo9 ha he,
     rightTickTo9 ha he,
     miss ha he,hit ha he⟩
  obtain ⟨final,walk,abi,sys,result,frame⟩ := startRun st he m0 s0 H0 mem
    (h.argRegs 0 (by simp [argsList])) (h.argRegs 1 (by simp [argsList]))
    (h.argRegs 2 (by simp [argsList])) rfl
  exact ⟨⟨final,walk,⟨abi,sys⟩,result,frame⟩⟩

end Lantern.Proofs.RISCV64.ProduceTakesSlashing
