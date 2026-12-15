import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.WithdrawalQueue.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.WithdrawalQueue

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WithdrawalQueue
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 11 ∧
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 17 → r ≠ 11 → r ≠ 12 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 17 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 17 → r ≠ 11 → r ≠ 12 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ length p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 17 ∨ dst  = 11 ∨ dst = 12 ∨ dst = 30 ∨ dst = 31)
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
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 17 ∨ rd  = 11 ∨ rd = 12 ∨ rd = 30 ∨ rd = 31)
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




private theorem window (ha : admitted e m a) {b : Nat}
    (l : a.state ≤ b) (lim : b+8 ≤ a.state+a.stateBytes) : RAMWindow (addr b) 8 := by
  have h := ha.2.2.1.offset (show b-a.state+8 ≤ a.stateBytes by omega)
  rw [← BitVec.ofNat_add,show a.state + (b-a.state) = b by omega] at h
  exact h

private structure Moving (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (z i k left : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a.version k u s
  base : s.reg 15 = addr (src a+z)
  out : s.reg 14 = addr (dst a+z)
  counter : s.reg 7 = addr left
  copied : Copied m a s.mem (z + i)
  aligned : z % 8 = 0

private theorem pair (he : Entry m a) (ok : a.processed < a.count) (ha : admitted e m a)
    {z i left : Nat} (h : Moving e m a z i k left u s) (le : z + i+8 ≤ span a)
    (al : i%8 = 0) (even : k%2 = 0) (lim : k+8 ≤ length a.version)
    (imm : BitVec 12) (ext : imm.signExtend 64 = addr i)
    (wide : isRVC (half a.version k) = false)
    (op : Dec32 a.version u k (readAt 6 15 imm))
    (wide' : isRVC (half a.version (k+4)) = false)
    (op' : ∀ v, ScalarBoard v → Dec32 a.version v (k+4) (publish 6 14 imm)) :
    ∃ v t, Moving e m a z (i+8) (k+8) left v t ∧ ∀ l, Runs e m a v t l →
      Runs e m a u s (readLog e k (src a+(z + i)) :: writeLog e (k+4) (dst a+(z + i)) :: l) := by
  have hs := srcLayout he ok
  have hd := sizes he
  have hb := spanBound a
  have az := h.aligned
  have dl : a.state ≤ dst a := Nat.le_add_right ..
  let p := src a+(z + i)
  let b := dst a+(z + i)
  let val := u64At m p
  have ptr : s.reg 15 + imm.signExtend 64 = addr p := by
    rw [h.base,ext,← BitVec.ofNat_add,Nat.add_assoc]
  obtain ⟨v,f,hv⟩ := read ha h.ready even (by omega) 15 p 8 0 val (equalWord ok h.copied le)
    (by unfold Fits p;omega) (by unfold p;omega) (window ha (by unfold p;omega) (by unfold p;omega))
    (fun q hq => by apply Or.inl;unfold Within at *;unfold p at hq;omega) 6 (by decide) imm ptr
    (by decide) wide op
  let t := cpuPut (cpuAdvance s 4) 6 (addr val)
  have out : t.reg 14 + imm.signExtend 64 = addr b := by
    unfold t
    rw [putOther _ _ _ _ _ (by decide),h.out,ext,← BitVec.ofNat_add,Nat.add_assoc]
  obtain ⟨w,g,hw,store⟩ := write ha hv (by omega) lim 6 14 imm b val out
    (putSelf s 4 6 _ (by decide)) (by unfold Fits b;omega) (by unfold b;omega)
    (window ha (by unfold b;omega) (by unfold b;omega))
    (GetCurrentEpoch.u64At_lt _ _) (allow le) wide' (op' v hv.board)
  refine ⟨w,_,⟨hw,?_,?_,?_,extend he h.copied le store,az⟩,fun _ rest => f.pre (g.pre rest)⟩
  · exact (putOther s 4 6 15 (addr val) (by decide)).trans h.base
  · exact (putOther s 4 6 14 (addr val) (by decide)).trans h.out
  · exact (putOther s 4 6 7 (addr val) (by decide)).trans h.counter



def rowLog (e : Env) (a : Args) (z : Nat) (l : List Event) : List Event :=
  readLog e 56 (src a+(z+0)) :: writeLog e 60 (dst a+(z+0)) ::
    readLog e 64 (src a+(z+8)) :: writeLog e 68 (dst a+(z+8)) ::
    readLog e 72 (src a+(z+16)) :: writeLog e 76 (dst a+(z+16)) ::
    (if builder a.version then readLog e 80 (src a+(z+24)) :: writeLog e 84 (dst a+(z+24)) ::
    readLog e 88 (src a+(z+32)) :: writeLog e 92 (dst a+(z+32)) ::
    l else l)

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _, 0 => [quiet e (bodyEnd a.version+16),quiet e (bodyEnd a.version+20)]
  | z, left+1 => rowLog e a z (quiet e (bodyEnd a.version) :: quiet e (bodyEnd a.version+4) ::
      quiet e (bodyEnd a.version+8) :: quiet e (bodyEnd a.version+12) :: loopLog e a (z+width a) left)

private theorem row (he : Entry m a) (ok : a.processed < a.count) (ha : admitted e m a)
    {z left : Nat} (h0 : Moving e m a z 0 56 left u s) (le : z+width a ≤ span a) :
    ∃ v t, Moving e m a z (width a) (bodyEnd a.version) left v t ∧ ∀ l, Runs e m a v t l →
      Runs e m a u s (rowLog e a z l) := by
  have lo : 24 ≤ width a := by unfold width stride;split <;> decide
  obtain ⟨u1,s1,h1,t0⟩ := pair he ok ha h0 (by omega) (by decide) (by decide)
    (by generalize a.version = v;cases v <;> decide) 0 (by decide) (by generalize a.version = v;cases v <;> decide)
    (decode56 _ _ h0.ready.board) (by generalize a.version = v;cases v <;> decide) (decode60 _)
  obtain ⟨u2,s2,h2,t1⟩ := pair he ok ha h1 (by omega) (by decide) (by decide)
    (by generalize a.version = v;cases v <;> decide) 8 (by decide) (by generalize a.version = v;cases v <;> decide)
    (decode64 _ _ h1.ready.board) (by generalize a.version = v;cases v <;> decide) (decode68 _)
  obtain ⟨u3,s3,h3,t2⟩ := pair he ok ha h2 (by omega) (by decide) (by decide)
    (by generalize a.version = v;cases v <;> decide) 16 (by decide) (by generalize a.version = v;cases v <;> decide)
    (decode72 _ _ h2.ready.board) (by generalize a.version = v;cases v <;> decide) (decode76 _)

  by_cases hb : builder a.version = true
  · have hw : width a = 40 := by simp [width,stride,hb]
    obtain ⟨u4,s4,h4,t3⟩ := pair he ok ha h3 (by omega) (by decide) (by decide)
      (by revert hb;generalize a.version = v;cases v <;> decide) 24 (by decide) (by revert hb;generalize a.version = v;cases v <;> decide)
      (decode80 _ hb _ h3.ready.board) (by revert hb;generalize a.version = v;cases v <;> decide) (decode84 _ hb)
    obtain ⟨u5,s5,h5,t4⟩ := pair he ok ha h4 (by omega) (by decide) (by decide)
      (by revert hb;generalize a.version = v;cases v <;> decide) 32 (by decide) (by revert hb;generalize a.version = v;cases v <;> decide)
      (decode88 _ hb _ h4.ready.board) (by revert hb;generalize a.version = v;cases v <;> decide) (decode92 _ hb)

    simp only [hw,bodyEnd,hb,ite_true,rowLog]
    exact ⟨_,_,h5,fun _ run => t0 _ (t1 _ (t2 _ (t3 _ (t4 _ run))))⟩
  · simp only [width,stride,bodyEnd,hb,ite_false,rowLog]
    exact ⟨_,_,h3,fun _ run => t0 _ (t1 _ (t2 _ run))⟩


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

private theorem bump (he : Entry m a) (ha : admitted e m a)
    {z left : Nat} (h : Moving e m a z (width a) (bodyEnd a.version) (left+1) u s)
    (fit : left+1 ≤ remaining a) (le : z + width a + width a * left = span a)
    (ih : ∀ i, left = i+1 → ∀ {v t}, Moving e m a (z+width a) 0 56 (i+1) v t →
      Runs e m a v t (loopLog e a (z+width a) (i+1))) :
    Runs e m a u s (quiet e (bodyEnd a.version) :: quiet e (bodyEnd a.version+4) ::
      quiet e (bodyEnd a.version+8) :: quiet e (bodyEnd a.version+12) :: loopLog e a (z+width a) left) := by
  let k := bodyEnd a.version
  have H0 := h.ready
  have size : (delta a.version).signExtend 64 = addr (width a) := by
    unfold width;cases a.version <;> decide
  have even : bodyEnd a.version % 2 = 0 := by cases a.version <;> decide
  have lim : bodyEnd a.version + 36 ≤ length a.version := by cases a.version <;> decide
  let s1 := cpuPut (cpuAdvance s 4) 15 (addr (src a+(z+width a)))
  obtain ⟨u1,f0,H1⟩ := setReg (s := s) H0 (by omega) (by omega) (addi 15 15 (delta a.version))
    (by cases a.version <;> decide) (tail0 _ _ H0.board)
    (retireAddi _ _ H0.agree H0.board _ _ _) rfl 15 (addr (src a+(z+width a))) (by decide) (by
      change cpuPut (cpuAdvance s 4) 15 (s.reg 15 + ((delta a.version) : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [putOther,h.base,size,← BitVec.ofNat_add,Nat.add_assoc])
    (ev := quiet e (k+0)) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s2 := cpuPut (cpuAdvance s1 4) 14 (addr (dst a+(z+width a)))
  obtain ⟨u2,f1,H2⟩ := setReg (s := s1) H1 (by omega) (by omega) (addi 14 14 (delta a.version))
    (by cases a.version <;> decide) (tail1 _ _ H1.board)
    (retireAddi _ _ H1.agree H1.board _ _ _) rfl 14 (addr (dst a+(z+width a))) (by decide) (by
      change cpuPut (cpuAdvance s1 4) 14 (s1.reg 14 + ((delta a.version) : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [s1,putOther,h.out,size,← BitVec.ofNat_add,Nat.add_assoc])
    (ev := quiet e (k+4)) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  let s3 := cpuPut (cpuAdvance s2 4) 7 (addr left)
  obtain ⟨u3,f2,H3⟩ := setReg (s := s2) H2 (by omega) (by omega) (addi 7 7 (4095))
    (by cases a.version <;> decide) (tail2 _ _ H2.board)
    (retireAddi _ _ H2.agree H2.board _ _ _) rfl 7 (addr left) (by decide) (by
      change cpuPut (cpuAdvance s2 4) 7 (s2.reg 7 + ((4095) : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [s2,s1,putOther,h.counter]
      have hh : addr (left+1) + (4095 : BitVec 12).signExtend 64 = addr left := by
        unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
      rw [hh])
    (ev := quiet e (k+8)) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)

  have cnt : s3.reg 7 = addr left := putSelf _ _ _ _ (by decide)
  have nz : s3.reg 7 ≠ s3.reg 0 ↔ left ≠ 0 := by
    rw [cnt]
    change addr left ≠ 0 ↔ _
    constructor
    · intro hh eq;apply hh;rw [eq];rfl
    · intro hh eq
      have hnat := congrArg BitVec.toNat eq
      change left % 2^64 = 0 at hnat
      have := countFit he
      unfold remaining at fit
      omega
  have taken : s3.pc + (again a.version).signExtend 64 = pcAt e 56 := by
    rw [H3.pc,pcAt,BitVec.add_assoc]
    unfold pcAt
    congr 1
    cases a.version <;> decide
  let next := if left ≠ 0 then 56 else bodyEnd a.version+16
  have cpu : cpuStep s3 (br 7 0 (again a.version) .BNE) = {s3 with pc := pcAt e next} := by
    change (if decide (s3.reg 7 ≠ s3.reg 0) then {s3 with pc := s3.pc + (again a.version).signExtend 64}
      else cpuAdvance s3 4) = _
    simp only [decide_eq_true_eq,nz,taken,next]
    split
    · rfl
    · exact congrArg (fun pc => {s3 with pc := pc}) (advanceAt (s := s3) H3.pc 4)
  obtain ⟨v,f3,H4⟩ := branch (s := s3) H3 (by omega) (by omega) (br 7 0 (again a.version) .BNE)
    (by cases a.version <;> decide) (tail3 _ _ H3.board)
    (retireBne _ _ H3.agree H3.board 7 0 (again a.version) (by cases a.version <;> decide)
      (H3.even (by omega) (by omega))) rfl next cpu rfl
  apply f0.pre
  apply f1.pre
  apply f2.pre
  apply f3.pre
  let t := {s3 with pc := pcAt e next}
  have ht : Ready e a.version next v t := H4
  cases left with
  | zero =>
    have cp := h.copied
    rw [show z+width a = span a by simpa using le] at cp
    change Ready e a.version (bodyEnd a.version+16) v t at ht
    exact finish ha ht (after he cp) (by omega) (by omega) (by cases a.version <;> decide)
      (by cases a.version <;> decide) (tail4 _ _ ht.board) (tail5 _)
  | succ j =>
    apply ih j rfl
    refine ⟨ht,?_,?_,cnt,h.copied,?_⟩
    · change s3.reg 15 = _
      simp (config := {decide := true}) only [s3,s2,s1,putSelf,putOther]
    · change s3.reg 14 = _
      simp (config := {decide := true}) only [s3,s2,putSelf,putOther]
    · have := h.aligned;have := widthBounds a;omega

private theorem loop (he : Entry m a) (ok : a.processed < a.count) (ha : admitted e m a)
    {z left : Nat} (h : Moving e m a z 0 56 (left+1) u s)
    (le : z+width a*(left+1) = span a) (fit : left+1 ≤ remaining a) :
    Runs e m a u s (loopLog e a z (left+1)) := by
  induction left generalizing u s z with
  | _ =>
    rw [Nat.mul_succ] at le
    obtain ⟨v,t,hv,f⟩ := row he ok ha h (by omega)
    rw [loopLog]
    apply f
    apply bump he ha hv fit (by omega)
    first
    | exact fun _ h => (Nat.succ_ne_zero _ h.symm).elim
    | rename_i i ih
      intro j eq b c hc
      cases eq
      exact ih hc (by omega) (by omega)

def moveLog (e : Env) (a : Args) : List Event :=
  readLog e 36 (header a) :: quiet e 40 :: quiet e 44 :: quiet e 48 :: quiet e 52 ::
    loopLog e a 0 (remaining a)

private theorem move (he : Entry m a) (ok : a.processed < a.count) (ha : admitted e m a)
    (h : Ready e a.version 36 u s) (w : Write m (lengthAt a) (remaining a) s.mem)
    (base : s.reg 10 = addr a.state) (ptr : s.reg 5 = addr (header a))
    (processed : s.reg 6 = addr a.processed) (cnt : s.reg 7 = addr (remaining a)) :
    Runs e m a u s (moveLog e a) := by
  have l : 116 ≤ length a.version := by cases a.version <;> decide
  have b := sizes he
  have hb : a.state ≤ header a := Nat.le_add_right ..
  obtain ⟨u40,f36,H40⟩ := read ha h (by decide) (by omega) 5 (header a) 8 0 a.relative
    (preservedHeader he w) (by unfold Fits;omega) (by omega) (window ha hb (by omega))
    (fun q hq => by apply Or.inl;unfold Within at *;omega) 14 (by decide) 0
    (by rw [ptr];exact BitVec.add_zero _) (by decide) (by cases a.version <;> decide) (decode36 _ _ h.board)
  let s40 := cpuPut (cpuAdvance s 4) 14 (addr a.relative)
  obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by omega) (alu 14 10 14 .ADD)
    (by cases a.version <;> decide) (decode40 _ _ H40.board) (retireAdd _ _ H40.agree H40.board _ _ _) rfl
    14 (addr (dst a)) (by decide) (by
      change cpuPut _ 14 (s40.reg 10 + s40.reg 14) = _
      simp (config := {decide := true}) only [s40,putOther,putSelf,base,← BitVec.ofNat_add,dst])
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 14 (addr (dst a))
  obtain ⟨u48,f44,H48⟩ := setReg (s := s44) H44 (by decide) (by omega) (addi 15 0 (delta a.version))
    (by cases a.version <;> decide) (decode44 _ _ H44.board) (retireAddi _ _ H44.agree H44.board _ _ _) rfl
    15 (addr (width a)) (by decide) (by
      change cpuPut _ 15 (0#64 + (delta a.version).signExtend 64) = _
      rw [BitVec.zero_add,show (delta a.version).signExtend 64 = addr (width a) by
        unfold width;cases a.version <;> decide])
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 15 (addr (width a))
  obtain ⟨u52,f48,H52⟩ := setReg (s := s48) H48 (by decide) (by omega) (mulInst)
    (by cases a.version <;> decide) (decode48 _ _ H48.board) (retireMul _ _ H48.agree H48.board ) rfl
    15 (addr (skip a)) (by decide) (by
      change cpuPut _ 15 (mult_to_bits_half (l := 64) .Signed .Signed (s48.reg 6) (s48.reg 15) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,BitVec.mul_comm]
      simp (config := {decide := true}) only [s48,s44,s40,putOther,putSelf,processed,← BitVec.ofNat_mul,
        skip, Lantern.Reference.WithdrawalQueue.bytes])
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 15 (addr (skip a))
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide) (by omega) (alu 15 14 15 .ADD)
    (by cases a.version <;> decide) (decode52 _ _ H52.board) (retireAdd _ _ H52.agree H52.board _ _ _) rfl
    15 (addr (src a)) (by decide) (by
      change cpuPut _ 15 (s52.reg 14 + s52.reg 15) = _
      simp (config := {decide := true}) only [s52,s48,s44,putOther,putSelf,← BitVec.ofNat_add,src])
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 15 (addr (src a))

  have ready : Moving e m a 0 0 56 (remaining a) u56 s56 := by
    refine ⟨H56,putSelf _ _ _ _ (by decide),?_,?_,start he w,rfl⟩
    · simp (config := {decide := true}) only [s56,s52,s48,s44,putOther,putSelf,Nat.add_zero]
    · simp (config := {decide := true}) only [s56,s52,s48,s44,s40,putOther,cnt]
  have go : Runs e m a u56 s56 (loopLog e a 0 (remaining a)) := by
    cases hleft : remaining a with
    | zero => unfold remaining at hleft;omega
    | succ j =>
      rw [hleft] at ready
      exact loop he ok ha ready (by rw [Nat.zero_add,← hleft];rfl) (by omega)
  exact f36.pre (f40.pre (f44.pre (f48.pre (f52.pre go))))

def shortLog (e : Env) (a : Args) : List Event :=
  [quiet e (bodyEnd a.version+28),quiet e (bodyEnd a.version+32)]

def branchLog (e : Env) (a : Args) : List Event :=
  if a.count ≤ a.processed then writeLog e (bodyEnd a.version+24) (lengthAt a) :: shortLog e a
  else quiet e 28 :: writeLog e 32 (lengthAt a) :: moveLog e a

private theorem dispatch (he : Entry m a) (ha : admitted e m a)
    (h : Ready e a.version (if a.count ≤ a.processed then bodyEnd a.version+24 else 28) u s)
    (mem : s.mem = m) (base : s.reg 10 = addr a.state) (ptr : s.reg 5 = addr (header a))
    (processed : s.reg 6 = addr a.processed) (cnt : s.reg 7 = addr a.count) :
    Runs e m a u s (branchLog e a) := by
  have b := sizes he
  have hb : a.state ≤ header a := Nat.le_add_right ..
  have al : lengthAt a % 8 = 0 := by unfold lengthAt;omega
  have win : RAMWindow (addr (lengthAt a)) 8 := window ha (by unfold lengthAt;omega)
    (by unfold lengthAt;omega)
  have loc : s.reg 5 + (8 : BitVec 12).signExtend 64 = addr (lengthAt a) := by
    rw [ptr];exact (BitVec.ofNat_add ..).symm
  rw [branchLog]
  split
  next stop =>
    rw [ite_eq_left stop] at h
    obtain ⟨v,t,r,w⟩ := write ha h (by cases a.version <;> decide) (by cases a.version <;> decide)
      0 5 8 (lengthAt a) 0 loc rfl (countRoom he) al win (by decide) countPermit
      (by cases a.version <;> decide) (tail6 _ _ h.board)
    have w' : Write m (lengthAt a) 0 _ := Eq.mp (congrArg (fun f => Write f (lengthAt a) 0
      (store64Mem s.mem (addr (lengthAt a)) (addr 0)) ) mem) w
    exact t.pre (finish ha r (clearAll he stop w') (by cases a.version <;> decide)
      (by cases a.version <;> decide) (by cases a.version <;> decide)
      (by cases a.version <;> decide) (tail7 _ _ r.board) (tail8 _))
  next more =>
    rw [ite_eq_right more] at h
    have ok : a.processed < a.count := by omega
    have l : 116 ≤ length a.version := by cases a.version <;> decide
    have H28 := h
    let s28 := s
    obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by omega) (alu 7 7 6 .SUB)
      (by cases a.version <;> decide) (decode28 _ _ H28.board) (retireSub _ _ H28.agree H28.board _ _ _) rfl
      7 (addr (remaining a)) (by decide) (by
        change cpuPut _ 7 (s.reg 7 - s.reg 6) = _
        rw [cnt,processed,subValue ok])
      (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
    let s32 := cpuPut (cpuAdvance s28 4) 7 (addr (remaining a))

    obtain ⟨v,t,r,w⟩ := write (s := s32) ha H32 (by decide) (by omega) 7 5 8 (lengthAt a) (remaining a)
      (by unfold s32;rw [putOther _ _ _ _ _ (by decide)];exact loc)
      (putSelf _ _ _ _ (by decide)) (countRoom he) al win (by have := countFit he;unfold remaining;omega)
      countPermit (by cases a.version <;> decide) (decode32 _ _ H32.board)
    let post := store64Mem s32.mem (addr (lengthAt a)) (addr (remaining a))
    have w' : Write m (lengthAt a) (remaining a) post :=
      Eq.mp (congrArg (fun f => Write f (lengthAt a) (remaining a) post) mem) w
    exact f28.pre (t.pre (move he ok ha r w'
      ((putOther s 4 7 _ (addr (remaining a)) (by decide : (10 : Reg) ≠ 7)).trans base)
      ((putOther s 4 7 _ (addr (remaining a)) (by decide : (5 : Reg) ≠ 7)).trans ptr)
      ((putOther s 4 7 _ (addr (remaining a)) (by decide : (6 : Reg) ≠ 7)).trans processed)
      (putSelf s 4 7 (addr (remaining a)) (by decide))))


def nonzeroLog (e : Env) (a : Args) : List Event :=
  quiet e 8 :: quiet e 12 :: quiet e 16 :: readLog e 20 (lengthAt a) :: quiet e 24 :: branchLog e a

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) : List Event :=
  readLog e 0 a.request :: quiet e 4 ::
  (if a.processed = 0 then shortLog e a else nonzeroLog e a)

private theorem nonzero (he : Entry m a) (ha : admitted e m a)
    (H8 : Ready e a.version 8 u s) (mem : s.mem = m)
    (base : s.reg 10 = addr a.state) (processed : s.reg 6 = addr a.processed) :
    Runs e m a u s (nonzeroLog e a) := by
  have l : 116 ≤ length a.version := by cases a.version <;> decide
  let s8 := s
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by omega) (upper (hi a.version))
    (by cases a.version <;> decide) (decode8 _ _ H8.board) (retireUpper _ _ H8.agree H8.board _) rfl
    17 (((hi a.version) ++ 0#12).signExtend 64) (by decide) (by
      rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 17 (((hi a.version) ++ 0#12).signExtend 64)
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by omega) (addi 17 17 (lo a.version))
    (by cases a.version <;> decide) (decode12 _ _ H12.board) (retireAddi _ _ H12.agree H12.board _ _ _) rfl
    17 (addr (offset a.version)) (by decide) (by
      change cpuPut _ 17 (s12.reg 17 + _) = _
      simp (config := {decide := true}) only [s12,putSelf]
      cases a.version <;> rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 17 (addr (offset a.version))
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by omega) (alu 5 10 17 .ADD)
    (by cases a.version <;> decide) (decode16 _ _ H16.board) (retireAdd _ _ H16.agree H16.board _ _ _) rfl
    5 (addr (header a)) (by decide) (by
      change cpuPut _ 5 (s16.reg 10 + s16.reg 17) = _
      simp (config := {decide := true}) only [s16,s12,s8,putSelf,putOther,base,← BitVec.ofNat_add,header])
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 5 (addr (header a))

  have b := sizes he
  have hb : a.state ≤ header a := Nat.le_add_right ..
  have win : RAMWindow (addr (lengthAt a)) 8 := window ha (by unfold lengthAt;omega)
    (by unfold lengthAt;omega)
  have loc : s20.reg 5 + (8 : BitVec 12).signExtend 64 = addr (lengthAt a) := by
    unfold s20
    rw [putSelf _ _ _ _ (by decide)];exact (BitVec.ofNat_add ..).symm
  obtain ⟨u24,f20,H24⟩ := read (s := s20) ha H20 (by decide) (by omega) 5 (lengthAt a) 8 0 a.count
    (by change u64At s.mem (lengthAt a) = _;rw [mem,he.length]) (countRoom he)
    (by unfold lengthAt;omega) win (fun q hq => by
      apply Or.inl;unfold Within lengthAt at hq;unfold Within;omega)
    7 (by decide) 8 loc (by decide) (by cases a.version <;> decide) (decode20 _ _ H20.board)
  let s24 := cpuPut (cpuAdvance s20 4) 7 (addr a.count)
  have len : s24.reg 7 = addr a.count := putSelf _ _ _ _ (by decide)
  have arg : s24.reg 6 = addr a.processed := by
    simp (config := {decide := true}) only [s24,s20,s16,s12,s8,putOther,processed]
  have flag : (s24.reg 7).toNat ≤ (s24.reg 6).toNat ↔ a.count ≤ a.processed := by
    rw [len,arg,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (countFit he),
      Nat.mod_eq_of_lt (processedFit he)]
  have taken : s24.pc + (last a.version).signExtend 64 = pcAt e (bodyEnd a.version+24) := by
    rw [H24.pc,pcAt,BitVec.add_assoc]
    unfold pcAt
    congr 1
    cases a.version <;> decide
  let next := if a.count ≤ a.processed then bodyEnd a.version+24 else 28
  have cpu : cpuStep s24 (br 6 7 (last a.version) .BGEU) = {s24 with pc := pcAt e next} := by
    change (if decide ((s24.reg 7).toNat ≤ (s24.reg 6).toNat) then
      {s24 with pc := s24.pc + (last a.version).signExtend 64} else cpuAdvance s24 4) = _
    simp only [decide_eq_true_eq,flag,taken,next]
    split
    · rfl
    · exact congrArg (fun pc => {s24 with pc := pc}) (advanceAt (s := s24) H24.pc 4)
  obtain ⟨v,f24,H⟩ := branch (s := s24) H24 (by decide) (by omega) (br 6 7 (last a.version) .BGEU)
    (by cases a.version <;> decide) (decode24 _ _ H24.board)
    (retireBgeu _ _ H24.agree H24.board 6 7 (last a.version) (by cases a.version <;> decide)
      (H24.even (by decide) (by omega))) rfl next cpu rfl
  have base' : s24.reg 10 = addr a.state := by
    simp (config := {decide := true}) only [s24,s20,s16,s12,s8,putOther,base]
  have ptr : s24.reg 5 = addr (header a) := by
    simp (config := {decide := true}) only [s24,s20,putOther,putSelf]
  exact f8.pre (f12.pre (f16.pre (f20.pre (f24.pre (dispatch he ha H mem base' ptr arg len)))))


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
  have arg1 : s0.reg 11 = addr a.request := h.argRegs 1 (by simp [argsList])

  have l : 116 ≤ length a.version := by cases a.version <;> decide
  obtain ⟨u4,f0,H4⟩ := read (s := s0) ha H0 (by decide) (by omega) 11 a.request 8 0 a.processed
    (by rw [mem];exact he.input) he.requestFit he.requestAligned ha.2.2.2 (fun _ hq => .inr hq)
    6 (by decide) 0 (by rw [arg1];exact BitVec.add_zero _) (by decide) (by cases a.version <;> decide)
    (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 6 (addr a.processed)
  have arg : s4.reg 6 = addr a.processed := putSelf _ _ _ _ (by decide)
  have flag : s4.reg 6 = s4.reg 0 ↔ a.processed = 0 := by
    rw [arg]
    change addr a.processed = 0 ↔ _
    constructor
    · intro eq
      have hnat := congrArg BitVec.toNat eq
      change a.processed % 2^64 = 0 at hnat
      rwa [Nat.mod_eq_of_lt (processedFit he)] at hnat
    · intro eq;rw [eq];rfl
  have taken : s4.pc + (turn a.version).signExtend 64 = pcAt e (bodyEnd a.version+28) := by
    rw [H4.pc,pcAt,BitVec.add_assoc]
    unfold pcAt
    congr 1
    cases a.version <;> decide
  let next := if a.processed = 0 then bodyEnd a.version+28 else 8
  have cpu : cpuStep s4 (br 6 0 (turn a.version) .BEQ) = {s4 with pc := pcAt e next} := by
    change (if decide (s4.reg 6 = s4.reg 0) then
      {s4 with pc := s4.pc + (turn a.version).signExtend 64} else cpuAdvance s4 4) = _
    simp only [decide_eq_true_eq,flag,taken,next]
    split
    · rfl
    · exact congrArg (fun pc => {s4 with pc := pc}) (advanceAt (s := s4) H4.pc 4)
  obtain ⟨v,f4,H⟩ := branch (s := s4) H4 (by decide) (by omega) (br 6 0 (turn a.version) .BEQ)
    (by cases a.version <;> decide) (decode4 _ _ H4.board)
    (retireBeq _ _ H4.agree H4.board 6 0 (turn a.version) (by cases a.version <;> decide)
      (H4.even (by decide) (by omega))) rfl next cpu rfl
  have run : Runs e m a m0 s0 (footprint e m a) := by
    rw [footprint]
    apply f0.pre
    apply f4.pre
    let t := {s4 with pc := pcAt e next}
    have ht : Ready e a.version next v t := H
    unfold next at ht
    split
    next zero =>
      rw [ite_eq_left zero] at ht
      have post : Post m a 0 t.mem := by change Post m a 0 s0.mem;rw [mem];exact keepAll he zero
      exact finish ha ht post (by cases a.version <;> decide) (by cases a.version <;> decide)
        (by cases a.version <;> decide) (by cases a.version <;> decide) (tail7 _ _ ht.board) (tail8 _)
    next nz =>
      rw [ite_eq_right nz] at ht
      exact nonzero he ha ht mem ((putOther s0 4 6 10 (addr a.processed) (by decide)).trans arg0) arg
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.WithdrawalQueue
