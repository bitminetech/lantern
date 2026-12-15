import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.ConcatWithdrawals.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.ConcatWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ConcatWithdrawals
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 17 ∧ r ≠ 16 ∧ r ≠ 12 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ length p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 17 ∨ dst  = 16 ∨ dst = 12 ∨ dst = 30 ∨ dst = 31)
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
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 17 ∨ rd  = 16 ∨ rd = 12 ∨ rd = 30 ∨ rd = 31)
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

private theorem inputWindow (ha : admitted e m a) (side : Bool) :
    RAMWindow (addr (input a side)) (size a side) := by
  cases side
  · exact ha.2.2.2.1
  · exact ha.2.2.2.2

abbrev entryPC (side : Bool) : Nat := if side then 120 else 44
abbrev bumpPC (side : Bool) := entryPC side+48

private structure Moving (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (side : Bool) (z i k left : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a.preset k u s
  base : s.reg 15 = addr (src a side+z)
  out : s.reg 14 = addr (dst a side+z)
  counter : s.reg 7 = addr left
  copied : Copied m a s.mem side (z + i)
  aligned : z % 8 = 0

private theorem pair (he : Entry m a) {side : Bool} (ha : admitted e m a)
    {z i left : Nat} (h : Moving e m a side z i k left u s) (le : z + i+8 ≤ span a side)
    (al : i%8 = 0) (even : k%2 = 0) (lim : k+8 ≤ length a.preset)
    (imm : BitVec 12) (ext : imm.signExtend 64 = addr i)
    (wide : isRVC (half a.preset k) = false)
    (op : Dec32 a.preset u k (readAt 6 15 imm))
    (wide' : isRVC (half a.preset (k+4)) = false)
    (op' : ∀ v, ScalarBoard v → Dec32 a.preset v (k+4) (publish 6 14 imm)) :
    ∃ v t, Moving e m a side z (i+8) (k+8) left v t ∧ ∀ l, Runs e m a v t l →
      Runs e m a u s (readLog e k (src a side+(z + i)) :: writeLog e (k+4) (dst a side+(z + i)) :: l) := by
  have hs := inputs he side
  have hf := hs.fits
  unfold Fits at hf
  have cap := hs.extent
  have aligned := hs.aligned
  have hd := bounds he
  have hb := outs he side
  have az := h.aligned
  have hsrc : input a side+24+span a side ≤ input a side+size a side := by unfold span;omega
  let p := src a side+(z + i)
  let b := dst a side+(z + i)
  let val := u64At m p
  have ptr : s.reg 15 + imm.signExtend 64 = addr p := by
    rw [h.base,ext,← BitVec.ofNat_add,Nat.add_assoc]
  obtain ⟨v,f,hv⟩ := read ha h.ready even (by omega) 15 p 8 0 val (dataWord he h.copied le)
    (by unfold Fits p src;omega) (by unfold p src;omega) (window (inputWindow ha side) (by unfold p src;omega) (by unfold p src;omega))
    (fun q hq => by apply readable a side;unfold Within at *;unfold p src at hq;omega) 6 (by decide) imm ptr
    (by decide) wide op
  let t := cpuPut (cpuAdvance s 4) 6 (addr val)
  have out : t.reg 14 + imm.signExtend 64 = addr b := by
    unfold t
    rw [putOther _ _ _ _ _ (by decide),h.out,ext,← BitVec.ofNat_add,Nat.add_assoc]
  obtain ⟨w,g,hw,store⟩ := write ha hv (by omega) lim 6 14 imm b val out
    (putSelf s 4 6 _ (by decide)) (by unfold Fits b;omega) (by unfold b;omega)
    (window ha.2.2.1 (by unfold b;omega) (by unfold b;omega))
    (GetBalanceAfterWithdrawals.u64At_lt _ _) (allow he le) wide' (op' v hv.board)
  refine ⟨w,_,⟨hw,?_,?_,?_,extend he h.copied le store,az⟩,fun _ rest => f.pre (g.pre rest)⟩
  · exact (putOther s 4 6 15 (addr val) (by decide)).trans h.base
  · exact (putOther s 4 6 14 (addr val) (by decide)).trans h.out
  · exact (putOther s 4 6 7 (addr val) (by decide)).trans h.counter




def rowLog (e : Env) (a : Args) (side : Bool) (z : Nat) (l : List Event) :=
  readLog e (entryPC side+0) (src a side+(z+0)) ::
  writeLog e (entryPC side+4) (dst a side+(z+0)) ::
  readLog e (entryPC side+8) (src a side+(z+8)) ::
  writeLog e (entryPC side+12) (dst a side+(z+8)) ::
  readLog e (entryPC side+16) (src a side+(z+16)) ::
  writeLog e (entryPC side+20) (dst a side+(z+16)) ::
  readLog e (entryPC side+24) (src a side+(z+24)) ::
  writeLog e (entryPC side+28) (dst a side+(z+24)) ::
  readLog e (entryPC side+32) (src a side+(z+32)) ::
  writeLog e (entryPC side+36) (dst a side+(z+32)) ::
  readLog e (entryPC side+40) (src a side+(z+40)) ::
  writeLog e (entryPC side+44) (dst a side+(z+40)) ::
  l

def loopLog (e : Env) (a : Args) (side : Bool) (tail : List Event) : Nat → Nat → List Event
  | _, 0 => tail
  | z, left+1 => rowLog e a side z (quiet e (bumpPC side) :: quiet e (bumpPC side+4) ::
      quiet e (bumpPC side+8) :: quiet e (bumpPC side+12) :: loopLog e a side tail (z+48) left)

private theorem row (he : Entry m a) {side : Bool} (ha : admitted e m a)
    {z left : Nat} (h0 : Moving e m a side z 0 (entryPC side) left u s) (le : z+48 ≤ span a side) :
    ∃ v t, Moving e m a side z (48) (bumpPC side) left v t ∧ ∀ l, Runs e m a v t l →
      Runs e m a u s (rowLog e a side z l) := by
  cases side
  ·
    obtain ⟨u1,s1,h1,t0⟩ := pair he ha h0 (by omega) (by decide) (by decide)
      (by unfold length;decide) 0 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode44 _ _ h0.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode48 _)
    obtain ⟨u2,s2,h2,t1⟩ := pair he ha h1 (by omega) (by decide) (by decide)
      (by unfold length;decide) 8 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode52 _ _ h1.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode56 _)
    obtain ⟨u3,s3,h3,t2⟩ := pair he ha h2 (by omega) (by decide) (by decide)
      (by unfold length;decide) 16 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode60 _ _ h2.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode64 _)
    obtain ⟨u4,s4,h4,t3⟩ := pair he ha h3 (by omega) (by decide) (by decide)
      (by unfold length;decide) 24 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode68 _ _ h3.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode72 _)
    obtain ⟨u5,s5,h5,t4⟩ := pair he ha h4 (by omega) (by decide) (by decide)
      (by unfold length;decide) 32 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode76 _ _ h4.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode80 _)
    obtain ⟨u6,s6,h6,t5⟩ := pair he ha h5 (by omega) (by decide) (by decide)
      (by unfold length;decide) 40 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode84 _ _ h5.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode88 _)
    exact ⟨_,_,h6,fun _ run => t0 _ (t1 _ (t2 _ (t3 _ (t4 _ (t5 _ run)))))⟩
  ·
    obtain ⟨u1,s1,h1,t0⟩ := pair he ha h0 (by omega) (by decide) (by decide)
      (by unfold length;decide) 0 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode120 _ _ h0.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode124 _)
    obtain ⟨u2,s2,h2,t1⟩ := pair he ha h1 (by omega) (by decide) (by decide)
      (by unfold length;decide) 8 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode128 _ _ h1.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode132 _)
    obtain ⟨u3,s3,h3,t2⟩ := pair he ha h2 (by omega) (by decide) (by decide)
      (by unfold length;decide) 16 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode136 _ _ h2.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode140 _)
    obtain ⟨u4,s4,h4,t3⟩ := pair he ha h3 (by omega) (by decide) (by decide)
      (by unfold length;decide) 24 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode144 _ _ h3.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode148 _)
    obtain ⟨u5,s5,h5,t4⟩ := pair he ha h4 (by omega) (by decide) (by decide)
      (by unfold length;decide) 32 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode152 _ _ h4.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode156 _)
    obtain ⟨u6,s6,h6,t5⟩ := pair he ha h5 (by omega) (by decide) (by decide)
      (by unfold length;decide) 40 (by decide) (by generalize a.preset = v;cases v <;> decide)
      (decode160 _ _ h5.ready.board) (by generalize a.preset = v;cases v <;> decide) (decode164 _)
    exact ⟨_,_,h6,fun _ run => t0 _ (t1 _ (t2 _ (t3 _ (t4 _ (t5 _ run)))))⟩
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

private theorem bump (he : Entry m a) {side : Bool} (_ha : admitted e m a)
    {z left : Nat} (h : Moving e m a side z (48) (bumpPC side) (left+1) u s)
    (tail : List Event)
    (done : ∀ {v t}, Moving e m a side (span a side) 0 (bumpPC side+16) 0 v t →
      Runs e m a v t tail)
    (le : z + 48 + 48 * left = span a side)
    (ih : ∀ i, left = i+1 → ∀ {v t}, Moving e m a side (z+48) 0 (entryPC side) (i+1) v t →
      Runs e m a v t (loopLog e a side tail (z+48) (i+1))) :
    Runs e m a u s (quiet e (bumpPC side) :: quiet e (bumpPC side+4) ::
      quiet e (bumpPC side+8) :: quiet e (bumpPC side+12) :: loopLog e a side tail (z+48) left) := by
  let k := bumpPC side
  have H0 := h.ready

  have size : (48 : BitVec 12).signExtend 64 = addr 48 := by decide
  have even : bumpPC side % 2 = 0 := by cases side <;> decide
  have lim : bumpPC side + 16 ≤ length a.preset := by unfold length;cases side <;> decide
  let s1 := cpuPut (cpuAdvance s 4) 15 (addr (src a side+(z+48)))
  obtain ⟨u1,f0,H1⟩ := setReg (s := s) H0 (by omega) (by omega) (addi 15 15 (48))
    (by cases side <;> cases a.preset <;> decide) (by cases side;exact decode92 _ _ H0.board;exact decode168 _ _ H0.board)
    (retireAddi _ _ H0.agree H0.board _ _ _) rfl 15 (addr (src a side+(z+48))) (by decide) (by
      change cpuPut (cpuAdvance s 4) 15 (s.reg 15 + ((48) : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [putOther,h.base,size,← BitVec.ofNat_add,Nat.add_assoc])
    (ev := quiet e (k+0)) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s2 := cpuPut (cpuAdvance s1 4) 14 (addr (dst a side+(z+48)))
  obtain ⟨u2,f1,H2⟩ := setReg (s := s1) H1 (by omega) (by omega) (addi 14 14 (48))
    (by cases side <;> cases a.preset <;> decide) (by cases side;exact decode96 _ _ H1.board;exact decode172 _ _ H1.board)
    (retireAddi _ _ H1.agree H1.board _ _ _) rfl 14 (addr (dst a side+(z+48))) (by decide) (by
      change cpuPut (cpuAdvance s1 4) 14 (s1.reg 14 + ((48) : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [s1,putOther,h.out,size,← BitVec.ofNat_add,Nat.add_assoc])
    (ev := quiet e (k+4)) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  let s3 := cpuPut (cpuAdvance s2 4) 7 (addr left)
  obtain ⟨u3,f2,H3⟩ := setReg (s := s2) H2 (by omega) (by omega) (addi 7 7 (4095))
    (by cases side <;> cases a.preset <;> decide) (by cases side;exact decode100 _ _ H2.board;exact decode176 _ _ H2.board)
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
      have := bounds he
      unfold span count at le
      unfold total at *
      split at le <;> omega
  have taken : s3.pc + (8132 : BitVec 13).signExtend 64 = pcAt e (entryPC side) := by
    rw [H3.pc,pcAt,BitVec.add_assoc]
    unfold pcAt
    apply congrArg (fun x => e.base+x)
    cases side <;> decide
  let next := if left ≠ 0 then entryPC side else bumpPC side+16
  have cpu : cpuStep s3 (br 7 0 8132 .BNE) = {s3 with pc := pcAt e next} := by
    change (if decide (s3.reg 7 ≠ s3.reg 0) then {s3 with pc := s3.pc + (8132 : BitVec 13).signExtend 64}
      else cpuAdvance s3 4) = _
    simp only [decide_eq_true_eq,nz,taken,next]
    split
    · rfl
    · exact congrArg (fun pc => {s3 with pc := pc}) (advanceAt (s := s3) H3.pc 4)
  obtain ⟨v,f3,H4⟩ := branch (s := s3) H3 (by omega) (by omega) (br 7 0 8132 .BNE)
    (by cases side <;> cases a.preset <;> decide) (by cases side;exact decode104 _ _ H3.board;exact decode180 _ _ H3.board)
    (retireBne _ _ H3.agree H3.board 7 0 8132 (by cases a.preset <;> decide)
      (H3.even (by omega) (by omega))) rfl next cpu rfl
  apply f0.pre
  apply f1.pre
  apply f2.pre
  apply f3.pre
  let t := {s3 with pc := pcAt e next}
  have ht : Ready e a.preset next v t := H4

  have base : s3.reg 15 = addr (src a side+(z+48)) := by
    simp (config := {decide := true}) only [s3,s2,s1,putSelf,putOther]
  have out : s3.reg 14 = addr (dst a side+(z+48)) := by
    simp (config := {decide := true}) only [s3,s2,putSelf,putOther]
  have aligned : (z+48)%8 = 0 := by have := h.aligned;omega
  cases left with
  | zero =>
    apply done (t := t) (v := v)
    rw [show span a side = z+48 by omega]
    exact ⟨ht,base,out,cnt,h.copied,aligned⟩
  | succ j =>
    exact ih j rfl (v := v) (t := t) ⟨ht,base,out,cnt,h.copied,aligned⟩

private theorem loop (he : Entry m a) {side : Bool} (ha : admitted e m a)
    {z left : Nat} (h : Moving e m a side z 0 (entryPC side) (left+1) u s)
    (le : z+48*(left+1) = span a side) (tail : List Event)
    (done : ∀ {v t}, Moving e m a side (span a side) 0 (bumpPC side+16) 0 v t →
      Runs e m a v t tail) :
    Runs e m a u s (loopLog e a side tail z (left+1)) := by
  induction left generalizing u s z with
  | _ =>
    rw [Nat.mul_succ] at le
    obtain ⟨v,t,hv,f⟩ := row he ha h (by omega)
    rw [loopLog]
    apply f
    apply bump he ha hv tail done (by omega)
    first
    | exact fun _ h => (Nat.succ_ne_zero _ h.symm).elim
    | rename_i i ih
      intro j eq b c hc
      cases eq
      exact ih hc (by omega)


private theorem guard (he : Entry m a) (ha : admitted e m a) (side : Bool)
    (h : Moving e m a side 0 0 (entryPC side-4) (count a side) u s)
    (tail : List Event)
    (done : ∀ {v t}, Moving e m a side (span a side) 0 (bumpPC side+16) 0 v t →
      Runs e m a v t tail) :
    Runs e m a u s (quiet e (entryPC side-4) :: loopLog e a side tail 0 (count a side)) := by
  have H4 := h.ready
  have even : (entryPC side-4)%2 = 0 := by cases side <;> decide
  have lim : entryPC side-4+4 ≤ length a.preset := by unfold length;cases side <;> decide
  have flag : s.reg 7 = s.reg 0 ↔ count a side = 0 := by
    rw [h.counter]
    change addr (count a side) = 0 ↔ _
    constructor
    · intro eq
      have hnat := congrArg BitVec.toNat eq
      change count a side % 2^64 = 0 at hnat
      have := bounds he
      unfold total at *
      unfold count at *
      split at hnat <;> split <;> first | omega | contradiction
    · intro eq;rw [eq];rfl
  have taken : s.pc + (68 : BitVec 13).signExtend 64 = pcAt e (bumpPC side+16) := by
    rw [H4.pc,pcAt,BitVec.add_assoc]
    unfold pcAt
    apply congrArg (fun x => e.base+x)
    cases side <;> decide
  let next := if count a side = 0 then bumpPC side+16 else entryPC side
  have cpu : cpuStep s (br 7 0 68 .BEQ) = {s with pc := pcAt e next} := by
    change (if decide (s.reg 7 = s.reg 0) then
      {s with pc := s.pc + (68 : BitVec 13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,flag,taken,next]
    split
    · rfl
    · have eq := advanceAt (s := s) H4.pc 4
      rw [show entryPC side-4+4 = entryPC side by cases side <;> decide] at eq
      exact congrArg (fun pc => {s with pc := pc}) eq
  obtain ⟨v,f,H⟩ := branch (s := s) H4 even lim (br 7 0 68 .BEQ)
    (by cases side <;> cases a.preset <;> decide) (by cases side;exact decode40 _ _ H4.board;exact decode116 _ _ H4.board)
    (retireBeq _ _ H4.agree H4.board 7 0 68 (by decide)
      (H4.even even lim)) rfl next cpu rfl
  apply f.pre
  let t := {s with pc := pcAt e next}
  have ht : Ready e a.preset next v t := H
  unfold next at ht
  cases eq : count a side with
  | zero =>
    rw [ite_eq_left eq] at ht
    apply done (v := v) (t := t)
    rw [show span a side = 0 by simp [span,eq]]
    exact ⟨ht,h.base,h.out,h.counter.trans (congrArg addr eq),h.copied,h.aligned⟩
  | succ i =>
    rw [ite_eq_right (by omega : count a side ≠ 0)] at ht
    exact loop he ha (side := side) (u := v) (s := t) (z := 0) (left := i)
      ⟨ht,h.base,h.out,h.counter.trans (congrArg addr eq),h.copied,h.aligned⟩
      (by rw [Nat.zero_add,← eq];rfl) tail done


private theorem storeReg (s : CPU) (r : Reg) (m : Memory) :
    ({ cpuAdvance s 4 with mem := m } : CPU).reg r = s.reg r := rfl

def secondLog (e : Env) (a : Args) :=
  readLog e 108 (a.extra+16) :: quiet e 112 :: quiet e 116 ::
  loopLog e a true [quiet e 184,quiet e 188] 0 a.second

private theorem second (he : Entry m a) (ha : admitted e m a)
    (h : Moving e m a false (span a false) 0 108 0 u s) :
    Runs e m a u s (secondLog e a) := by
  have H108 := h.ready
  have extra : s.reg 11 = addr a.extra := (H108.unchanged 11 (by decide)).trans
    (ha.2.1.argRegs 1 (by simp [argsList]))
  have al := he.extra.aligned
  have len := he.extra.extent
  obtain ⟨u112,f108,H112⟩ := read ha H108 (by decide) (by unfold length;decide)
    11 a.extra a.extraBytes 16 a.second (countAgain he h.copied)
    he.extra.fits (by omega) ha.2.2.2.2 (fun _ hq => .inr hq) 7 (by omega) 16
    (by rw [extra];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide)
    (by cases a.preset <;> decide) (decode108 _ _ H108.board)
  let s112 := cpuPut (cpuAdvance s 4) 7 (addr a.second)
  obtain ⟨u116,f112,H116⟩ := setReg (s := s112) H112 (by decide) (by unfold length;decide) (addi 15 11 24)
    (by cases a.preset <;> decide) (decode112 _ _ H112.board) (retireAddi _ _ H112.agree H112.board _ _ _)
    rfl 15 (addr (a.extra+24)) (by decide) (by
      change cpuPut _ 15 (s112.reg 11 + (24 : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [s112,putOther,extra,BitVec.ofNat_add];rfl)
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 15 (addr (a.extra+24))
  have ready : Moving e m a true 0 0 116 a.second u116 s116 := by
    refine ⟨H116,putSelf _ _ _ _ (by decide),?_,?_,switch h.copied,rfl⟩
    · simp (config := {decide := true}) only [s116,s112,putOther,h.out];rfl
    · simp (config := {decide := true}) only [s116,s112,putOther,putSelf]
  apply f108.pre
  apply f112.pre
  apply guard he ha true ready [quiet e 184,quiet e 188]
  intro v t ht
  exact finish ha ht.ready (after he ht.copied) (by decide) (by unfold length;decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (decode184 _ _ ht.ready.board) (decode188 _)

def footprint (e : Env) (_m : Memory) (a : Args) : List Event :=
  quiet e 0 :: writeLog e 4 a.out :: quiet e 8 :: writeLog e 12 (a.out+8) ::
  readLog e 16 (a.prior+16) :: readLog e 20 (a.extra+16) :: quiet e 24 :: writeLog e 28 (a.out+16) ::
  quiet e 32 :: quiet e 36 :: quiet e 40 :: loopLog e a false (secondLog e a) 0 a.first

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
  have arg0 : s0.reg 10 = addr a.prior := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.extra := h.argRegs 1 (by simp [argsList])

  have arg2 : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  have al := he.aligned
  have bd := bounds he
  have cap : 24 ≤ used a := Nat.le_add_right ..
  obtain ⟨u4,f0,H4⟩ := setReg (s := s0) H0 (by decide) (by unfold length;decide) (addi 5 0 (BitVec.ofNat 12 (room a.preset)))
    (by cases a.preset <;> decide) (decode0 _ _ H0.board) (retireAddi _ _ H0.agree H0.board _ _ _)
    rfl 5 (addr (room a.preset)) (by decide) (by
      change cpuPut _ 5 (0#64 + (BitVec.ofNat 12 (room a.preset)).signExtend 64) = _
      generalize a.preset = p;cases p <;> rfl)
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr (room a.preset))
  obtain ⟨u8,f4,H8,w8⟩ := write (s := s4) ha H4 (by decide) (by unfold length;decide)
    5 12 0 (a.out+0) (room a.preset)
    (by rw [show (0 : BitVec 12).signExtend 64 = addr 0 from rfl];simp (config := {decide := true}) only [s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add]) (by simp (config := {decide := true}) only [s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add])
    (by unfold Fits;omega) (by omega) (window ha.2.2.1 (by omega) (by omega)) (by omega)
    (allowHeader a (by decide : 0+8 ≤ 24)) (by cases a.preset <;> decide) (decode4 _ _ H4.board)
  let s8 := { cpuAdvance s4 4 with mem := store64Mem s4.mem (addr (a.out+0)) (addr (room a.preset)) }
  have x : Write m a.out (room a.preset) s8.mem := by rw [← mem];exact w8
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold length;decide) (addi 5 0 24)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board) (retireAddi _ _ H8.agree H8.board _ _ _)
    rfl 5 (addr 24) (by decide) (by
      rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 5 (addr 24)
  obtain ⟨u16,f12,H16,w16⟩ := write (s := s12) ha H12 (by decide) (by unfold length;decide)
    5 12 8 (a.out+8) 24
    (by rw [show (8 : BitVec 12).signExtend 64 = addr 8 from rfl];simp (config := {decide := true}) only [s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add]) (by simp (config := {decide := true}) only [s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add])
    (by unfold Fits;omega) (by omega) (window ha.2.2.1 (by omega) (by omega)) (by omega)
    (allowHeader a (by decide : 8+8 ≤ 24)) (by cases a.preset <;> decide) (decode12 _ _ H12.board)
  let s16 := { cpuAdvance s12 4 with mem := store64Mem s12.mem (addr (a.out+8)) (addr 24) }
  obtain ⟨u20,f16,H20⟩ := read (s := s16) ha H16 (by decide) (by unfold length;decide)
    10 a.prior a.priorBytes 16 a.first (countAfter he x w16 false)
    he.prior.fits (by have := he.prior.aligned;omega) (inputWindow ha false) (readable a false) 7
    (by have := he.prior.extent;omega) 16
    (by rw [show (16 : BitVec 12).signExtend 64 = addr 16 from rfl];simp (config := {decide := true}) only [s16,s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add]) (by decide)
    (by cases a.preset <;> decide) (decode16 _ _ H16.board)
  let s20 := cpuPut (cpuAdvance s16 4) 7 (addr a.first)
  obtain ⟨u24,f20,H24⟩ := read (s := s20) ha H20 (by decide) (by unfold length;decide)
    11 a.extra a.extraBytes 16 a.second (countAfter he x w16 true)
    he.extra.fits (by have := he.extra.aligned;omega) (inputWindow ha true) (readable a true) 6
    (by have := he.extra.extent;omega) 16
    (by rw [show (16 : BitVec 12).signExtend 64 = addr 16 from rfl];simp (config := {decide := true}) only [s20,s16,s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add]) (by decide)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board)
  let s24 := cpuPut (cpuAdvance s20 4) 6 (addr a.second)
  obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold length;decide) (alu 5 7 6 .ADD)
    (by cases a.preset <;> decide) (decode24 _ _ H24.board) (retireAdd _ _ H24.agree H24.board _ _ _)
    rfl 5 (addr (total a)) (by decide) (by
      change cpuPut _ 5 (s24.reg 7 + s24.reg 6) = _
      simp (config := {decide := true}) only [s24,s20,s16,s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 5 (addr (total a))
  obtain ⟨u32,f28,H32,w32⟩ := write (s := s28) ha H28 (by decide) (by unfold length;decide)
    5 12 16 (a.out+16) (total a)
    (by rw [show (16 : BitVec 12).signExtend 64 = addr 16 from rfl];simp (config := {decide := true}) only [s28,s24,s20,s16,s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add]) (by simp (config := {decide := true}) only [s28,s24,s20,s16,s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add])
    (by unfold Fits;omega) (by omega) (window ha.2.2.1 (by omega) (by omega)) (by omega)
    (allowHeader a (by decide : 16+8 ≤ 24)) (by cases a.preset <;> decide) (decode28 _ _ H28.board)
  let s32 := { cpuAdvance s28 4 with mem := store64Mem s28.mem (addr (a.out+16)) (addr (total a)) }
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold length;decide) (addi 14 12 24)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireAddi _ _ H32.agree H32.board _ _ _)
    rfl 14 (addr (a.out+24)) (by decide) (by
      change cpuPut _ 14 (s32.reg 12 + (24 : BitVec 12).signExtend 64) = _
      rw [show (24 : BitVec 12).signExtend 64 = addr 24 from rfl]
      simp (config := {decide := true}) only [s32,s28,s24,s20,s16,s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 14 (addr (a.out+24))
  obtain ⟨u40,f36,H40⟩ := setReg (s := s36) H36 (by decide) (by unfold length;decide) (addi 15 10 24)
    (by cases a.preset <;> decide) (decode36 _ _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _)
    rfl 15 (addr (a.prior+24)) (by decide) (by
      change cpuPut _ 15 (s36.reg 10 + (24 : BitVec 12).signExtend 64) = _
      rw [show (24 : BitVec 12).signExtend 64 = addr 24 from rfl]
      simp (config := {decide := true}) only [s36,s32,s28,s24,s20,s16,s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 15 (addr (a.prior+24))

  have ready : Moving e m a false 0 0 40 a.first u40 s40 := by
    refine ⟨H40,?_,?_,?_,start he x w16 w32,rfl⟩
    · simp (config := {decide := true}) only [s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add] <;> rfl
    · simp (config := {decide := true}) only [s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add] <;> rfl
    · simp (config := {decide := true}) only [s40,s36,s32,s28,s24,s20,s16,s12,s8,s4,storeReg,putOther,putSelf,arg0,arg1,arg2,← BitVec.ofNat_add] <;> rfl

  have run : Runs e m a m0 s0 (footprint e m a) := by
    rw [footprint]
    apply f0.pre
    apply f4.pre
    apply f8.pre
    apply f12.pre
    apply f16.pre
    apply f20.pre
    apply f24.pre
    apply f28.pre
    apply f32.pre
    apply f36.pre
    exact guard he ha false ready (secondLog e a) (fun ht => second he ha ht)
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.ConcatWithdrawals
