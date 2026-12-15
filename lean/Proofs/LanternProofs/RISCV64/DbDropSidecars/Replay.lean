import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.DbDropSidecars.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.DbDropSidecars

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbDropSidecars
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


private structure Moving (e : Env) (m : Memory) (a : Args)
    (n i k left : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a.preset k u s
  ptr : s.reg 14 = addr (row a n)
  counter : s.reg 7 = addr left
  cleared : Clear m a s.mem n i

private theorem store (he : Entry m a) (ha : admitted e m a)
    {n i left : Nat} (h : Moving e m a n i k left u s) (hi : n < count a)
    (hd : i+8 ≤ 48) (al : i%8 = 0) (even : k%2 = 0) (lim : k+4 ≤ length a.preset)
    (imm : BitVec 12) (ext : imm.signExtend 64 = addr (40 + i))
    (wide : isRVC (half a.preset k) = false)
    (op : Dec32 a.preset u k (publish 0 14 imm)) :
    ∃ v t, Moving e m a n (i+8) (k+4) left v t ∧ ∀ l, Runs e m a v t l →
      Runs e m a u s (writeLog e k (field a n + i) :: l) := by
  have := layout he hi
  have := bounds he
  have ptr : s.reg 14 + imm.signExtend 64 = addr (field a n + i) := by
    rw [h.ptr,ext,← BitVec.ofNat_add,field,Nat.add_assoc]
  obtain ⟨v,f,hv,w⟩ := write ha h.ready even lim 0 14 imm (field a n + i) 0 ptr rfl
    (by unfold Fits;omega) (by omega) (window ha.2.2.1 (by omega) (by omega))
    (by decide) (allow hi hd) wide op
  exact ⟨v,_,⟨hv,h.ptr,h.counter,extend h.cleared hi hd w⟩,fun _ rest => f.pre rest⟩

def rowLog (e : Env) (a : Args) (n : Nat) (l : List Event) :=
  writeLog e 36 (field a n+0) ::
  writeLog e 40 (field a n+8) ::
  writeLog e 44 (field a n+16) ::
  writeLog e 48 (field a n+24) ::
  writeLog e 52 (field a n+32) ::
  writeLog e 56 (field a n+40) ::
  quiet e 60 :: quiet e 64 :: quiet e 68 :: l

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 72,quiet e 76]
  | n,left+1 => rowLog e a n (loopLog e a (n+1) left)

private theorem bump (he : Entry m a) (ha : admitted e m a)
    {n left : Nat} (h : Moving e m a n 48 60 (left+1) u s) (le : n+(left+1) = count a)
    (ih : ∀ i, left = i+1 → ∀ {v t}, Moving e m a (n+1) 0 36 (i+1) v t →
      Runs e m a v t (loopLog e a (n+1) (i+1))) :
    Runs e m a u s (quiet e 60 :: quiet e 64 :: quiet e 68 :: loopLog e a (n+1) left) := by
  have H1 := h.ready
  obtain ⟨u2,f1,H2⟩ := setReg (s := s) H1 (by decide) (by unfold length;decide) (addi 14 14 104)
    (by cases a.preset <;> decide) (decode60 _ _ H1.board)
    (retireAddi _ _ H1.agree H1.board _ _ _) rfl 14 (addr (row a (n+1))) (by decide) (by
      change cpuPut _ 14 (s.reg 14 + (104 : BitVec 12).signExtend 64) = _
      rw [h.ptr,show (104 : BitVec 12).signExtend 64 = addr 104 from rfl,← BitVec.ofNat_add]
      simp only [row,Nat.mul_succ,Nat.add_assoc])
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  let s2 := cpuPut (cpuAdvance s 4) 14 (addr (row a (n+1)))
  let s3 := cpuPut (cpuAdvance s2 4) 7 (addr left)
  obtain ⟨u3,f2,H3⟩ := setReg (s := s2) H2 (by decide) (by unfold length;decide) (addi 7 7 (4095))
    (by cases a.preset <;> decide) (decode64 _ _ H2.board)
    (retireAddi _ _ H2.agree H2.board _ _ _) rfl 7 (addr left) (by decide) (by
      change cpuPut (cpuAdvance s2 4) 7 (s2.reg 7 + ((4095) : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [s2,putOther,h.counter]
      have hh : addr (left+1) + (4095 : BitVec 12).signExtend 64 = addr left := by
        unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
      rw [hh])
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)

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
      omega
  have taken : s3.pc + (8160 : BitVec 13).signExtend 64 = pcAt e (36) := by
    rw [H3.pc,pcAt,BitVec.add_assoc]
    unfold pcAt
    apply congrArg (fun x => e.base+x)
    decide
  let next := if left ≠ 0 then 36 else 72
  have cpu : cpuStep s3 (br 7 0 8160 .BNE) = {s3 with pc := pcAt e next} := by
    change (if decide (s3.reg 7 ≠ s3.reg 0) then {s3 with pc := s3.pc + (8160 : BitVec 13).signExtend 64}
      else cpuAdvance s3 4) = _
    simp only [decide_eq_true_eq,nz,taken,next]
    split
    · rfl
    · exact congrArg (fun pc => {s3 with pc := pc}) (advanceAt (s := s3) H3.pc 4)
  obtain ⟨v,f3,H4⟩ := branch (s := s3) H3 (by decide) (by unfold length;decide) (br 7 0 8160 .BNE)
    (by cases a.preset <;> decide) (decode68 _ _ H3.board)
    (retireBne _ _ H3.agree H3.board 7 0 8160 (by cases a.preset <;> decide)
      (H3.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  apply f1.pre
  apply f2.pre
  apply f3.pre
  let t := {s3 with pc := pcAt e next}
  have ht : Ready e a.preset next v t := H4

  have hc := advance h.cleared
  cases left with
  | zero =>
    rw [show n+1 = count a by omega] at hc
    change Ready e a.preset 72 v t at ht
    exact finish ha ht (after he hc) (by decide) (by unfold length;decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode72 _ _ ht.board) (decode76 _)
  | succ j =>
    apply ih j rfl
    refine ⟨ht,?_,cnt,hc⟩
    change s3.reg 14 = _
    simp (config := {decide := true}) only [s3,s2,putSelf,putOther]

private theorem loop (he : Entry m a) (ha : admitted e m a) {n left : Nat}
    (h0 : Moving e m a n 0 36 (left+1) u s) (le : n+(left+1) = count a) :
    Runs e m a u s (loopLog e a n (left+1)) := by
  induction left generalizing s u n with
  | _ =>
    rw [loopLog]
    have hi : n < count a := by omega
    obtain ⟨u1,s1,h1,t0⟩ := store he ha h0 hi (by decide) (by decide) (by decide)
      (by unfold length;decide) 40 (by decide) (by cases a.preset <;> decide) (decode36 _ _ h0.ready.board)
    apply t0
    obtain ⟨u2,s2,h2,t1⟩ := store he ha h1 hi (by decide) (by decide) (by decide)
      (by unfold length;decide) 48 (by decide) (by cases a.preset <;> decide) (decode40 _ _ h1.ready.board)
    apply t1
    obtain ⟨u3,s3,h3,t2⟩ := store he ha h2 hi (by decide) (by decide) (by decide)
      (by unfold length;decide) 56 (by decide) (by cases a.preset <;> decide) (decode44 _ _ h2.ready.board)
    apply t2
    obtain ⟨u4,s4,h4,t3⟩ := store he ha h3 hi (by decide) (by decide) (by decide)
      (by unfold length;decide) 64 (by decide) (by cases a.preset <;> decide) (decode48 _ _ h3.ready.board)
    apply t3
    obtain ⟨u5,s5,h5,t4⟩ := store he ha h4 hi (by decide) (by decide) (by decide)
      (by unfold length;decide) 72 (by decide) (by cases a.preset <;> decide) (decode52 _ _ h4.ready.board)
    apply t4
    obtain ⟨u6,s6,h6,t5⟩ := store he ha h5 hi (by decide) (by decide) (by decide)
      (by unfold length;decide) 80 (by decide) (by cases a.preset <;> decide) (decode56 _ _ h5.ready.board)
    apply t5

    apply bump he ha h6 le
    first
    | exact fun _ h => (Nat.succ_ne_zero _ h.symm).elim
    | rename_i i ih
      intro j eq b c hc
      cases eq
      exact ih hc (by omega)


def tailLog (e : Env) (a : Args) : List Event :=
  readLog e 16 (a.db+8) :: quiet e 20 ::
  if limit a ≤ a.first then [quiet e 72,quiet e 76] else
    quiet e 24 :: readLog e 28 (a.db+24) :: quiet e 32 :: loopLog e a 0 (count a)

def footprint (e : Env) (_m : Memory) (a : Args) :=
  readLog e 0 a.request :: readLog e 4 (a.db+16) :: quiet e 8 ::
    if a.cutoff ≤ a.stop then tailLog e a else quiet e 12 :: tailLog e a

private theorem dispatch (he : Entry m a) (ha : admitted e m a)
    (H16 : Ready e a.preset 16 u s) (mem : s.mem = m)
    (db : s.reg 10 = addr a.db) (cap : s.reg 5 = addr (limit a)) :
    Runs e m a u s (tailLog e a) := by
  have b := bounds he
  have al := he.dbAligned
  obtain ⟨u20,f16,H20⟩ := read ha H16 (by decide) (by unfold length;decide)
    10 a.db a.extent 8 a.first (by rw [mem,he.firstEq]) he.dbFit (by omega)
    ha.2.2.1 (fun _ hq => .inl hq) 7 (by omega) 8
    (by rw [db];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide)
    (by cases a.preset <;> decide) (decode16 _ _ H16.board)
  let s20 := cpuPut (cpuAdvance s 4) 7 (addr a.first)
  have first : s20.reg 7 = addr a.first := putSelf _ _ _ _ (by decide)
  have stop : s20.reg 5 = addr (limit a) := (putOther s 4 7 5 _ (by decide)).trans cap
  let next := if limit a ≤ a.first then 72 else 24
  have cpu : cpuStep s20 (br 7 5 52 .BGEU) = {s20 with pc := pcAt e next} := by
    change (if decide ((s20.reg 5).toNat ≤ (s20.reg 7).toNat) then
      {s20 with pc := s20.pc + (52 : BitVec 13).signExtend 64} else cpuAdvance s20 4) = _
    have taken : s20.pc + (52 : BitVec 13).signExtend 64 = pcAt e 72 := by
      rw [H20.pc,pcAt,BitVec.add_assoc];rfl
    simp only [first,stop,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.first < 2^64),
      Nat.mod_eq_of_lt (by omega : limit a < 2^64),decide_eq_true_eq,next,taken]
    split
    · rfl
    · exact congrArg (fun pc => {s20 with pc := pc}) (advanceAt (s := s20) H20.pc 4)
  obtain ⟨u24,f20,H⟩ := branch (s := s20) H20 (by decide) (by unfold length;decide) (br 7 5 52 .BGEU)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board)
    (retireBgeu _ _ H20.agree H20.board 7 5 52 (by decide)
      (H20.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  unfold tailLog
  apply f16.pre
  apply f20.pre
  let s24 := {s20 with pc := pcAt e next}
  have H24 : Ready e a.preset next u24 s24 := H
  unfold next at H24
  split
  next yes =>
    rw [ite_eq_left yes] at H24
    have ok : Post m a 0 s24.mem := by
      change Post m a 0 s.mem
      rw [mem]
      apply after he
      rw [show count a = 0 by unfold count;omega];exact start m a
    exact finish ha H24 ok (by decide) (by unfold length;decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode72 _ _ H24.board) (decode76 _)
  next no =>
    rw [ite_eq_right no] at H24
    have diff : s24.reg 5 - s24.reg 7 = addr (count a) := by
      change s20.reg 5 - s20.reg 7 = _
      have eq : addr (limit a) = addr (count a) + addr a.first := by
        rw [← BitVec.ofNat_add,show count a + a.first = limit a by unfold count;omega]
      rw [first,stop,eq,BitVec.add_sub_cancel]
    obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold length;decide) (alu 7 5 7 .SUB)
      (by cases a.preset <;> decide) (decode24 _ _ H24.board) (retireSub _ _ H24.agree H24.board _ _ _)
      rfl 7 (addr (count a)) (by decide) (by change cpuPut _ 7 (s24.reg 5 - s24.reg 7) = _;rw [diff])
      (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
    let s28 := cpuPut (cpuAdvance s24 4) 7 (addr (count a))
    have base : s28.reg 10 = addr a.db := by
      rw [show s28.reg 10 = s24.reg 10 from putOther _ _ _ _ _ (by decide)]
      exact (putOther s 4 7 10 (addr a.first) (by decide)).trans db
    obtain ⟨u32,f28,H32⟩ := read (s := s28) ha H28 (by decide) (by unfold length;decide)
      10 a.db a.extent 24 a.slots (by change u64At s.mem _ = _;rw [mem,he.slotsEq])
      he.dbFit (by omega) ha.2.2.1 (fun _ hq => .inl hq) 14 (by omega) 24
      (by rw [base];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide)
      (by cases a.preset <;> decide) (decode28 _ _ H28.board)
    let s32 := cpuPut (cpuAdvance s28 4) 14 (addr a.slots)
    obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold length;decide) (alu 14 10 14 .ADD)
      (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireAdd _ _ H32.agree H32.board _ _ _)
      rfl 14 (addr (row a 0)) (by decide) (by
        change cpuPut _ 14 (s32.reg 10 + s32.reg 14) = _
        simp (config := {decide := true}) only [s32,putOther,putSelf,base,← BitVec.ofNat_add];rfl)
      (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
    let s36 := cpuPut (cpuAdvance s32 4) 14 (addr (row a 0))
    have ready : Moving e m a 0 0 36 (count a) u36 s36 := by
      refine ⟨H36,putSelf _ _ _ _ (by decide),?_,?_⟩
      · simp (config := {decide := true}) only [s36,s32,s28,putOther,putSelf]
      · change Clear m a s.mem 0 0;rw [mem];exact start m a
    apply f24.pre
    apply f28.pre
    apply f32.pre
    obtain ⟨i,hi⟩ : ∃ i, count a = i+1 := ⟨count a-1,by unfold count;omega⟩
    rw [hi] at ready ⊢
    exact loop he ha ready (by omega)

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
  have arg0 : s0.reg 10 = addr a.db := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.request := h.argRegs 1 (by simp [argsList])


  have b := bounds he
  have al := he.dbAligned
  obtain ⟨u4,f0,H4⟩ := read ha H0 (by decide) (by unfold length;decide)
    11 a.request 8 0 a.cutoff (by rw [mem];exact he.cutoffEq) he.requestFit he.requestAligned
    ha.2.2.2 (fun _ hq => .inr hq) 5 (by decide) 0
    (by rw [arg1];exact BitVec.add_zero _) (by decide)
    (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr a.cutoff)
  obtain ⟨u8,f4,H8⟩ := read (s := s4) ha H4 (by decide) (by unfold length;decide)
    10 a.db a.extent 16 a.stop (by change u64At s0.mem _ = _;rw [mem,he.endEq]) he.dbFit (by omega)
    ha.2.2.1 (fun _ hq => .inl hq) 6 (by omega) 16 (by
      rw [show s4.reg 10 = s0.reg 10 from putOther _ _ _ _ _ (by decide),arg0]
      unfold addr;rw [BitVec.ofNat_add];rfl) (by decide)
    (by cases a.preset <;> decide) (decode4 _ _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 6 (addr a.stop)
  have cutoff : s8.reg 5 = addr a.cutoff := by
    simp (config := {decide := true}) only [s8,s4,putOther,putSelf]
  have stop : s8.reg 6 = addr a.stop := putSelf _ _ _ _ (by decide)
  have db : s8.reg 10 = addr a.db := by
    simp (config := {decide := true}) only [s8,s4,putOther,arg0]
  let next := if a.cutoff ≤ a.stop then 16 else 12
  have cpu : cpuStep s8 (br 6 5 8 .BGEU) = {s8 with pc := pcAt e next} := by
    change (if decide ((s8.reg 5).toNat ≤ (s8.reg 6).toNat) then
      {s8 with pc := s8.pc + (8 : BitVec 13).signExtend 64} else cpuAdvance s8 4) = _
    have taken : s8.pc + (8 : BitVec 13).signExtend 64 = pcAt e 16 := by
      rw [H8.pc,pcAt,BitVec.add_assoc];rfl
    simp only [cutoff,stop,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.cutoff < 2^64),
      Nat.mod_eq_of_lt (by omega : a.stop < 2^64),decide_eq_true_eq,next,taken]
    split
    · rfl
    · exact congrArg (fun pc => {s8 with pc := pc}) (advanceAt (s := s8) H8.pc 4)
  obtain ⟨u12,f8,H⟩ := branch (s := s8) H8 (by decide) (by unfold length;decide) (br 6 5 8 .BGEU)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board)
    (retireBgeu _ _ H8.agree H8.board 6 5 8 (by decide)
      (H8.even (by decide) (by unfold length;decide))) rfl next cpu rfl
  have run : Runs e m a m0 s0 (footprint e m a) := by
    unfold footprint
    apply f0.pre
    apply f4.pre
    apply f8.pre
    let s12 := {s8 with pc := pcAt e next}
    have H12 : Ready e a.preset next u12 s12 := H
    unfold next at H12
    split
    next yes =>
      rw [ite_eq_left yes] at H12
      exact dispatch he ha H12 mem db (by unfold limit;rw [Nat.min_eq_left yes];exact cutoff)
    next no =>
      rw [ite_eq_right no] at H12
      obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold length;decide) (addi 5 6 0)
        (by cases a.preset <;> decide) (decode12 _ _ H12.board) (retireAddi _ _ H12.agree H12.board _ _ _)
        rfl 5 (addr a.stop) (by decide) (by
          change cpuPut _ 5 (s8.reg 6 + 0#64) = _
          rw [stop,BitVec.add_zero])
        (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
      apply f12.pre
      exact dispatch he ha H16 mem ((putOther s12 4 5 10 (addr a.stop) (by decide)).trans db)
        (by unfold limit;rw [Nat.min_eq_right (by omega)];exact putSelf _ _ _ _ (by decide))
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.DbDropSidecars
