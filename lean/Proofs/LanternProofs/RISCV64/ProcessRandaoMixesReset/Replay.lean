import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.ProcessRandaoMixesReset.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.ProcessRandaoMixesReset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessRandaoMixesReset
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses retireBne retireBltu mulOp mulhuOp retireSll retireAdd alu)


open Lantern.Reference.EpochReset (Write slot)
open Lantern.Reference.ComputeEpochAtSlot (log2SlotsPerEpoch)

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
    (base : Reg) (p n off : Nat) (mem : s.mem = m)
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
    rw [ptr, mem, read64Mem_eq_ofNat_u64At m _ fit]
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

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 88) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 88)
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

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 88)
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
    (even : k%2 = 0) (lim : k+4 ≤ 88)
    (base : Reg) (p n off : Nat) (mem : s.mem = m)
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
    (even : k%2 = 0) (lim : k+4 ≤ 88)
    (src base : Reg) (off : BitVec 12) (p val : Nat)
    (ptr : s.reg base + off.signExtend 64 = addr p) (value : s.reg src = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable m a q)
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
    (evenK : k%2 = 0) (lim : k+2 ≤ 88) (room : k+4 ≤ 88 ∨ k%4 = 2)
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

private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 88)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (j : Nat) (cpu : cpuStep s op = {s with pc := pcAt e j})
    (noData : accesses s op = []) :
    ∃ v, Fragment e u s v {s with pc := pcAt e j} (quiet e k) ∧
      Ready e p j v {s with pc := pcAt e j} :=
  exec32 h even lim _ wide dec rt nr cpu
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩) rfl h.code h.saved



private theorem finish (ha : admitted e m a) (h : Ready e p 84 u s) (ok : Post m a 0 s.mem) :
    Runs e m a u s [quiet e 84,quiet e 86] := by
  obtain ⟨v,rt,bd,ag,sys⟩ := retireStatus u s h.agree h.board 0 (by decide)
  have step := step16 h.agree h.board h.code 84 (by decide) (by decide) h.pc (by decide)
    (cStatus 0) (by cases p <;> decide) (decode84 _ _ h.board) rt
  let b := cpuPut (cpuAdvance s 2) 10 0
  have eq : cpuStep s (cStatus 0) = b := rfl
  change StateAgrees e.canRead v (cpuStep s (cStatus 0)) at ag
  rw [eq] at ag
  have B : Ready e p 86 v b := by
    refine ⟨advanceAt (s := s) (i := 84) h.pc 2,h.code,?_,ag,bd⟩
    intro r l j k i x y u1 u2 u3 u4 u5
    exact (putOther s 2 10 r 0 i).trans (h.saved r l j k i x y u1 u2 u3 u4 u5)
  have frag : Fragment e u s v b (quiet e 84) :=
    ⟨fun _ _ _ rest => toNext step ag eq rfl (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) rest,sys⟩
  exact frag.pre (close ha B (by exact ok) (by decide) (by decide) (by decide) (by cases p <;> decide) (decode86 _ _ bd))


private theorem luiExec (m : SailMachine) (imm : BitVec 20) :
    (executeSupported (upper imm)).run m =
      .ok (.Retire_Success ()) (writeGpr m 17 ((imm ++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem retireUpper (m : SailMachine) (s : CPU)
    (h : Agrees canRead m s) (b : ScalarBoard m) (imm : BitVec 20) :
    Retired canRead m s 4 (upper imm) :=
  retireGpr h b 4 _ 17 _ (luiExec _ imm)


set_option maxHeartbeats 4200000
def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.state+48) ::
    quiet e 4 ::
    quiet e 8 ::
    quiet e 12 ::
    quiet e 16 ::
    quiet e 20 ::
    quiet e 24 ::
    quiet e 28 ::
    quiet e 32 ::
    quiet e 36 ::
    quiet e 40 ::
    quiet e 44 ::
    readLog e 48 (mix m a false + 0) ::
    readLog e 52 (mix m a false + 8) ::
    readLog e 56 (mix m a false + 16) ::
    readLog e 60 (mix m a false + 24) ::
    writeLog e 64 (mix m a true + 0) ::
    writeLog e 68 (mix m a true + 8) ::
    writeLog e 72 (mix m a true + 16) ::
    writeLog e 76 (mix m a true + 24) ::
    [writeLog e 80 a.out,quiet e 84,quiet e 86]

private theorem scale (m : Lantern.Reference.Memory) (a : Args) (b : Bool) :
    let v := shifted m a b
    (v <<< (if a.preset = .mainnet then 48 else 58 : Nat)) >>>
      (if a.preset = .mainnet then 43 else 53 : Nat) = addr (32 * index m a b) := by
  intro v
  rw [show addr (32 * index m a b) = addr 32 * addr (index m a b) from BitVec.ofNat_mul ..,← indexMask]
  cases hp : a.preset
  · change (v <<< 48) >>> 43 = 32#64 * (v &&& (BitVec.twoPow 64 16 - 1))
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_mul,BitVec.toNat_and,
      show (BitVec.twoPow 64 16 - 1).toNat = 2^16 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod,
      show (32#64).toNat = 32 from rfl,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
    omega
  · change (v <<< 58) >>> 53 = 32#64 * (v &&& (BitVec.twoPow 64 6 - 1))
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_mul,BitVec.toNat_and,
      show (BitVec.twoPow 64 6 - 1).toNat = 2^6 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod,
      show (32#64).toNat = 32 from rfl,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
    omega

private theorem mixRAM (ha : admitted e m a) (he : Entry m a) (b : Bool) :
    RAMWindow (addr (mix m a b)) 32 := by
  unfold mix
  rw [show addr (a.state + delta m a b) = addr a.state + addr (delta m a b) from BitVec.ofNat_add ..]
  exact ha.2.2.1.offset (layout he b).2.1

private theorem validRead (he : Entry m a) (q) (h : Within (mix m a false) 32 q) :
    Within a.state a.stateBytes q := by
  have hd := (layout he false).2.1
  unfold mix Within at h
  unfold Within
  omega

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q

private theorem storeMix (ha : admitted e m a) (he : Entry m a)
    {s64 : CPU} (H64 : Ready e a.preset 64 u s64) (mem : s64.mem = m)
    (dest : s64.reg 6 = addr (mix m a true))
    (value0 : s64.reg 14 = addr (mixWord m a 0))
    (value1 : s64.reg 15 = addr (mixWord m a 8))
    (value2 : s64.reg 16 = addr (mixWord m a 16))
    (value3 : s64.reg 17 = addr (mixWord m a 24))
    : Runs e m a u s64 (writeLog e 64 (mix m a true + 0) ::
    writeLog e 68 (mix m a true + 8) ::
    writeLog e 72 (mix m a true + 16) ::
    writeLog e 76 (mix m a true + 24) ::
    [writeLog e 80 a.out,quiet e 84,quiet e 86]) := by
  have ptr0 : s64.reg 6 + (0#12).signExtend 64 = addr (mix m a true + 0) := by
    rw [dest]
    exact (BitVec.ofNat_add ..).symm
  have ram0 : RAMWindow (addr (mix m a true + 0)) 8 := by
    rw [show addr (mix m a true + 0) = addr (mix m a true) + addr 0 from BitVec.ofNat_add ..]
    exact (mixRAM ha he true).offset (by decide)
  have fit0 := wordLayout he true (by decide : 0+8 ≤ 32) (by decide)
  obtain ⟨u64,step64,H68,w0⟩ := write (s := s64) ha H64 (by decide) (by decide)
    14 6 0 (mix m a true + 0) (mixWord m a 0) ptr0 value0 fit0.1 fit0.2.1 ram0
    (GetCurrentEpoch.u64At_lt _ _) (fun _ h => Or.inr (by unfold Within at h ⊢;omega))
    (by cases a.preset <;> decide) (decode64 _ _ H64.board)
  let s68 := { cpuAdvance s64 4 with mem := store64Mem s64.mem (addr (mix m a true + 0)) (addr (mixWord m a 0)) }
  have ptr1 : s64.reg 6 + (8#12).signExtend 64 = addr (mix m a true + 8) := by
    rw [dest]
    exact (BitVec.ofNat_add ..).symm
  have ram1 : RAMWindow (addr (mix m a true + 8)) 8 := by
    rw [show addr (mix m a true + 8) = addr (mix m a true) + addr 8 from BitVec.ofNat_add ..]
    exact (mixRAM ha he true).offset (by decide)
  have fit1 := wordLayout he true (by decide : 8+8 ≤ 32) (by decide)
  obtain ⟨u68,step68,H72,w1⟩ := write (s := s68) ha H68 (by decide) (by decide)
    15 6 8 (mix m a true + 8) (mixWord m a 8) ptr1 value1 fit1.1 fit1.2.1 ram1
    (GetCurrentEpoch.u64At_lt _ _) (fun _ h => Or.inr (by unfold Within at h ⊢;omega))
    (by cases a.preset <;> decide) (decode68 _ _ H68.board)
  let s72 := { cpuAdvance s68 4 with mem := store64Mem s68.mem (addr (mix m a true + 8)) (addr (mixWord m a 8)) }
  have ptr2 : s64.reg 6 + (16#12).signExtend 64 = addr (mix m a true + 16) := by
    rw [dest]
    exact (BitVec.ofNat_add ..).symm
  have ram2 : RAMWindow (addr (mix m a true + 16)) 8 := by
    rw [show addr (mix m a true + 16) = addr (mix m a true) + addr 16 from BitVec.ofNat_add ..]
    exact (mixRAM ha he true).offset (by decide)
  have fit2 := wordLayout he true (by decide : 16+8 ≤ 32) (by decide)
  obtain ⟨u72,step72,H76,w2⟩ := write (s := s72) ha H72 (by decide) (by decide)
    16 6 16 (mix m a true + 16) (mixWord m a 16) ptr2 value2 fit2.1 fit2.2.1 ram2
    (GetCurrentEpoch.u64At_lt _ _) (fun _ h => Or.inr (by unfold Within at h ⊢;omega))
    (by cases a.preset <;> decide) (decode72 _ _ H72.board)
  let s76 := { cpuAdvance s72 4 with mem := store64Mem s72.mem (addr (mix m a true + 16)) (addr (mixWord m a 16)) }
  have ptr3 : s64.reg 6 + (24#12).signExtend 64 = addr (mix m a true + 24) := by
    rw [dest]
    exact (BitVec.ofNat_add ..).symm
  have ram3 : RAMWindow (addr (mix m a true + 24)) 8 := by
    rw [show addr (mix m a true + 24) = addr (mix m a true) + addr 24 from BitVec.ofNat_add ..]
    exact (mixRAM ha he true).offset (by decide)
  have fit3 := wordLayout he true (by decide : 24+8 ≤ 32) (by decide)
  obtain ⟨u76,step76,H80,w3⟩ := write (s := s76) ha H76 (by decide) (by decide)
    17 6 24 (mix m a true + 24) (mixWord m a 24) ptr3 value3 fit3.1 fit3.2.1 ram3
    (GetCurrentEpoch.u64At_lt _ _) (fun _ h => Or.inr (by unfold Within at h ⊢;omega))
    (by cases a.preset <;> decide) (decode76 _ _ H76.board)
  let s80 := { cpuAdvance s76 4 with mem := store64Mem s76.mem (addr (mix m a true + 24)) (addr (mixWord m a 24)) }
  have ptr : s80.reg 13 = addr a.out :=
    (H80.unchanged 13 (by decide)).trans (ha.2.1.argRegs 3 (by simp [argsList]))
  obtain ⟨v,st,B,w⟩ := write (s := s80) ha H80 (by decide) (by decide) 0 13 0 a.out 0
    ((BitVec.add_zero _).trans ptr) rfl he.outFits he.outAligned ha.2.2.2 (by decide)
    (fun _ h => Or.inl h) (by cases a.preset <;> decide) (decode80 _ _ H80.board)
  have move {f} (z : Write s64.mem (mix m a true + 0) (mixWord m a 0) f) :
      Write m (mix m a true + 0) (mixWord m a 0) f := mem ▸ z
  have post := finish ha B (after he (move w0) w1 w2 w3 w)
  exact step64.pre (step68.pre (step72.pre (step76.pre (st.pre post))))

private theorem loadMix (ha : admitted e m a) (he : Entry m a)
    {s48 : CPU} (H48 : Ready e a.preset 48 u s48) (mem : s48.mem = m)
    (src : s48.reg 5 = addr (mix m a false)) (dst : s48.reg 6 = addr (mix m a true)) :
    Runs e m a u s48 (readLog e 48 (mix m a false + 0) ::
    readLog e 52 (mix m a false + 8) ::
    readLog e 56 (mix m a false + 16) ::
    readLog e 60 (mix m a false + 24) ::
    writeLog e 64 (mix m a true + 0) ::
    writeLog e 68 (mix m a true + 8) ::
    writeLog e 72 (mix m a true + 16) ::
    writeLog e 76 (mix m a true + 24) ::
    [writeLog e 80 a.out,quiet e 84,quiet e 86]) := by
  have loc0 : s48.reg 5 + (0#12).signExtend 64 = addr (mix m a false + 0) := by
    rw [src]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨u48,step48,H52⟩ := read (s := s48) ha H48 (by decide) (by decide)
    5 (mix m a false) 32 0 mem (fits he false)
    (wordLayout he false (by decide : 0+8 ≤ 32) (by decide)).2.1 (mixRAM ha he false) (validRead he)
    14 (by decide) 0 loc0 (by decide) (by cases a.preset <;> decide) (decode48 _ _ H48.board)
  let s52 := cpuPut (cpuAdvance s48 4) 14 (addr (mixWord m a 0))
  have loc1 : s52.reg 5 + (8#12).signExtend 64 = addr (mix m a false + 8) := by
    simp (config := {decide := true}) only [s52,putSelf,putOther,src]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨u52,step52,H56⟩ := read (s := s52) ha H52 (by decide) (by decide)
    5 (mix m a false) 32 8 mem (fits he false)
    (wordLayout he false (by decide : 8+8 ≤ 32) (by decide)).2.1 (mixRAM ha he false) (validRead he)
    15 (by decide) 8 loc1 (by decide) (by cases a.preset <;> decide) (decode52 _ _ H52.board)
  let s56 := cpuPut (cpuAdvance s52 4) 15 (addr (mixWord m a 8))
  have loc2 : s56.reg 5 + (16#12).signExtend 64 = addr (mix m a false + 16) := by
    simp (config := {decide := true}) only [s56, s52,putSelf,putOther,src]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨u56,step56,H60⟩ := read (s := s56) ha H56 (by decide) (by decide)
    5 (mix m a false) 32 16 mem (fits he false)
    (wordLayout he false (by decide : 16+8 ≤ 32) (by decide)).2.1 (mixRAM ha he false) (validRead he)
    16 (by decide) 16 loc2 (by decide) (by cases a.preset <;> decide) (decode56 _ _ H56.board)
  let s60 := cpuPut (cpuAdvance s56 4) 16 (addr (mixWord m a 16))
  have loc3 : s60.reg 5 + (24#12).signExtend 64 = addr (mix m a false + 24) := by
    simp (config := {decide := true}) only [s60, s56, s52,putSelf,putOther,src]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨u60,step60,H64⟩ := read (s := s60) ha H60 (by decide) (by decide)
    5 (mix m a false) 32 24 mem (fits he false)
    (wordLayout he false (by decide : 24+8 ≤ 32) (by decide)).2.1 (mixRAM ha he false) (validRead he)
    17 (by decide) 24 loc3 (by decide) (by cases a.preset <;> decide) (decode60 _ _ H60.board)
  let s64 := cpuPut (cpuAdvance s60 4) 17 (addr (mixWord m a 24))
  have dest : s64.reg 6 = addr (mix m a true) := by
    simp (config := {decide := true}) only [s64, s60, s56, s52,putSelf,putOther,dst]
  have value0 : s64.reg 14 = addr (mixWord m a 0) := by
    simp (config := {decide := true}) only [s64, s60, s56, s52,putSelf,putOther]
  have value1 : s64.reg 15 = addr (mixWord m a 8) := by
    simp (config := {decide := true}) only [s64, s60, s56,putSelf,putOther]
  have value2 : s64.reg 16 = addr (mixWord m a 16) := by
    simp (config := {decide := true}) only [s64, s60,putSelf,putOther]
  have value3 : s64.reg 17 = addr (mixWord m a 24) := by
    simp (config := {decide := true}) only [s64,putSelf,putOther]
  have post := storeMix ha he H64 mem dest value0 value1 value2 value3
  exact step48.pre (step52.pre (step56.pre (step60.pre (post))))

private theorem baseAddress (ha : admitted e m a) (he : Entry m a)
    {s28 : CPU} (H28 : Ready e a.preset 28 u s28) (mem : s28.mem = m)
    (arg0 : s28.reg 10 = addr a.state)
    (ix : s28.reg 5 = addr (32 * index m a false))
    (iy : s28.reg 6 = addr (32 * index m a true))
    : Runs e m a u s28 (quiet e 28 ::
    quiet e 32 ::
    quiet e 36 ::
    quiet e 40 ::
    quiet e 44 ::
    readLog e 48 (mix m a false + 0) ::
    readLog e 52 (mix m a false + 8) ::
    readLog e 56 (mix m a false + 16) ::
    readLog e 60 (mix m a false + 24) ::
    writeLog e 64 (mix m a true + 0) ::
    writeLog e 68 (mix m a true + 8) ::
    writeLog e 72 (mix m a true + 16) ::
    writeLog e 76 (mix m a true + 24) ::
    [writeLog e 80 a.out,quiet e 84,quiet e 86]) := by
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (upper (if a.preset = .mainnet then 128 else 1))
    (by cases a.preset <;> decide) (decode28 _ _ H28.board) (retireUpper _ _ H28.agree H28.board _) rfl
    17 (addr ((if a.preset = .mainnet then 128 else 1) * 4096)) (by decide) (by
      cases a.preset <;> rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 17 (addr ((if a.preset = .mainnet then 128 else 1) * 4096))
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (addi 17 17 328)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireAddi _ _ H32.agree H32.board _ _ _) rfl
    17 (addr (offset a.preset)) (by decide) (by
      change cpuPut _ 17 (s32.reg 17 + _) = _
      simp (config := {decide := true}) only [s32,putSelf]
      cases a.preset <;> rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 17 (addr (offset a.preset))
  obtain ⟨u36,step36,H40⟩ := setReg (s := s36) H36 (by decide) (by decide) (alu 7 10 17 .ADD)
    (by cases a.preset <;> decide) (decode36 _ _ H36.board) (retireAdd _ _ H36.agree H36.board _ _ _) rfl
    7 (addr (a.state + offset a.preset)) (by decide) (by
      change cpuPut _ 7 (s36.reg 10 + s36.reg 17) = _
      have base : s36.reg 10 = addr a.state := by
        simp (config := {decide := true}) only [s36, s32,putSelf,putOther]
        exact arg0
      rw [base]
      simp (config := {decide := true}) only [s36,putSelf]
      rw [← BitVec.ofNat_add])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 7 (addr (a.state + offset a.preset))
  obtain ⟨u40,step40,H44⟩ := setReg (s := s40) H40 (by decide) (by decide) (alu 5 7 5 .ADD)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board) (retireAdd _ _ H40.agree H40.board _ _ _) rfl
    5 (addr (mix m a false)) (by decide) (by
      change cpuPut _ 5 (s40.reg 7 + s40.reg 5) = _
      simp (config := {decide := true}) only [s40, s36, s32,putSelf,putOther,ix]
      rw [← BitVec.ofNat_add,Nat.add_assoc]
      rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 5 (addr (mix m a false))
  obtain ⟨u44,step44,H48⟩ := setReg (s := s44) H44 (by decide) (by decide) (alu 6 7 6 .ADD)
    (by cases a.preset <;> decide) (decode44 _ _ H44.board) (retireAdd _ _ H44.agree H44.board _ _ _) rfl
    6 (addr (mix m a true)) (by decide) (by
      change cpuPut _ 6 (s44.reg 7 + s44.reg 6) = _
      simp (config := {decide := true}) only [s44, s40, s36, s32,putSelf,putOther,iy]
      rw [← BitVec.ofNat_add,Nat.add_assoc]
      rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 6 (addr (mix m a true))
  have src : s48.reg 5 = addr (mix m a false) := by
    simp (config := {decide := true}) only [s48,s44,putSelf,putOther]
  have dst : s48.reg 6 = addr (mix m a true) := by
    simp (config := {decide := true}) only [s48,putSelf]
  have rest := loadMix ha he H48 mem src dst
  exact step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (rest)))))

private theorem indices (ha : admitted e m a) (he : Entry m a)
    {s12 : CPU} (H12 : Ready e a.preset 12 u s12) (mem : s12.mem = m)
    (arg0 : s12.reg 10 = addr a.state)
    (cur : s12.reg 5 = shifted m a false)
    (nxt : s12.reg 6 = shifted m a true)
    : Runs e m a u s12 (quiet e 12 ::
    quiet e 16 ::
    quiet e 20 ::
    quiet e 24 ::
    quiet e 28 ::
    quiet e 32 ::
    quiet e 36 ::
    quiet e 40 ::
    quiet e 44 ::
    readLog e 48 (mix m a false + 0) ::
    readLog e 52 (mix m a false + 8) ::
    readLog e 56 (mix m a false + 16) ::
    readLog e 60 (mix m a false + 24) ::
    writeLog e 64 (mix m a true + 0) ::
    writeLog e 68 (mix m a true + 8) ::
    writeLog e 72 (mix m a true + 16) ::
    writeLog e 76 (mix m a true + 24) ::
    [writeLog e 80 a.out,quiet e 84,quiet e 86]) := by
  obtain ⟨u12,step12,H16⟩ := setReg (s := s12) H12 (by decide) (by decide) (shift 5 5 (if a.preset = .mainnet then 48 else 58) .SLLI)
    (by cases a.preset <;> decide) (decode12 _ _ H12.board) (retireSll _ _ H12.agree H12.board _ _ _) rfl
    5 (shifted m a false <<< (if a.preset = .mainnet then 48 else 58 : Nat)) (by decide) (by
      change cpuPut _ 5 (s12.reg 5 <<< (if a.preset = .mainnet then 48#6 else 58#6).toNat) = _
      rw [cur]
      rw [show (if a.preset = .mainnet then 48#6 else 58#6).toNat =
        (if a.preset = .mainnet then 48 else 58 : Nat) by cases a.preset <;> rfl])
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 5 (shifted m a false <<< (if a.preset = .mainnet then 48 else 58 : Nat))
  obtain ⟨u16,step16,H20⟩ := setReg (s := s16) H16 (by decide) (by decide) (shift 5 5 (if a.preset = .mainnet then 43 else 53) .SRLI)
    (by cases a.preset <;> decide) (decode16 _ _ H16.board) (retireSrl _ _ H16.agree H16.board _ _ _) rfl
    5 (addr (32 * index m a false)) (by decide) (by
      change cpuPut _ 5 (s16.reg 5 >>> (if a.preset = .mainnet then 43#6 else 53#6).toNat) = _
      simp (config := {decide := true}) only [s16,putSelf]
      rw [show (if a.preset = .mainnet then 43#6 else 53#6).toNat =
        (if a.preset = .mainnet then 43 else 53 : Nat) by cases a.preset <;> rfl,scale])
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 5 (addr (32 * index m a false))
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (shift 6 6 (if a.preset = .mainnet then 48 else 58) .SLLI)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board) (retireSll _ _ H20.agree H20.board _ _ _) rfl
    6 (shifted m a true <<< (if a.preset = .mainnet then 48 else 58 : Nat)) (by decide) (by
      change cpuPut _ 6 (s20.reg 6 <<< (if a.preset = .mainnet then 48#6 else 58#6).toNat) = _
      simp (config := {decide := true}) only [s20, s16,putSelf,putOther,nxt]
      rw [show (if a.preset = .mainnet then 48#6 else 58#6).toNat =
        (if a.preset = .mainnet then 48 else 58 : Nat) by cases a.preset <;> rfl])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 6 (shifted m a true <<< (if a.preset = .mainnet then 48 else 58 : Nat))
  obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by decide) (shift 6 6 (if a.preset = .mainnet then 43 else 53) .SRLI)
    (by cases a.preset <;> decide) (decode24 _ _ H24.board) (retireSrl _ _ H24.agree H24.board _ _ _) rfl
    6 (addr (32 * index m a true)) (by decide) (by
      change cpuPut _ 6 (s24.reg 6 >>> (if a.preset = .mainnet then 43#6 else 53#6).toNat) = _
      simp (config := {decide := true}) only [s24,putSelf]
      rw [show (if a.preset = .mainnet then 43#6 else 53#6).toNat =
        (if a.preset = .mainnet then 43 else 53 : Nat) by cases a.preset <;> rfl,scale])
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 6 (addr (32 * index m a true))
  have ix : s28.reg 5 = addr (32 * index m a false) := by
    simp (config := {decide := true}) only [s28, s24, s20,putSelf,putOther]
  have iy : s28.reg 6 = addr (32 * index m a true) := by
    simp (config := {decide := true}) only [s28,putSelf]
  have base : s28.reg 10 = addr a.state := by
    simp (config := {decide := true}) only [s28, s24, s20, s16,putSelf,putOther]
    exact arg0
  have rest := baseAddress ha he H28 mem base ix iy
  exact step12.pre (step16.pre (step20.pre (step24.pre (rest))))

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
  obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by decide)
    10 a.state a.stateBytes 48 mem he.stateFit
    (by have := he.stateAligned;omega) ha.2.2.1 (fun _ h => h)
    5 (layout he false).1 48 (by rw [arg0];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr (slot m a))
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by decide) (shift 5 5 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by cases a.preset <;> decide) (decode4 _ _ H4.board) (retireSrl _ _ H4.agree H4.board _ _ _) rfl
    5 (addr (slot m a) >>> log2SlotsPerEpoch a.preset) (by decide) (by
      change cpuPut _ 5 (s4.reg 5 >>> (if a.preset = .mainnet then 5#6 else 3#6).toNat) = _
      simp (config := {decide := true}) only [s4,putSelf]
      cases a.preset <;> rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 5 (addr (slot m a) >>> log2SlotsPerEpoch a.preset)
  obtain ⟨u8,step8,H12⟩ := setReg (s := s8) H8 (by decide) (by decide) (addi 6 5 1)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board) (retireAddi _ _ H8.agree H8.board _ _ _) rfl
    6 ((addr (slot m a) >>> log2SlotsPerEpoch a.preset) + 1) (by decide) (by
      change cpuPut _ 6 (s8.reg 5 + (1#12).signExtend 64) = _
      simp (config := {decide := true}) only [s8,putSelf]
      rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 6 ((addr (slot m a) >>> log2SlotsPerEpoch a.preset) + 1)
  have base : s12.reg 10 = addr a.state := by
    simp (config := {decide := true}) only [s12, s8, s4,putSelf,putOther]
    exact arg0
  have cur : s12.reg 5 = shifted m a false := by
    simp (config := {decide := true}) only [s12, s8,putSelf,putOther]
    rfl
  have nxt : s12.reg 6 = shifted m a true := by
    simp (config := {decide := true}) only [s12,putSelf]
    rfl
  have rest := indices ha he H12 mem base cur nxt
  have whole : Runs e m a m0 s0 (footprint e m a) := step0.pre (step4.pre (step8.pre (rest)))
  obtain ⟨out,walk,ret,sys,ok⟩ := whole
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.ProcessRandaoMixesReset
