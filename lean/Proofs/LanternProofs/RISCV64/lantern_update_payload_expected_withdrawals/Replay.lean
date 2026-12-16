import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.lantern_update_payload_expected_withdrawals.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_update_payload_expected_withdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpdatePayloadExpectedWithdrawals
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide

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


private structure Ready (e : Env) (p : Preset) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  code : Placed p e.canRead e.base s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 13 ∧ r ≠ 17) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 96) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 96)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 96)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 13 ∨ dst = 17)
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
    (even : k%2 = 0) (lim : k+4 ≤ 96)
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 13 ∨ rd = 17)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At s.mem (p+off)))
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.preset (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

private theorem write (ha : admitted e m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 96)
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


private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 96)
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
    (evenK : k%2 = 0) (lim : k+4 ≤ 96)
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



def endLog (e : Env) (_a : Args) := quiet e 80 :: quiet e 84 :: []


def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) : Nat → List Event
  | 0 => endLog e a
  | n+1 => readLog e 56 (curr a+j) :: writeLog e 60 (prev m a+j) ::
    quiet e 64 :: quiet e 68 :: quiet e 72 :: quiet e 76 ::
    loopLog e m a (j+8) n

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  writeLog e 36 (prevCount a) :: quiet e 40 :: quiet e 44 ::
    quiet e 48 :: quiet e 52 :: loopLog e m a 0 (blocks8 (span m a))

def missLog (e : Env) := [quiet e 88,quiet e 92]

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 4 :: readLog e 8 (a.state+head a.preset) :: readLog e 12 (a.state) ::
    readLog e 16 (a.list+16) :: quiet e 20 :: quiet e 24 :: quiet e 28 ::
    quiet e 32 :: if capacityAt m a - prevOff m a < span m a then missLog e else copyLog e m a

private theorem finish1 (ha : admitted e m a)
    (s88 : CPU) (H88 : Ready e a.preset 88 u s88)
    (ok : Post m a 1 s88.mem) : Runs e m a u s88 [quiet e 88,quiet e 92] := by
  obtain ⟨u88,step88,H92⟩ := setReg (s := s88) H88 (by decide) (by decide) (addi 10 0 1)
    (by cases a.preset <;> decide) (decode88 _ _ H88.board) (retireAddi _ _ H88.agree H88.board _ _ _) rfl
    10 (1) (by decide) (rfl)
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 10 (1)
  exact step88.pre (closeWide ha H92 ok
    (by decide) (by decide) (by cases a.preset <;> decide) (decode92 _ _ H92.board))

private theorem finish0 (ha : admitted e m a)
    (s80 : CPU) (H80 : Ready e a.preset 80 u s80)
    (ok : Post m a 0 s80.mem) : Runs e m a u s80 [quiet e 80,quiet e 84] := by
  obtain ⟨u80,step80,H84⟩ := setReg (s := s80) H80 (by decide) (by decide) (addi 10 0 0)
    (by cases a.preset <;> decide) (decode80 _ _ H80.board) (retireAddi _ _ H80.agree H80.board _ _ _) rfl
    10 (0) (by decide) (rfl)
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 10 (0)
  exact step80.pre (closeWide ha H84 ok
    (by decide) (by decide) (by cases a.preset <;> decide) (decode84 _ _ H84.board))
private theorem predecessor (n : Nat) : addr (n+1) - 1 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel ..

private theorem nz {n : Nat} (h : n < 2^64) : addr n ≠ 0 ↔ n ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,show (0 : Addr).toNat = 0 from rfl]

private theorem keep (s : CPU) (b : Lantern.Reference.Memory) (r : Reg) :
    ({cpuAdvance s 4 with mem := b} : CPU).reg r = s.reg r := rfl


private theorem stateRAM (ha : admitted e m a) {x : Nat} (h : Mutable a x 8) :
    RAMWindow (addr x) 8 := by
  unfold Mutable at h
  rw [show addr x = addr a.state + addr (x-a.state) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h.1]]
  exact ha.2.2.1.offset (by omega)

private theorem dataRAM (ha : admitted e m a) {x : Nat} (h : Inside a x 8) :
    RAMWindow (addr x) 8 := by
  rcases h with h|h
  · exact stateRAM ha h
  rw [show addr x = addr a.list + addr (x-a.list) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h.1]]
  exact ha.2.2.2.offset (by omega)

private theorem done (ha : admitted e m a) (he : Entry m a) (hit : sufficient m a)
    (s80 : CPU) (H80 : Ready e a.preset 80 u s80)
    (pref : Prefix m a (8*blocks8 (span m a)) s80.mem) :
    Runs e m a u s80 (endLog e a) := by
  exact finish0 ha _ H80 (pref.finish he hit (UpdatePayloadExpectedWithdrawals.words he))

private theorem copyLoop (ha : admitted e m a) (he : Entry m a) (hit : sufficient m a)
    (n j : Nat) (lim : j+8*(n+1) = 8*blocks8 (span m a))
    (s56 : CPU) (H56 : Ready e a.preset 56 u s56)
    (pref : Prefix m a j s56.mem)
    (ptr : s56.reg 15 = addr (prev m a+j)) (src : s56.reg 5 = addr (curr a+j))
    (cnt : s56.reg 17 = addr (n+1))
    :
    Runs e m a u s56 (loopLog e m a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j u s56 with
  | ind n ih =>
  rw [loopLog]
  have h := bounds he hit
  have inside : Inside a (curr a+j) 8 := currInside h (by omega)
  have dst : Mutable a (prev m a+j) 8 := prevInside h (by omega)
  have al : (curr a+j)%8 = 0 ∧ (prev m a+j)%8 = 0 := by
    have := he.stateAligned
    have := he.listAligned
    have := he.prevAligned
    unfold curr prev
    omega
  obtain ⟨u56,step56,H60⟩ := read (s := s56) ha H56 (by decide) (by decide)
    5 (curr a+j) 8 0 (inside.fits he) al.1 (dataRAM ha inside) inside.rd 7 (by decide) 0
    (by change s56.reg 5 + 0#64 = _;rw [src,BitVec.add_zero];rfl)
    (by decide) (by cases a.preset <;> decide) (decode56 _ _ H56.board)
  let s60 := cpuPut (cpuAdvance s56 4) 7 (addr (u64At s56.mem (curr a+j)))
  obtain ⟨u60,step60,H64,w60⟩ := write (s := s60) ha H60 (by decide) (by decide)
    7 15 (0) (prev m a+j) (u64At s56.mem (curr a+j)) (by change s60.reg 15 + 0#64 = _;simp (config := {decide := true}) only [s60, putOther, putSelf, regPC, ptr, BitVec.add_zero] <;> rfl) (by simp (config := {decide := true}) only [s60, putOther, putSelf, regPC] <;> rfl) (dst.fits he)
    (al.2) (stateRAM ha dst) (UpdatePayloadExpectedWithdrawals.u64At_lt ..)
    dst.wr (by cases a.preset <;> decide) (decode60 _ _ H60.board)
  let s64 := {cpuAdvance s60 4 with mem := store64Mem s60.mem (addr (prev m a+j)) (addr (u64At s56.mem (curr a+j)))}
  have next := pref.copyWord h (by omega) w60
  obtain ⟨u64,step64,H68⟩ := setReg (s := s64) H64 (by decide) (by decide) (addi 15 15 8)
    (by cases a.preset <;> decide) (decode64 _ _ H64.board) (retireAddi _ _ H64.agree H64.board _ _ _) rfl
    15 (addr (prev m a+j+8)) (by decide) (by
      have h : s64.reg 15 = addr (prev m a+j) := by simp (config := {decide := true}) only [s64, s60, putOther, putSelf, regPC, keep, ptr] <;> rfl
      change cpuPut _ 15 (s64.reg 15 + addr 8) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 15 (addr (prev m a+j+8))
  obtain ⟨u68,step68,H72⟩ := setReg (s := s68) H68 (by decide) (by decide) (addi 5 5 8)
    (by cases a.preset <;> decide) (decode68 _ _ H68.board) (retireAddi _ _ H68.agree H68.board _ _ _) rfl
    5 (addr (curr a+j+8)) (by decide) (by
      have h : s68.reg 5 = addr (curr a+j) := by simp (config := {decide := true}) only [s68, s64, s60, putOther, putSelf, regPC, keep, src] <;> rfl
      change cpuPut _ 5 (s68.reg 5 + addr 8) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 5 (addr (curr a+j+8))
  obtain ⟨u72,step72,H76⟩ := setReg (s := s72) H72 (by decide) (by decide) (addi 17 17 (-1))
    (by cases a.preset <;> decide) (decode72 _ _ H72.board) (retireAddi _ _ H72.agree H72.board _ _ _) rfl
    17 (addr n) (by decide) (by change cpuPut _ 17 (s72.reg 17 + (-1 : Addr)) = _;rw [← predecessor n,BitVec.sub_eq_add_neg];simp (config := {decide := true}) only [s72, s68, s64, s60, putOther, putSelf, regPC, cnt, keep] <;> rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 17 (addr n)
  have flag76 : s76.reg 17 ≠ s76.reg 0 ↔ addr n ≠ 0 := by
    simp (config := {decide := true}) only [s76, putOther, putSelf, regPC, CPU.reg] <;> rfl
  have taken76 : s76.pc + (8172#13).signExtend 64 = pcAt e 56 := by
    rw [show s76.pc = pcAt e 76 from H76.pc,pcAt,BitVec.add_assoc];rfl
  have cpu76 : cpuStep s76 (br 17 0 8172 .BNE) = {s76 with pc := pcAt e (if addr n ≠ 0 then 56 else 80)} := by
    change (if decide (s76.reg 17 ≠ s76.reg 0) then {s76 with pc := s76.pc + (8172#13).signExtend 64} else cpuAdvance s76 4) = _
    simp only [decide_eq_true_eq,flag76,taken76]
    split
    · rfl
    · exact congrArg (fun p => {s76 with pc := p}) (advanceAt (s := s76) H76.pc 4)
  obtain ⟨u76,step76,H80⟩ := branch (s := s76) H76 (by decide) (by decide) (br 17 0 8172 .BNE)
    (by cases a.preset <;> decide) (decode76 _ _ H76.board)
    (retireBne _ s76 H76.agree H76.board 17 0 8172 (by decide) (H76.even (by decide) (by decide))) rfl _ cpu76 rfl
  generalize pcAt e (if addr n ≠ 0 then 56 else 80) = pc76 at step76 H80
  let s80 := {s76 with pc := pc76}
  change Ready e a.preset (if addr n ≠ 0 then 56 else 80) u76 s80 at H80
  have rest : Runs e m a u76 s80 (loopLog e m a (j+8) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)] at H80
      rw [loopLog]
      apply done ha he hit _ H80 (by rw [← lim];exact next)
    | succ k =>
      have ub := spanBound he
      unfold blocks8 at lim
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))] at H80
      apply ih k (by omega) (j+8) (by unfold blocks8;omega) s80 H80 next
      · simp (config := {decide := true}) only [s80, s76, s72, s68, s64, s60, putOther, putSelf, regPC, keep, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s80, s76, s72, s68, s64, s60, putOther, putSelf, regPC, keep, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s80, s76, s72, s68, s64, s60, putOther, putSelf, regPC, keep, cnt] <;> rfl
  exact step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (step76.pre (rest))))))

private theorem combine (p : Preset) (d : Nat)
    (hd : d = 0 ∨ d = 8 ∨ d = 16 ∨ d = 24 ∨ d = 160) :
    ((upper (head p) +++ 0#12).signExtend 64) + (lower (head p+d)).signExtend 64 =
      addr (head p+d) := by
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> cases p <;> rfl

private theorem copy (ha : admitted e m a) (he : Entry m a) (hit : sufficient m a)
    (s36 : CPU) (H36 : Ready e a.preset 36 u s36) (mem : s36.mem = m)
    (state : s36.reg 10 = addr a.state) (out : s36.reg 11 = addr a.list)
    (base : s36.reg 14 = addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64)
    (pr : s36.reg 15 = addr (prevOff m a))
    (nc : s36.reg 6 = addr (count m a)) (nv : s36.reg 17 = addr (span m a)) :
    Runs e m a u s36 (copyLog e m a) := by
  unfold copyLog
  have ub := spanBound he
  have pi : Mutable a (prevCount a) 8 := fixedInside he (by unfold prevCount;omega)
  have al := he.stateAligned
  have hh : head a.preset % 8 = 0 := by cases a.preset <;> decide
  obtain ⟨u36,step36,H40,w36⟩ := write (s := s36) ha H36 (by decide) (by decide)
    6 14 (lower (head a.preset+8)) (prevCount a) (count m a) (by
      have ptr : s36.reg 14 = _ := base
      rw [ptr,BitVec.add_assoc,combine _ 8 (by decide),← BitVec.ofNat_add]
      unfold prevCount;rw [Nat.add_assoc]) (nc) (pi.fits he)
    (by unfold prevCount;omega) (stateRAM ha pi) (UpdatePayloadExpectedWithdrawals.u64At_lt ..)
    pi.wr (by cases a.preset <;> decide) (decode36 _ _ H36.board)
  let s40 := {cpuAdvance s36 4 with mem := store64Mem s36.mem (addr (prevCount a)) (addr (count m a))}
  change Write s36.mem (prevCount a) (count m a) s40.mem at w36
  rw [mem] at w36
  have pref := start w36
  obtain ⟨u40,step40,H44⟩ := setReg (s := s40) H40 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board) (retireAdd _ _ H40.agree H40.board _ _ _) rfl
    15 (addr (prev m a)) (by decide) (by change cpuPut _ 15 (s40.reg 10 + s40.reg 15) = _;simp (config := {decide := true}) only [s40, putOther, putSelf, regPC, keep, state, pr, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s40 4) 15 (addr (prev m a))
  obtain ⟨u44,step44,H48⟩ := setReg (s := s44) H44 (by decide) (by decide) (addi 5 11 24)
    (by cases a.preset <;> decide) (decode44 _ _ H44.board) (retireAddi _ _ H44.agree H44.board _ _ _) rfl
    5 (addr (curr a)) (by decide) (by change cpuPut _ 5 (s44.reg 11 + addr 24) = _;simp (config := {decide := true}) only [s44, s40, putOther, putSelf, regPC, keep, out, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 5 (addr (curr a))
  obtain ⟨u48,step48,H52⟩ := setReg (s := s48) H48 (by decide) (by decide) (lantern_store_size.shift 17 17 3 .SRLI)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board) (retireSrl _ _ H48.agree H48.board _ _ _) rfl
    17 (addr (blocks8 (span m a))) (by decide) (by
      have t : s48.reg 17 = addr (span m a) := by simp (config := {decide := true}) only [s48, s44, s40, putOther, putSelf, regPC, keep, nv] <;> rfl
      change cpuPut _ 17 (s48.reg 17 >>> 3) = _
      have eq : addr (span m a) >>> 3 = addr (blocks8 (span m a)) := by
        apply BitVec.eq_of_toNat_eq
        have := aligned m a
        simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show span m a < 2^64 by omega),Nat.shiftRight_eq_div_pow,blocks8]
        rw [Nat.mod_eq_of_lt (show (span m a+7)/8 < 2^64 by omega)]
        omega
      rw [t,eq])
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 17 (addr (blocks8 (span m a)))
  have flag52 : s52.reg 17 = s52.reg 0 ↔ blocks8 (span m a) = 0 := by
    have cn : s52.reg 17 = addr (blocks8 (span m a)) := by simp (config := {decide := true}) only [s52, s48, putOther, putSelf, regPC] <;> rfl
    change s52.reg 17 = 0 ↔ _
    rw [cn,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show blocks8 (span m a) < 2^64 by unfold blocks8;omega)]
    rfl
  have taken52 : s52.pc + (28#13).signExtend 64 = pcAt e 80 := by
    rw [show s52.pc = pcAt e 52 from H52.pc,pcAt,BitVec.add_assoc];rfl
  have cpu52 : cpuStep s52 (br 17 0 28 .BEQ) = {s52 with pc := pcAt e (if blocks8 (span m a) = 0 then 80 else 56)} := by
    change (if decide (s52.reg 17 = s52.reg 0) then {s52 with pc := s52.pc + (28#13).signExtend 64} else cpuAdvance s52 4) = _
    simp only [decide_eq_true_eq,flag52,taken52]
    split
    · rfl
    · exact congrArg (fun p => {s52 with pc := p}) (advanceAt (s := s52) H52.pc 4)
  obtain ⟨u52,step52,H56⟩ := branch (s := s52) H52 (by decide) (by decide) (br 17 0 28 .BEQ)
    (by cases a.preset <;> decide) (decode52 _ _ H52.board)
    (retireBeq _ s52 H52.agree H52.board 17 0 28 (by decide) (H52.even (by decide) (by decide))) rfl _ cpu52 rfl
  generalize pcAt e (if blocks8 (span m a) = 0 then 80 else 56) = pc52 at step52 H56
  let s56 := {s52 with pc := pc52}
  change Ready e a.preset (if blocks8 (span m a) = 0 then 80 else 56) u52 s56 at H56
  have rest : Runs e m a u52 s56 (loopLog e m a 0 (blocks8 (span m a))) := by
    cases eq : blocks8 (span m a) with
    | zero =>
      rw [ite_eq_left eq] at H56
      rw [loopLog]
      apply done ha he hit _ H56 (by rw [eq];exact pref)
    | succ n =>
      rw [ite_eq_right (by omega : ¬blocks8 (span m a) = 0)] at H56
      apply copyLoop ha he hit n 0 (by rw [eq,Nat.zero_add]) s56 H56 pref
      · simp (config := {decide := true}) only [s56, s52, s48, s44, s40, putOther, putSelf, regPC, keep, pr, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s56, s52, s48, s44, s40, putOther, putSelf, regPC, keep, out, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s56, s52, s48, s44, s40, putOther, putSelf, regPC, keep, eq, Nat.add_zero] <;> rfl
  exact step36.pre (step40.pre (step44.pre (step48.pre (step52.pre (rest)))))

private theorem subNat {x y : Nat} (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq : addr (x-y) + addr y = addr x := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (fun v => v - addr y) eq.symm).trans (BitVec.add_sub_cancel ..)

private theorem startBody (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e a.preset 0 u s0) (mem : s0.mem = m)
    (state : s0.reg 10 = addr a.state) (out : s0.reg 11 = addr a.list) :
    Runs e m a u s0 (footprint e m a) := by
  have h1 := he.order
  have al := he.stateAligned
  have hh : head a.preset%8 = 0 := by cases a.preset <;> decide
  unfold footprint
  obtain ⟨u0,step0,H4⟩ := setReg (s := s0) H0 (by decide) (by decide) (high 14 (head a.preset))
    (by cases a.preset <;> decide) (decode0 _ _ H0.board) (retireHigh 14 (head a.preset) _ _ H0.agree H0.board ) rfl
    14 ((upper (head a.preset) +++ 0#12).signExtend 64) (by decide) (rfl)
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  let s4 := cpuPut (cpuAdvance s0 4) 14 ((upper (head a.preset) +++ 0#12).signExtend 64)
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by decide) (alu 14 10 14 .ADD)
    (by cases a.preset <;> decide) (decode4 _ _ H4.board) (retireAdd _ _ H4.agree H4.board _ _ _) rfl
    14 (addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64) (by decide) (by change cpuPut _ 14 (s4.reg 10 + s4.reg 14) = _;simp (config := {decide := true}) only [s4, putOther, putSelf, regPC, state] <;> rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  let s8 := cpuPut (cpuAdvance s4 4) 14 (addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64)
  have inside8 : Inside a (a.state+(head a.preset+0)) 8 := (fixedInside he (by omega)).inside
  have val8 : u64At s8.mem (a.state+(head a.preset+0)+0) = prevOff m a := by
    change u64At s0.mem _ = _
    rw [mem];simp only [prevOff,Nat.add_assoc,Nat.add_zero]
  obtain ⟨u8,step8,H12⟩ := read (s := s8) ha H8 (by decide) (by decide)
    14 (a.state+(head a.preset+0)) 8 0 (inside8.fits he) (by omega) (dataRAM ha inside8) inside8.rd
    15 (by decide) (lower (head a.preset+0)) (by
      have t : s8.reg 14 = addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64 := by simp (config := {decide := true}) only [s8, s4, putOther, putSelf, regPC] <;> rfl
      rw [t,BitVec.add_assoc,combine _ 0 (by decide),← BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode8 _ _ H8.board)
  rw [val8] at step8 H12
  let s12 := cpuPut (cpuAdvance s8 4) 15 (addr (prevOff m a))
  have inside12 : Inside a (a.state) 8 := (fixedInside he (by omega)).inside
  have val12 : u64At s12.mem (a.state+0) = capacityAt m a := by
    change u64At s0.mem _ = _
    rw [mem];rfl
  obtain ⟨u12,step12,H16⟩ := read (s := s12) ha H12 (by decide) (by decide)
    10 (a.state) 8 0 (inside12.fits he) (by have := he.listAligned;omega) (dataRAM ha inside12) inside12.rd
    16 (by decide) 0 (by
      change s12.reg 10 + addr 0 = _
      simp (config := {decide := true}) only [s12, s8, s4, putOther, putSelf, regPC, state, ← BitVec.ofNat_add, Nat.add_zero] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode12 _ _ H12.board)
  rw [val12] at step12 H16
  let s16 := cpuPut (cpuAdvance s12 4) 16 (addr (capacityAt m a))
  have inside16 : Inside a (a.list+16) 8 := countInside he
  have val16 : u64At s16.mem (a.list+16+0) = count m a := by
    change u64At s0.mem _ = _
    rw [mem];rfl
  obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by decide)
    11 (a.list+16) 8 0 (inside16.fits he) (by have := he.listAligned;omega) (dataRAM ha inside16) inside16.rd
    6 (by decide) 16 (by
      change s16.reg 11 + addr 16 = _
      simp (config := {decide := true}) only [s16, s12, s8, s4, putOther, putSelf, regPC, out, ← BitVec.ofNat_add, Nat.add_zero] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode16 _ _ H16.board)
  rw [val16] at step16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 6 (addr (count m a))
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (alu 5 16 15 .SUB)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board) (retireSub _ _ H20.agree H20.board _ _ _) rfl
    5 (addr (capacityAt m a - prevOff m a)) (by decide) (by change cpuPut _ 5 (s20.reg 16 - s20.reg 15) = _;simp (config := {decide := true}) only [s20, s16, s12, s8, s4, putOther, putSelf, regPC, subNat h1] <;> rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 5 (addr (capacityAt m a - prevOff m a))
  obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by decide) (addi 17 0 48)
    (by cases a.preset <;> decide) (decode24 _ _ H24.board) (retireAddi _ _ H24.agree H24.board _ _ _) rfl
    17 (addr 48) (by decide) (rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 17 (addr 48)
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (mulInst)
    (by cases a.preset <;> decide) (decode28 _ _ H28.board) (retireMul _ _ H28.agree H28.board ) rfl
    17 (addr (span m a)) (by decide) (by
      change cpuPut (cpuAdvance s28 4) 17 (mult_to_bits_half (l := 64) .Signed .Signed (s28.reg 6) (s28.reg 17) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact]
      have eq : addr (count m a) * addr 48 = addr (span m a) := by
        unfold span
        rw [Nat.mul_comm,← BitVec.ofNat_mul]
      simp (config := {decide := true}) only [s28, s24, s20, putOther, putSelf, regPC, eq] <;> rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 17 (addr (span m a))
  have ub : capacityAt m a - prevOff m a < 2^64 := by have : capacityAt m a < 2^64 := UpdatePayloadExpectedWithdrawals.u64At_lt ..;omega
  have flag32 : (s32.reg 5).toNat < (s32.reg 17).toNat ↔ capacityAt m a - prevOff m a < span m a := by
    have room : s32.reg 5 = addr (capacityAt m a - prevOff m a) := by simp (config := {decide := true}) only [s32, s28, s24, putOther, putSelf, regPC] <;> rfl
    have nv : s32.reg 17 = addr (span m a) := by simp (config := {decide := true}) only [s32, putOther, putSelf, regPC] <;> rfl
    rw [room,nv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ub,Nat.mod_eq_of_lt (show span m a < 2^64 by have := spanBound he;omega)]
  have taken32 : s32.pc + (56#13).signExtend 64 = pcAt e 88 := by
    rw [show s32.pc = pcAt e 32 from H32.pc,pcAt,BitVec.add_assoc];rfl
  have cpu32 : cpuStep s32 (br 5 17 56 .BLTU) = {s32 with pc := pcAt e (if capacityAt m a - prevOff m a < span m a then 88 else 36)} := by
    change (if decide ((s32.reg 5).toNat < (s32.reg 17).toNat) then {s32 with pc := s32.pc + (56#13).signExtend 64} else cpuAdvance s32 4) = _
    simp only [decide_eq_true_eq,flag32,taken32]
    split
    · rfl
    · exact congrArg (fun p => {s32 with pc := p}) (advanceAt (s := s32) H32.pc 4)
  obtain ⟨u32,step32,H36⟩ := branch (s := s32) H32 (by decide) (by decide) (br 5 17 56 .BLTU)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board)
    (retireBltu _ s32 H32.agree H32.board 5 17 56
      (by change Sail.BitVec.access (s32.pc + (56#13).signExtend 64) 0 = 0#1;rw [taken32];exact pc_access_even e.base 96 88 H32.code.aligned H32.code.window.noWrap (by decide) (by decide))) rfl _ cpu32 rfl
  generalize pcAt e (if capacityAt m a - prevOff m a < span m a then 88 else 36) = pc32 at step32 H36
  let s36 := {s32 with pc := pc32}
  change Ready e a.preset (if capacityAt m a - prevOff m a < span m a then 88 else 36) u32 s36 at H36
  by_cases bad : capacityAt m a - prevOff m a < span m a
  · rw [ite_eq_left bad] at H36 ⊢
    have ok : Post m a 1 s36.mem := by
      change Post m a 1 s0.mem
      rw [mem];exact postError (by unfold sufficient;omega)
    have rest := finish1 ha _ H36 ok
    exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (rest)))))))))
  rw [ite_eq_right bad] at H36 ⊢
  have hit : sufficient m a := by unfold sufficient;omega
  have rest : Runs e m a u32 s36 (copyLog e m a) := by
    apply copy ha he hit _ H36 mem
    · simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
    · simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, out] <;> rfl
    · simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
    · simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
    · simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
    · simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
  exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (rest)))))))))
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
  have arg1 : s0.reg 11 = addr a.list := h.argRegs 1 (by simp [argsList])
  have run := startBody ha he s0 H0 mem arg0 arg1
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_update_payload_expected_withdrawals
