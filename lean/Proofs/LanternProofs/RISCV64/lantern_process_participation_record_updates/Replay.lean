import LanternProofs.RISCV64.lantern_process_participation_record_updates.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_process_participation_record_updates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ParticipationRecordUpdates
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
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 28 → r ≠ 29 → r ≠ 13 → r ≠ 17 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 136)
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
    (even : k%2 = 0) (lim : k+4 ≤ 136)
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


private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 136)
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
    (evenK : k%2 = 0) (lim : k+4 ≤ 136)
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



def endLog (e : Env) (a : Args) := writeLog e 116 (a.out) :: quiet e 120 :: quiet e 124 ::
    []


def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) : Nat → List Event
  | 0 => endLog e a
  | n+1 => readLog e 92 (curr m a+j) ::
    writeLog e 96 (prev m a+j) :: quiet e 100 :: quiet e 104 :: quiet e 108 ::
    quiet e 112 :: loopLog e m a (j+8) n

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  writeLog e 68 (prevCount a) :: writeLog e 72 (currCount a) :: quiet e 76 ::
    quiet e 80 :: quiet e 84 :: quiet e 88 :: loopLog e m a 0 (blocks8 (span m a))

def missLog (e : Env) := [quiet e 128,quiet e 132]

def roomLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 64 :: if currOff m a - prevOff m a < span m a then missLog e else copyLog e m a

def scanLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => roomLog e m a
  | n+1 => readLog e 44 (curr m a+pos m a i) ::
    quiet e 48 :: quiet e 52 :: quiet e 56 :: quiet e 60 ::
    scanLog e m a (i+1) n

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 4 :: readLog e 8 (a.state+head a.preset) :: readLog e 12 (a.state+head a.preset+16) ::
    readLog e 16 (a.state+head a.preset+24) :: quiet e 20 :: quiet e 24 :: quiet e 28 ::
    quiet e 32 :: quiet e 36 :: quiet e 40 :: scanLog e m a 0 (count m a)

private theorem finish1 (ha : admitted e m a)
    (s128 : CPU) (H128 : Ready e a.preset 128 u s128)
    (ok : Post m a 1 s128.mem) : Runs e m a u s128 [quiet e 128,quiet e 132] := by
  obtain ⟨u128,step128,H132⟩ := setReg (s := s128) H128 (by decide) (by decide) (addi 10 0 1)
    (by cases a.preset <;> decide) (decode128 _ _ H128.board) (retireAddi _ _ H128.agree H128.board _ _ _) rfl
    10 (1) (by decide) (rfl)
    (ev := quiet e 128) (Event.mk.injEq .. |>.mpr ⟨H128.pc,H128.sp,rfl,rfl⟩)
  let s132 := cpuPut (cpuAdvance s128 4) 10 (1)
  exact step128.pre (closeWide ha H132 ok
    (by decide) (by decide) (by cases a.preset <;> decide) (decode132 _ _ H132.board))

private theorem finish0 (ha : admitted e m a)
    (s120 : CPU) (H120 : Ready e a.preset 120 u s120)
    (ok : Post m a 0 s120.mem) : Runs e m a u s120 [quiet e 120,quiet e 124] := by
  obtain ⟨u120,step120,H124⟩ := setReg (s := s120) H120 (by decide) (by decide) (addi 10 0 0)
    (by cases a.preset <;> decide) (decode120 _ _ H120.board) (retireAddi _ _ H120.agree H120.board _ _ _) rfl
    10 (0) (by decide) (rfl)
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  let s124 := cpuPut (cpuAdvance s120 4) 10 (0)
  exact step120.pre (closeWide ha H124 ok
    (by decide) (by decide) (by cases a.preset <;> decide) (decode124 _ _ H124.board))
private theorem predecessor (n : Nat) : addr (n+1) - 1 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel ..

private theorem nz {n : Nat} (h : n < 2^64) : addr n ≠ 0 ↔ n ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,show (0 : Addr).toNat = 0 from rfl]

private theorem keep (s : CPU) (b : Lantern.Reference.Memory) (r : Reg) :
    ({cpuAdvance s 4 with mem := b} : CPU).reg r = s.reg r := rfl


private theorem stateRAM (ha : admitted e m a) {x : Nat} (h : Inside a x 8) :
    RAMWindow (addr x) 8 := by
  unfold Inside at h
  rw [show addr x = addr a.state + addr (x-a.state) by rw [← BitVec.ofNat_add,Nat.add_sub_of_le h.1]]
  exact ha.2.2.1.offset (by omega)

private theorem done (ha : admitted e m a) (he : Entry m a) (hit : sufficient m a)
    (s116 : CPU) (H116 : Ready e a.preset 116 u s116)
    (pref : Prefix m a (8*blocks8 (span m a)) s116.mem)
    (out : s116.reg 13 = addr a.out) : Runs e m a u s116 (endLog e a) := by
  obtain ⟨u116,step116,H120,w⟩ := write ha H116 (by decide) (by decide) 0 13 0 a.out 0
    (by change s116.reg 13 + 0#64 = _;rw [out,BitVec.add_zero]) rfl he.outFits he.outAligned
    ha.2.2.2 (by decide) (fun _ h => .inl h)
    (by cases a.preset <;> decide) (decode116 _ _ H116.board)
  exact step116.pre (finish0 ha _ H120 (pref.finish he hit (ParticipationRecordUpdates.words he) w))

private theorem copyLoop (ha : admitted e m a) (he : Entry m a) (hit : sufficient m a)
    (n j : Nat) (lim : j+8*(n+1) = 8*blocks8 (span m a))
    (s92 : CPU) (H92 : Ready e a.preset 92 u s92)
    (pref : Prefix m a j s92.mem)
    (ptr : s92.reg 15 = addr (prev m a+j)) (src : s92.reg 5 = addr (curr m a+j))
    (cnt : s92.reg 17 = addr (n+1))
    (out : s92.reg 13 = addr a.out) :
    Runs e m a u s92 (loopLog e m a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j u s92 with
  | ind n ih =>
  rw [loopLog]
  have h := bounds he hit
  have inside : Inside a (curr m a+j) 8 := currInside h (by omega)
  have dst : Inside a (prev m a+j) 8 := prevInside h (by omega)
  have al : (curr m a+j)%8 = 0 ∧ (prev m a+j)%8 = 0 := by
    have := he.stateAligned
    have := he.currAligned
    have := he.prevAligned
    unfold curr prev
    omega
  obtain ⟨u92,step92,H96⟩ := read (s := s92) ha H92 (by decide) (by decide)
    5 (curr m a+j) 8 0 (inside.fits he) al.1 (stateRAM ha inside) inside.rd 7 (by decide) 0
    (by change s92.reg 5 + 0#64 = _;rw [src,BitVec.add_zero];rfl)
    (by decide) (by cases a.preset <;> decide) (decode92 _ _ H92.board)
  let s96 := cpuPut (cpuAdvance s92 4) 7 (addr (u64At s92.mem (curr m a+j)))
  obtain ⟨u96,step96,H100,w96⟩ := write (s := s96) ha H96 (by decide) (by decide)
    7 15 (0) (prev m a+j) (u64At s92.mem (curr m a+j)) (by change s96.reg 15 + 0#64 = _;simp (config := {decide := true}) only [s96, putOther, putSelf, regPC, ptr, BitVec.add_zero] <;> rfl) (by simp (config := {decide := true}) only [s96, putOther, putSelf, regPC] <;> rfl) (dst.fits he)
    (al.2) (stateRAM ha dst) (ParticipationRecordUpdates.u64At_lt ..)
    dst.wr (by cases a.preset <;> decide) (decode96 _ _ H96.board)
  let s100 := {cpuAdvance s96 4 with mem := store64Mem s96.mem (addr (prev m a+j)) (addr (u64At s92.mem (curr m a+j)))}
  have next := pref.copyWord h (by omega) w96
  obtain ⟨u100,step100,H104⟩ := setReg (s := s100) H100 (by decide) (by decide) (addi 15 15 8)
    (by cases a.preset <;> decide) (decode100 _ _ H100.board) (retireAddi _ _ H100.agree H100.board _ _ _) rfl
    15 (addr (prev m a+j+8)) (by decide) (by
      have h : s100.reg 15 = addr (prev m a+j) := by simp (config := {decide := true}) only [s100, s96, putOther, putSelf, regPC, keep, ptr] <;> rfl
      change cpuPut _ 15 (s100.reg 15 + addr 8) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 15 (addr (prev m a+j+8))
  obtain ⟨u104,step104,H108⟩ := setReg (s := s104) H104 (by decide) (by decide) (addi 5 5 8)
    (by cases a.preset <;> decide) (decode104 _ _ H104.board) (retireAddi _ _ H104.agree H104.board _ _ _) rfl
    5 (addr (curr m a+j+8)) (by decide) (by
      have h : s104.reg 5 = addr (curr m a+j) := by simp (config := {decide := true}) only [s104, s100, s96, putOther, putSelf, regPC, keep, src] <;> rfl
      change cpuPut _ 5 (s104.reg 5 + addr 8) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  let s108 := cpuPut (cpuAdvance s104 4) 5 (addr (curr m a+j+8))
  obtain ⟨u108,step108,H112⟩ := setReg (s := s108) H108 (by decide) (by decide) (addi 17 17 (-1))
    (by cases a.preset <;> decide) (decode108 _ _ H108.board) (retireAddi _ _ H108.agree H108.board _ _ _) rfl
    17 (addr n) (by decide) (by change cpuPut _ 17 (s108.reg 17 + (-1 : Addr)) = _;rw [← predecessor n,BitVec.sub_eq_add_neg];simp (config := {decide := true}) only [s108, s104, s100, s96, putOther, putSelf, regPC, cnt, keep] <;> rfl)
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 17 (addr n)
  have flag112 : s112.reg 17 ≠ s112.reg 0 ↔ addr n ≠ 0 := by
    simp (config := {decide := true}) only [s112, putOther, putSelf, regPC, CPU.reg] <;> rfl
  have taken112 : s112.pc + (8172#13).signExtend 64 = pcAt e 92 := by
    rw [show s112.pc = pcAt e 112 from H112.pc,pcAt,BitVec.add_assoc];rfl
  have cpu112 : cpuStep s112 (br 17 0 8172 .BNE) = {s112 with pc := pcAt e (if addr n ≠ 0 then 92 else 116)} := by
    change (if decide (s112.reg 17 ≠ s112.reg 0) then {s112 with pc := s112.pc + (8172#13).signExtend 64} else cpuAdvance s112 4) = _
    simp only [decide_eq_true_eq,flag112,taken112]
    split
    · rfl
    · exact congrArg (fun p => {s112 with pc := p}) (advanceAt (s := s112) H112.pc 4)
  obtain ⟨u112,step112,H116⟩ := branch (s := s112) H112 (by decide) (by decide) (br 17 0 8172 .BNE)
    (by cases a.preset <;> decide) (decode112 _ _ H112.board)
    (retireBne _ s112 H112.agree H112.board 17 0 8172 (by decide) (H112.even (by decide) (by decide))) rfl _ cpu112 rfl
  generalize pcAt e (if addr n ≠ 0 then 92 else 116) = pc112 at step112 H116
  let s116 := {s112 with pc := pc112}
  change Ready e a.preset (if addr n ≠ 0 then 92 else 116) u112 s116 at H116
  have rest : Runs e m a u112 s116 (loopLog e m a (j+8) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)] at H116
      rw [loopLog]
      apply done ha he hit _ H116 (by rw [← lim];exact next)
      · simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, putOther, putSelf, regPC, keep, out] <;> rfl
    | succ k =>
      have ub := spanBound he
      unfold blocks8 at lim
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))] at H116
      apply ih k (by omega) (j+8) (by unfold blocks8;omega) s116 H116 next
      · simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, putOther, putSelf, regPC, keep, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, putOther, putSelf, regPC, keep, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, putOther, putSelf, regPC, keep, cnt] <;> rfl
      · simp (config := {decide := true}) only [s116, s112, s108, s104, s100, s96, putOther, putSelf, regPC, keep, out] <;> rfl
  exact step92.pre (step96.pre (step100.pre (step104.pre (step108.pre (step112.pre (rest))))))

private theorem combine (p : Preset) (d : Nat)
    (hd : d = 0 ∨ d = 8 ∨ d = 16 ∨ d = 24 ∨ d = 160) :
    ((upper (head p) +++ 0#12).signExtend 64) + (lower (head p+d)).signExtend 64 =
      addr (head p+d) := by
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> cases p <;> rfl

private theorem copy (ha : admitted e m a) (he : Entry m a) (hit : sufficient m a)
    (s68 : CPU) (H68 : Ready e a.preset 68 u s68) (mem : s68.mem = m)
    (state : s68.reg 10 = addr a.state) (out : s68.reg 13 = addr a.out)
    (base : s68.reg 14 = addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64)
    (pr : s68.reg 15 = addr (prevOff m a)) (cu : s68.reg 16 = addr (curr m a))
    (nc : s68.reg 17 = addr (count m a)) (nv : s68.reg 29 = addr (span m a)) :
    Runs e m a u s68 (copyLog e m a) := by
  unfold copyLog
  have ub := spanBound he
  have pi : Inside a (prevCount a) 8 := fixedInside he (by unfold prevCount;omega)
  have ci : Inside a (currCount a) 8 := fixedInside he (by unfold currCount;omega)
  have al := he.stateAligned
  have hh : head a.preset % 8 = 0 := by cases a.preset <;> decide
  obtain ⟨u68,step68,H72,w68⟩ := write (s := s68) ha H68 (by decide) (by decide)
    17 14 (lower (head a.preset+8)) (prevCount a) (count m a) (by
      have ptr : s68.reg 14 = _ := base
      rw [ptr,BitVec.add_assoc,combine _ 8 (by decide),← BitVec.ofNat_add]
      unfold prevCount;rw [Nat.add_assoc]) (nc) (pi.fits he)
    (by unfold prevCount;omega) (stateRAM ha pi) (ParticipationRecordUpdates.u64At_lt ..)
    pi.wr (by cases a.preset <;> decide) (decode68 _ _ H68.board)
  let s72 := {cpuAdvance s68 4 with mem := store64Mem s68.mem (addr (prevCount a)) (addr (count m a))}
  obtain ⟨u72,step72,H76,w72⟩ := write (s := s72) ha H72 (by decide) (by decide)
    0 14 (lower (head a.preset+24)) (currCount a) (0) (by
      have ptr : s72.reg 14 = _ := show s72.reg 14 = s68.reg 14 from rfl
      rw [ptr,base,BitVec.add_assoc,combine _ 24 (by decide),← BitVec.ofNat_add]
      unfold currCount;rw [Nat.add_assoc]) (rfl) (ci.fits he)
    (by unfold currCount;omega) (stateRAM ha ci) (by decide)
    ci.wr (by cases a.preset <;> decide) (decode72 _ _ H72.board)
  let s76 := {cpuAdvance s72 4 with mem := store64Mem s72.mem (addr (currCount a)) (addr (0))}
  change Write s68.mem (prevCount a) (count m a) s72.mem at w68
  rw [mem] at w68
  have pref := start he w68 w72
  obtain ⟨u76,step76,H80⟩ := setReg (s := s76) H76 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by cases a.preset <;> decide) (decode76 _ _ H76.board) (retireAdd _ _ H76.agree H76.board _ _ _) rfl
    15 (addr (prev m a)) (by decide) (by change cpuPut _ 15 (s76.reg 10 + s76.reg 15) = _;simp (config := {decide := true}) only [s76, s72, putOther, putSelf, regPC, keep, state, pr, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 15 (addr (prev m a))
  obtain ⟨u80,step80,H84⟩ := setReg (s := s80) H80 (by decide) (by decide) (lantern_store_size.shift 17 29 3 .SRLI)
    (by cases a.preset <;> decide) (decode80 _ _ H80.board) (retireSrl _ _ H80.agree H80.board _ _ _) rfl
    17 (addr (blocks8 (span m a))) (by decide) (by
      have t : s80.reg 29 = addr (span m a) := by simp (config := {decide := true}) only [s80, s76, s72, putOther, putSelf, regPC, keep, nv] <;> rfl
      change cpuPut _ 17 (s80.reg 29 >>> 3) = _
      have eq : addr (span m a) >>> 3 = addr (blocks8 (span m a)) := by
        apply BitVec.eq_of_toNat_eq
        have := he.aligned
        simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show span m a < 2^64 by omega),Nat.shiftRight_eq_div_pow,blocks8]
        rw [Nat.mod_eq_of_lt (show (span m a+7)/8 < 2^64 by omega)]
        omega
      rw [t,eq])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s80 4) 17 (addr (blocks8 (span m a)))
  obtain ⟨u84,step84,H88⟩ := setReg (s := s84) H84 (by decide) (by decide) (addi 5 16 0)
    (by cases a.preset <;> decide) (decode84 _ _ H84.board) (retireAddi _ _ H84.agree H84.board _ _ _) rfl
    5 (addr (curr m a)) (by decide) (by change cpuPut _ 5 (s84.reg 16 + 0#64) = _;simp (config := {decide := true}) only [s84, s80, s76, s72, putOther, putSelf, regPC, keep, cu, BitVec.add_zero] <;> rfl)
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 5 (addr (curr m a))
  have flag88 : s88.reg 17 = s88.reg 0 ↔ blocks8 (span m a) = 0 := by
    have cn : s88.reg 17 = addr (blocks8 (span m a)) := by simp (config := {decide := true}) only [s88, s84, putOther, putSelf, regPC] <;> rfl
    change s88.reg 17 = 0 ↔ _
    rw [cn,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show blocks8 (span m a) < 2^64 by unfold blocks8;omega)]
    rfl
  have taken88 : s88.pc + (28#13).signExtend 64 = pcAt e 116 := by
    rw [show s88.pc = pcAt e 88 from H88.pc,pcAt,BitVec.add_assoc];rfl
  have cpu88 : cpuStep s88 (br 17 0 28 .BEQ) = {s88 with pc := pcAt e (if blocks8 (span m a) = 0 then 116 else 92)} := by
    change (if decide (s88.reg 17 = s88.reg 0) then {s88 with pc := s88.pc + (28#13).signExtend 64} else cpuAdvance s88 4) = _
    simp only [decide_eq_true_eq,flag88,taken88]
    split
    · rfl
    · exact congrArg (fun p => {s88 with pc := p}) (advanceAt (s := s88) H88.pc 4)
  obtain ⟨u88,step88,H92⟩ := branch (s := s88) H88 (by decide) (by decide) (br 17 0 28 .BEQ)
    (by cases a.preset <;> decide) (decode88 _ _ H88.board)
    (retireBeq _ s88 H88.agree H88.board 17 0 28 (by decide) (H88.even (by decide) (by decide))) rfl _ cpu88 rfl
  generalize pcAt e (if blocks8 (span m a) = 0 then 116 else 92) = pc88 at step88 H92
  let s92 := {s88 with pc := pc88}
  change Ready e a.preset (if blocks8 (span m a) = 0 then 116 else 92) u88 s92 at H92
  have rest : Runs e m a u88 s92 (loopLog e m a 0 (blocks8 (span m a))) := by
    cases eq : blocks8 (span m a) with
    | zero =>
      rw [ite_eq_left eq] at H92
      rw [loopLog]
      apply done ha he hit _ H92 (by rw [eq];exact pref)
      · simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, keep, out] <;> rfl
    | succ n =>
      rw [ite_eq_right (by omega : ¬blocks8 (span m a) = 0)] at H92
      apply copyLoop ha he hit n 0 (by rw [eq,Nat.zero_add]) s92 H92 pref
      · simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, keep, pr, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, keep, cu, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, keep, eq, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s92, s88, s84, s80, s76, s72, putOther, putSelf, regPC, keep, out, Nat.add_zero] <;> rfl
  exact step68.pre (step72.pre (step76.pre (step80.pre (step84.pre (step88.pre (rest))))))

private theorem commit (ha : admitted e m a) (he : Entry m a)
    (s64 : CPU) (H64 : Ready e a.preset 64 u s64) (mem : s64.mem = m)
    (state : s64.reg 10 = addr a.state) (out : s64.reg 13 = addr a.out)
    (base : s64.reg 14 = addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64)
    (pr : s64.reg 15 = addr (prevOff m a)) (cu : s64.reg 16 = addr (curr m a))
    (nc : s64.reg 17 = addr (count m a)) (room : s64.reg 5 = addr (currOff m a - prevOff m a))
    (nv : s64.reg 29 = addr (span m a)) :
    Runs e m a u s64 (roomLog e m a) := by
  have ub : currOff m a - prevOff m a < 2^64 := by
    have : currOff m a < 2^64 := ParticipationRecordUpdates.u64At_lt ..
    omega
  unfold roomLog
  have flag64 : (s64.reg 5).toNat < (s64.reg 29).toNat ↔ currOff m a - prevOff m a < span m a := by
    rw [room,nv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ub,Nat.mod_eq_of_lt (show span m a < 2^64 by have := spanBound he;omega)]
  have taken64 : s64.pc + (64#13).signExtend 64 = pcAt e 128 := by
    rw [show s64.pc = pcAt e 64 from H64.pc,pcAt,BitVec.add_assoc];rfl
  have cpu64 : cpuStep s64 (br 5 29 64 .BLTU) = {s64 with pc := pcAt e (if currOff m a - prevOff m a < span m a then 128 else 68)} := by
    change (if decide ((s64.reg 5).toNat < (s64.reg 29).toNat) then {s64 with pc := s64.pc + (64#13).signExtend 64} else cpuAdvance s64 4) = _
    simp only [decide_eq_true_eq,flag64,taken64]
    split
    · rfl
    · exact congrArg (fun p => {s64 with pc := p}) (advanceAt (s := s64) H64.pc 4)
  obtain ⟨u64,step64,H68⟩ := branch (s := s64) H64 (by decide) (by decide) (br 5 29 64 .BLTU)
    (by cases a.preset <;> decide) (decode64 _ _ H64.board)
    (retireBltu _ s64 H64.agree H64.board 5 29 64
      (by change Sail.BitVec.access (s64.pc + (64#13).signExtend 64) 0 = 0#1;rw [taken64];exact pc_access_even e.base 136 128 H64.code.aligned H64.code.window.noWrap (by decide) (by decide))) rfl _ cpu64 rfl
  generalize pcAt e (if currOff m a - prevOff m a < span m a then 128 else 68) = pc64 at step64 H68
  let s68 := {s64 with pc := pc64}
  change Ready e a.preset (if currOff m a - prevOff m a < span m a then 128 else 68) u64 s68 at H68
  by_cases bad : currOff m a - prevOff m a < span m a
  · rw [ite_eq_left bad] at H68 ⊢
    have ok : Post m a 1 s68.mem := by
      change Post m a 1 s64.mem
      rw [mem];exact postError (by unfold sufficient;omega)
    exact step64.pre (finish1 ha _ H68 ok)
  rw [ite_eq_right bad] at H68 ⊢
  have rest : Runs e m a u64 s68 (copyLog e m a) := by
    apply copy ha he (by unfold sufficient;omega) _ H68 mem state out base pr cu nc nv
  exact step64.pre rest

private theorem scan (ha : admitted e m a) (he : Entry m a)
    (n i : Nat) (lim : i+(n+1) = count m a)
    (s44 : CPU) (H44 : Ready e a.preset 44 u s44) (mem : s44.mem = m)
    (state : s44.reg 10 = addr a.state) (out : s44.reg 13 = addr a.out)
    (base : s44.reg 14 = addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64)
    (pr : s44.reg 15 = addr (prevOff m a)) (cu : s44.reg 16 = addr (curr m a))
    (nc : s44.reg 17 = addr (count m a)) (room : s44.reg 5 = addr (currOff m a - prevOff m a))
    (src : s44.reg 28 = addr (curr m a + pos m a i))
    (acc : s44.reg 29 = addr (pos m a i)) (cnt : s44.reg 6 = addr (n+1)) :
    Runs e m a u s44 (scanLog e m a i (n+1)) := by
  induction n using Nat.strongRecOn generalizing i u s44 with
  | ind n ih =>
  rw [scanLog]
  have inside := posInside he (i := i) (by omega)
  have al : (curr m a + pos m a i)%8 = 0 := by
    have := he.stateAligned
    have := he.currAligned
    have := (he.valid i (by omega)).1
    unfold curr
    omega
  obtain ⟨u44,step44,H48⟩ := read (s := s44) ha H44 (by decide) (by decide)
    28 (curr m a+pos m a i) 8 0 (inside.fits he) al (stateRAM ha inside) inside.rd 7 (by decide) 0
    (by change s44.reg 28 + 0#64 = _;rw [src,BitVec.add_zero];rfl)
    (by decide) (by cases a.preset <;> decide) (decode44 _ _ H44.board)
  simp only [Nat.add_zero] at step44 H48
  let s48 := cpuPut (cpuAdvance s44 4) 7 (addr (u64At s44.mem (curr m a+pos m a i)))
  obtain ⟨u48,step48,H52⟩ := setReg (s := s48) H48 (by decide) (by decide) (alu 28 28 7 .ADD)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board) (retireAdd _ _ H48.agree H48.board _ _ _) rfl
    28 (addr (curr m a+pos m a (i+1))) (by decide) (by change cpuPut _ 28 (s48.reg 28 + s48.reg 7) = _;simp (config := {decide := true}) only [s48, putOther, putSelf, regPC, src, mem, next, ← BitVec.ofNat_add, Nat.add_assoc] <;> rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s52 := cpuPut (cpuAdvance s48 4) 28 (addr (curr m a+pos m a (i+1)))
  obtain ⟨u52,step52,H56⟩ := setReg (s := s52) H52 (by decide) (by decide) (alu 29 29 7 .ADD)
    (by cases a.preset <;> decide) (decode52 _ _ H52.board) (retireAdd _ _ H52.agree H52.board _ _ _) rfl
    29 (addr (pos m a (i+1))) (by decide) (by change cpuPut _ 29 (s52.reg 29 + s52.reg 7) = _;simp (config := {decide := true}) only [s52, s48, putOther, putSelf, regPC, acc, mem, next, ← BitVec.ofNat_add, Nat.add_assoc] <;> rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 29 (addr (pos m a (i+1)))
  obtain ⟨u56,step56,H60⟩ := setReg (s := s56) H56 (by decide) (by decide) (addi 6 6 (-1))
    (by cases a.preset <;> decide) (decode56 _ _ H56.board) (retireAddi _ _ H56.agree H56.board _ _ _) rfl
    6 (addr n) (by decide) (by change cpuPut _ 6 (s56.reg 6 + (-1 : Addr)) = _;rw [← predecessor n,BitVec.sub_eq_add_neg];simp (config := {decide := true}) only [s56, s52, s48, putOther, putSelf, regPC, cnt, keep] <;> rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 6 (addr n)
  have flag60 : s60.reg 6 ≠ s60.reg 0 ↔ addr n ≠ 0 := by
    simp (config := {decide := true}) only [s60, putOther, putSelf, regPC, CPU.reg] <;> rfl
  have taken60 : s60.pc + (8176#13).signExtend 64 = pcAt e 44 := by
    rw [show s60.pc = pcAt e 60 from H60.pc,pcAt,BitVec.add_assoc];rfl
  have cpu60 : cpuStep s60 (br 6 0 8176 .BNE) = {s60 with pc := pcAt e (if addr n ≠ 0 then 44 else 64)} := by
    change (if decide (s60.reg 6 ≠ s60.reg 0) then {s60 with pc := s60.pc + (8176#13).signExtend 64} else cpuAdvance s60 4) = _
    simp only [decide_eq_true_eq,flag60,taken60]
    split
    · rfl
    · exact congrArg (fun p => {s60 with pc := p}) (advanceAt (s := s60) H60.pc 4)
  obtain ⟨u60,step60,H64⟩ := branch (s := s60) H60 (by decide) (by decide) (br 6 0 8176 .BNE)
    (by cases a.preset <;> decide) (decode60 _ _ H60.board)
    (retireBne _ s60 H60.agree H60.board 6 0 8176 (by decide) (H60.even (by decide) (by decide))) rfl _ cpu60 rfl
  generalize pcAt e (if addr n ≠ 0 then 44 else 64) = pc60 at step60 H64
  let s64 := {s60 with pc := pc60}
  change Ready e a.preset (if addr n ≠ 0 then 44 else 64) u60 s64 at H64
  have rest : Runs e m a u60 s64 (scanLog e m a (i+1) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)] at H64
      rw [scanLog]
      apply commit ha he _ H64 mem
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, state] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, out] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, base] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, pr] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, cu] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, nc] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, room] <;> rfl
      · have eq : span m a = pos m a (i+1) := by unfold span;rw [← lim]
        simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, eq] <;> rfl
    | succ k =>
      have ub := countBound m a
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))] at H64
      apply ih k (by omega) (i+1) (by omega) s64 H64 mem
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, state] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, out] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, base] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, pr] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, cu] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, nc] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, room] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, src] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, acc] <;> rfl
      · simp (config := {decide := true}) only [s64, s60, s56, s52, s48, putOther, putSelf, regPC, cnt] <;> rfl
  have q60 := step60.pre rest
  have q56 := step56.pre q60
  have q52 := step52.pre q56
  have q48 := step48.pre q52
  exact step44.pre q48

private theorem subNat {x y : Nat} (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq : addr (x-y) + addr y = addr x := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (fun v => v - addr y) eq.symm).trans (BitVec.add_sub_cancel ..)

private theorem startBody (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e a.preset 0 u s0) (mem : s0.mem = m)
    (state : s0.reg 10 = addr a.state) (out : s0.reg 13 = addr a.out) :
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
  have inside8 : Inside a (a.state+(head a.preset+0)) 8 := fixedInside he (by omega)
  have val8 : u64At s8.mem (a.state+(head a.preset+0)+0) = prevOff m a := by
    change u64At s0.mem _ = _
    rw [mem];simp only [prevOff,Nat.add_assoc,Nat.add_zero]
  obtain ⟨u8,step8,H12⟩ := read (s := s8) ha H8 (by decide) (by decide)
    14 (a.state+(head a.preset+0)) 8 0 (inside8.fits he) (by omega) (stateRAM ha inside8) inside8.rd
    15 (by decide) (lower (head a.preset+0)) (by
      have t : s8.reg 14 = addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64 := by simp (config := {decide := true}) only [s8, s4, putOther, putSelf, regPC] <;> rfl
      rw [t,BitVec.add_assoc,combine _ 0 (by decide),← BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode8 _ _ H8.board)
  rw [val8] at step8 H12
  let s12 := cpuPut (cpuAdvance s8 4) 15 (addr (prevOff m a))
  have inside12 : Inside a (a.state+(head a.preset+16)) 8 := fixedInside he (by omega)
  have val12 : u64At s12.mem (a.state+(head a.preset+16)+0) = currOff m a := by
    change u64At s0.mem _ = _
    rw [mem];simp only [currOff,Nat.add_assoc,Nat.add_zero]
  obtain ⟨u12,step12,H16⟩ := read (s := s12) ha H12 (by decide) (by decide)
    14 (a.state+(head a.preset+16)) 8 0 (inside12.fits he) (by omega) (stateRAM ha inside12) inside12.rd
    16 (by decide) (lower (head a.preset+16)) (by
      have t : s12.reg 14 = addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64 := by simp (config := {decide := true}) only [s12, s8, s4, putOther, putSelf, regPC] <;> rfl
      rw [t,BitVec.add_assoc,combine _ 16 (by decide),← BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode12 _ _ H12.board)
  rw [val12] at step12 H16
  let s16 := cpuPut (cpuAdvance s12 4) 16 (addr (currOff m a))
  have inside16 : Inside a (a.state+(head a.preset+24)) 8 := fixedInside he (by omega)
  have val16 : u64At s16.mem (a.state+(head a.preset+24)+0) = count m a := by
    change u64At s0.mem _ = _
    rw [mem];simp only [count,Nat.add_assoc,Nat.add_zero]
  obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by decide)
    14 (a.state+(head a.preset+24)) 8 0 (inside16.fits he) (by omega) (stateRAM ha inside16) inside16.rd
    17 (by decide) (lower (head a.preset+24)) (by
      have t : s16.reg 14 = addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64 := by simp (config := {decide := true}) only [s16, s12, s8, s4, putOther, putSelf, regPC] <;> rfl
      rw [t,BitVec.add_assoc,combine _ 24 (by decide),← BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode16 _ _ H16.board)
  rw [val16] at step16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 17 (addr (count m a))
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (alu 5 16 15 .SUB)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board) (retireSub _ _ H20.agree H20.board _ _ _) rfl
    5 (addr (currOff m a - prevOff m a)) (by decide) (by change cpuPut _ 5 (s20.reg 16 - s20.reg 15) = _;simp (config := {decide := true}) only [s20, s16, s12, s8, s4, putOther, putSelf, regPC, subNat h1] <;> rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 5 (addr (currOff m a - prevOff m a))
  obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by decide) (alu 16 10 16 .ADD)
    (by cases a.preset <;> decide) (decode24 _ _ H24.board) (retireAdd _ _ H24.agree H24.board _ _ _) rfl
    16 (addr (curr m a)) (by decide) (by change cpuPut _ 16 (s24.reg 10 + s24.reg 16) = _;simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state, curr, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 16 (addr (curr m a))
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (addi 28 16 0)
    (by cases a.preset <;> decide) (decode28 _ _ H28.board) (retireAddi _ _ H28.agree H28.board _ _ _) rfl
    28 (addr (curr m a)) (by decide) (by change cpuPut _ 28 (s28.reg 16 + 0#64) = _;simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, BitVec.add_zero] <;> rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 28 (addr (curr m a))
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (addi 6 17 0)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireAddi _ _ H32.agree H32.board _ _ _) rfl
    6 (addr (count m a)) (by decide) (by change cpuPut _ 6 (s32.reg 17 + 0#64) = _;simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, BitVec.add_zero] <;> rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 6 (addr (count m a))
  obtain ⟨u36,step36,H40⟩ := setReg (s := s36) H36 (by decide) (by decide) (addi 29 0 0)
    (by cases a.preset <;> decide) (decode36 _ _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _) rfl
    29 (0) (by decide) (rfl)
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  let s40 := cpuPut (cpuAdvance s36 4) 29 (0)
  have flag40 : s40.reg 6 = s40.reg 0 ↔ count m a = 0 := by
    have cn : s40.reg 6 = addr (count m a) := by simp (config := {decide := true}) only [s40, s36, putOther, putSelf, regPC] <;> rfl
    change s40.reg 6 = 0 ↔ _
    rw [cn,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (countBound m a)]
    rfl
  have taken40 : s40.pc + (24#13).signExtend 64 = pcAt e 64 := by
    rw [show s40.pc = pcAt e 40 from H40.pc,pcAt,BitVec.add_assoc];rfl
  have cpu40 : cpuStep s40 (br 6 0 24 .BEQ) = {s40 with pc := pcAt e (if count m a = 0 then 64 else 44)} := by
    change (if decide (s40.reg 6 = s40.reg 0) then {s40 with pc := s40.pc + (24#13).signExtend 64} else cpuAdvance s40 4) = _
    simp only [decide_eq_true_eq,flag40,taken40]
    split
    · rfl
    · exact congrArg (fun p => {s40 with pc := p}) (advanceAt (s := s40) H40.pc 4)
  obtain ⟨u40,step40,H44⟩ := branch (s := s40) H40 (by decide) (by decide) (br 6 0 24 .BEQ)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board)
    (retireBeq _ s40 H40.agree H40.board 6 0 24 (by decide) (H40.even (by decide) (by decide))) rfl _ cpu40 rfl
  generalize pcAt e (if count m a = 0 then 64 else 44) = pc40 at step40 H44
  let s44 := {s40 with pc := pc40}
  change Ready e a.preset (if count m a = 0 then 64 else 44) u40 s44 at H44
  have z : pos m a 0 = 0 := by unfold pos;rfl
  have rest : Runs e m a u40 s44 (scanLog e m a 0 (count m a)) := by
    cases eq : count m a with
    | zero =>
      rw [ite_eq_left eq] at H44
      rw [scanLog]
      apply commit ha he _ H44 mem
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, out] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, span, eq, z] <;> rfl
    | succ n =>
      rw [ite_eq_right (by omega : ¬count m a = 0)] at H44
      apply scan ha he n 0 (by omega) s44 H44 mem
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, out, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, z, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, z, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, ← eq, Nat.add_zero] <;> rfl
  exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (step36.pre (step40.pre (rest)))))))))))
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
  have arg0 : s0.reg 10 = addr a.state := h.argRegs 0 (by simp [argsList,EpochReset.argsList])
  have arg3 : s0.reg 13 = addr a.out := h.argRegs 3 (by simp [argsList,EpochReset.argsList])
  have run := startBody ha he s0 H0 mem arg0 arg3
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_process_participation_record_updates
