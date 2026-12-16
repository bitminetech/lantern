import LanternProofs.RISCV64.lantern_process_participation_flag_updates.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_process_participation_flag_updates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ParticipationFlagUpdates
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 17) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 156) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 156)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 156)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 11 ∨ dst = 12 ∨ dst = 13 ∨ dst = 17)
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
    (even : k%2 = 0) (lim : k+4 ≤ 156)
    (base : Reg) (p n off : Nat)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 11 ∨ rd = 12 ∨ rd = 13 ∨ rd = 17)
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
    (even : k%2 = 0) (lim : k+4 ≤ 156)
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


private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 156)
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
    (evenK : k%2 = 0) (lim : k+4 ≤ 156)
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



def endLog (e : Env) (a : Args) := writeLog e 136 (a.out) :: quiet e 140 ::
    quiet e 144 :: []

def clearLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) : Nat → List Event
  | 0 => endLog e a
  | n+1 => writeLog e 120 (curr m a+j) :: quiet e 124 ::
    quiet e 128 :: quiet e 132 :: clearLog e m a (j+8) n

def resetLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 108 ::
    quiet e 112 :: quiet e 116 :: clearLog e m a 0 (blocks8 (size m a))

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j : Nat) : Nat → List Event
  | 0 => resetLog e m a
  | n+1 => readLog e 84 (curr m a+j) :: writeLog e 88 (prev m a+j) :: quiet e 92 ::
    quiet e 96 :: quiet e 100 :: quiet e 104 :: loopLog e m a (j+8) n

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  writeLog e 52 (prevCount a) :: writeLog e 56 (currCount a) :: quiet e 60 ::
    quiet e 64 :: quiet e 68 :: quiet e 72 :: quiet e 76 ::
    quiet e 80 :: loopLog e m a 0 (blocks8 (flags m a))

def missLog (e : Env) := [quiet e 148,quiet e 152]

def roomLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 28 ::
    quiet e 32 :: readLog e 36 (a.state+validators a.preset) :: readLog e 40 (a.state+head a.preset+160) :: quiet e 44 ::
    quiet e 48 :: if nextOff m a - currOff m a < size m a then missLog e else copyLog e m a

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 4 :: readLog e 8 (a.state+head a.preset) :: readLog e 12 (a.state+head a.preset+16) ::
    readLog e 16 (a.state+head a.preset+24) :: quiet e 20 :: quiet e 24 :: if currOff m a - prevOff m a < flags m a then missLog e else roomLog e m a

private theorem finish1 (ha : admitted e m a)
    (s148 : CPU) (H148 : Ready e a.preset 148 u s148)
    (ok : Post m a 1 s148.mem) : Runs e m a u s148 [quiet e 148,quiet e 152] := by
  obtain ⟨u148,step148,H152⟩ := setReg (s := s148) H148 (by decide) (by decide) (addi 10 0 1)
    (by cases a.preset <;> decide) (decode148 _ _ H148.board) (retireAddi _ _ H148.agree H148.board _ _ _) rfl
    10 (1) (by decide) (rfl)
    (ev := quiet e 148) (Event.mk.injEq .. |>.mpr ⟨H148.pc,H148.sp,rfl,rfl⟩)
  let s152 := cpuPut (cpuAdvance s148 4) 10 (1)
  exact step148.pre (closeWide ha H152 ok
    (by decide) (by decide) (by cases a.preset <;> decide) (decode152 _ _ H152.board))

private theorem finish0 (ha : admitted e m a)
    (s140 : CPU) (H140 : Ready e a.preset 140 u s140)
    (ok : Post m a 0 s140.mem) : Runs e m a u s140 [quiet e 140,quiet e 144] := by
  obtain ⟨u140,step140,H144⟩ := setReg (s := s140) H140 (by decide) (by decide) (addi 10 0 0)
    (by cases a.preset <;> decide) (decode140 _ _ H140.board) (retireAddi _ _ H140.agree H140.board _ _ _) rfl
    10 (0) (by decide) (rfl)
    (ev := quiet e 140) (Event.mk.injEq .. |>.mpr ⟨H140.pc,H140.sp,rfl,rfl⟩)
  let s144 := cpuPut (cpuAdvance s140 4) 10 (0)
  exact step140.pre (closeWide ha H144 ok
    (by decide) (by decide) (by cases a.preset <;> decide) (decode144 _ _ H144.board))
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
    (s136 : CPU) (H136 : Ready e a.preset 136 u s136)
    (pref : Prefix m a (8*blocks8 (flags m a)) (8*blocks8 (size m a)) s136.mem)
    (out : s136.reg 13 = addr a.out) : Runs e m a u s136 (endLog e a) := by
  obtain ⟨u136,step136,H140,w⟩ := write ha H136 (by decide) (by decide) 0 13 0 a.out 0
    (by change s136.reg 13 + 0#64 = _;rw [out,BitVec.add_zero]) rfl he.outFits he.outAligned
    ha.2.2.2 (by decide) (fun _ h => .inl h)
    (by cases a.preset <;> decide) (decode136 _ _ H136.board)
  exact step136.pre (finish0 ha _ H140 (pref.finish he hit (by unfold blocks8;omega) (by unfold blocks8;omega) w))

private theorem clearLoop (ha : admitted e m a) (he : Entry m a) (hit : sufficient m a)
    (n j : Nat) (lim : j+8*(n+1) = 8*blocks8 (size m a))
    (s120 : CPU) (H120 : Ready e a.preset 120 u s120)
    (pref : Prefix m a (8*blocks8 (flags m a)) j s120.mem)
    (ptr : s120.reg 16 = addr (curr m a+j)) (cnt : s120.reg 6 = addr (n+1))
    (out : s120.reg 13 = addr a.out) : Runs e m a u s120 (clearLog e m a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j u s120 with
  | ind n ih =>
  rw [clearLog]
  have h := bounds he hit
  have inside : Inside a (curr m a+j) 8 := currInside h (.inr (by omega))
  have al : (curr m a+j)%8 = 0 := by
    have := he.stateAligned
    have := he.currAligned
    unfold curr
    omega
  obtain ⟨u120,step120,H124,w120⟩ := write (s := s120) ha H120 (by decide) (by decide)
    0 16 (0) (curr m a+j) (0) (by change s120.reg 16 + 0#64 = _;rw [ptr,BitVec.add_zero]) (rfl) (inside.fits he)
    (al) (stateRAM ha inside) (by decide)
    inside.wr (by cases a.preset <;> decide) (decode120 _ _ H120.board)
  let s124 := {cpuAdvance s120 4 with mem := store64Mem s120.mem (addr (curr m a+j)) (addr (0))}
  have next := pref.clearWord h (Nat.le_refl _) (by omega) w120
  obtain ⟨u124,step124,H128⟩ := setReg (s := s124) H124 (by decide) (by decide) (addi 16 16 8)
    (by cases a.preset <;> decide) (decode124 _ _ H124.board) (retireAddi _ _ H124.agree H124.board _ _ _) rfl
    16 (addr (curr m a+j+8)) (by decide) (by
      have h : s124.reg 16 = addr (curr m a+j) := by simp (config := {decide := true}) only [s124, putOther, putSelf, regPC, keep, ptr] <;> rfl
      change cpuPut _ 16 (s124.reg 16 + addr 8) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  let s128 := cpuPut (cpuAdvance s124 4) 16 (addr (curr m a+j+8))
  obtain ⟨u128,step128,H132⟩ := setReg (s := s128) H128 (by decide) (by decide) (addi 6 6 (-1))
    (by cases a.preset <;> decide) (decode128 _ _ H128.board) (retireAddi _ _ H128.agree H128.board _ _ _) rfl
    6 (addr n) (by decide) (by change cpuPut _ 6 (s128.reg 6 + (-1 : Addr)) = _;rw [← predecessor n,BitVec.sub_eq_add_neg];simp (config := {decide := true}) only [s128, s124, putOther, putSelf, regPC, cnt, keep] <;> rfl)
    (ev := quiet e 128) (Event.mk.injEq .. |>.mpr ⟨H128.pc,H128.sp,rfl,rfl⟩)
  let s132 := cpuPut (cpuAdvance s128 4) 6 (addr n)
  have flag132 : s132.reg 6 ≠ s132.reg 0 ↔ addr n ≠ 0 := by
    simp (config := {decide := true}) only [s132, putOther, putSelf, regPC, CPU.reg] <;> rfl
  have taken132 : s132.pc + (8180#13).signExtend 64 = pcAt e 120 := by
    rw [show s132.pc = pcAt e 132 from H132.pc,pcAt,BitVec.add_assoc];rfl
  have cpu132 : cpuStep s132 (br 6 0 8180 .BNE) = {s132 with pc := pcAt e (if addr n ≠ 0 then 120 else 136)} := by
    change (if decide (s132.reg 6 ≠ s132.reg 0) then {s132 with pc := s132.pc + (8180#13).signExtend 64} else cpuAdvance s132 4) = _
    simp only [decide_eq_true_eq,flag132,taken132]
    split
    · rfl
    · exact congrArg (fun p => {s132 with pc := p}) (advanceAt (s := s132) H132.pc 4)
  obtain ⟨u132,step132,H136⟩ := branch (s := s132) H132 (by decide) (by decide) (br 6 0 8180 .BNE)
    (by cases a.preset <;> decide) (decode132 _ _ H132.board)
    (retireBne _ s132 H132.agree H132.board 6 0 8180 (by decide) (H132.even (by decide) (by decide))) rfl _ cpu132 rfl
  generalize pcAt e (if addr n ≠ 0 then 120 else 136) = pc132 at step132 H136
  let s136 := {s132 with pc := pc132}
  change Ready e a.preset (if addr n ≠ 0 then 120 else 136) u132 s136 at H136
  have rest : Runs e m a u132 s136 (clearLog e m a (j+8) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)] at H136
      rw [clearLog]
      apply done ha he hit _ H136 (by rw [← lim];exact next)
      · simp (config := {decide := true}) only [s136, s132, s128, s124, putOther, putSelf, regPC, keep, out] <;> rfl
    | succ k =>
      have ub := small h
      unfold blocks8 at lim
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))] at H136
      apply ih k (by omega) (j+8) (by unfold blocks8;omega) s136 H136 next
      · simp (config := {decide := true}) only [s136, s132, s128, s124, putOther, putSelf, regPC, keep, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s136, s132, s128, s124, putOther, putSelf, regPC, keep, cnt] <;> rfl
      · simp (config := {decide := true}) only [s136, s132, s128, s124, putOther, putSelf, regPC, keep, out] <;> rfl
  exact step120.pre (step124.pre (step128.pre (step132.pre (rest))))

private theorem rounded {n : Nat} (h : n+7 < 2^64) : addr (n+7) >>> 3 = addr (blocks8 n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,Nat.shiftRight_eq_div_pow,blocks8]
  rw [Nat.mod_eq_of_lt (show (n+7)/8 < 2^64 by omega)]

private theorem reset (ha : admitted e m a) (he : Entry m a) (hit : sufficient m a)
    (s108 : CPU) (H108 : Ready e a.preset 108 u s108)
    (pref : Prefix m a (8*blocks8 (flags m a)) 0 s108.mem)
    (ptr : s108.reg 16 = addr (curr m a)) (cnt : s108.reg 6 = addr (size m a))
    (out : s108.reg 13 = addr a.out) : Runs e m a u s108 (resetLog e m a) := by
  unfold resetLog
  have ub := (small (bounds he hit)).2
  obtain ⟨u108,step108,H112⟩ := setReg (s := s108) H108 (by decide) (by decide) (addi 6 6 7)
    (by cases a.preset <;> decide) (decode108 _ _ H108.board) (retireAddi _ _ H108.agree H108.board _ _ _) rfl
    6 (addr (size m a+7)) (by decide) (by
      have h : s108.reg 6 = addr (size m a) := by exact cnt
      change cpuPut _ 6 (s108.reg 6 + addr 7) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 6 (addr (size m a+7))
  obtain ⟨u112,step112,H116⟩ := setReg (s := s112) H112 (by decide) (by decide) (lantern_store_size.shift 6 6 3 .SRLI)
    (by cases a.preset <;> decide) (decode112 _ _ H112.board) (retireSrl _ _ H112.agree H112.board _ _ _) rfl
    6 (addr (blocks8 (size m a))) (by decide) (by change cpuPut _ 6 (s112.reg 6 >>> 3) = _;simp (config := {decide := true}) only [s112, putOther, putSelf, regPC, rounded ub] <;> rfl)
    (ev := quiet e 112) (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩)
  let s116 := cpuPut (cpuAdvance s112 4) 6 (addr (blocks8 (size m a)))
  have flag116 : s116.reg 6 = s116.reg 0 ↔ blocks8 (size m a) = 0 := by
    have cn : s116.reg 6 = addr (blocks8 (size m a)) := by simp (config := {decide := true}) only [s116, s112, putOther, putSelf, regPC] <;> rfl
    change s116.reg 6 = 0 ↔ _
    rw [cn,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show blocks8 (size m a) < 2^64 by unfold blocks8;omega)]
    rfl
  have taken116 : s116.pc + (20#13).signExtend 64 = pcAt e 136 := by
    rw [show s116.pc = pcAt e 116 from H116.pc,pcAt,BitVec.add_assoc];rfl
  have cpu116 : cpuStep s116 (br 6 0 20 .BEQ) = {s116 with pc := pcAt e (if blocks8 (size m a) = 0 then 136 else 120)} := by
    change (if decide (s116.reg 6 = s116.reg 0) then {s116 with pc := s116.pc + (20#13).signExtend 64} else cpuAdvance s116 4) = _
    simp only [decide_eq_true_eq,flag116,taken116]
    split
    · rfl
    · exact congrArg (fun p => {s116 with pc := p}) (advanceAt (s := s116) H116.pc 4)
  obtain ⟨u116,step116,H120⟩ := branch (s := s116) H116 (by decide) (by decide) (br 6 0 20 .BEQ)
    (by cases a.preset <;> decide) (decode116 _ _ H116.board)
    (retireBeq _ s116 H116.agree H116.board 6 0 20 (by decide) (H116.even (by decide) (by decide))) rfl _ cpu116 rfl
  generalize pcAt e (if blocks8 (size m a) = 0 then 136 else 120) = pc116 at step116 H120
  let s120 := {s116 with pc := pc116}
  change Ready e a.preset (if blocks8 (size m a) = 0 then 136 else 120) u116 s120 at H120
  have rest : Runs e m a u116 s120 (clearLog e m a 0 (blocks8 (size m a))) := by
    cases eq : blocks8 (size m a) with
    | zero =>
      rw [ite_eq_left eq] at H120
      rw [clearLog]
      apply done ha he hit _ H120 (by rw [eq];exact pref)
      · simp (config := {decide := true}) only [s120, s116, s112, putOther, putSelf, regPC, keep, out] <;> rfl
    | succ n =>
      rw [ite_eq_right (by omega : ¬blocks8 (size m a) = 0)] at H120
      apply clearLoop ha he hit n 0 (by rw [eq,Nat.zero_add]) s120 H120 pref
      · simp (config := {decide := true}) only [s120, s116, s112, putOther, putSelf, regPC, keep, ptr, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s120, s116, s112, putOther, putSelf, regPC, keep, eq, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s120, s116, s112, putOther, putSelf, regPC, keep, out, Nat.add_zero] <;> rfl
  exact step108.pre (step112.pre (step116.pre (rest)))

private theorem copyLoop (ha : admitted e m a) (he : Entry m a) (hit : sufficient m a)
    (n j : Nat) (lim : j+8*(n+1) = 8*blocks8 (flags m a))
    (s84 : CPU) (H84 : Ready e a.preset 84 u s84)
    (pref : Prefix m a j 0 s84.mem)
    (ptr : s84.reg 15 = addr (prev m a+j)) (src : s84.reg 5 = addr (curr m a+j))
    (cnt : s84.reg 17 = addr (n+1)) (cu : s84.reg 16 = addr (curr m a))
    (nv : s84.reg 6 = addr (size m a)) (out : s84.reg 13 = addr a.out) :
    Runs e m a u s84 (loopLog e m a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j u s84 with
  | ind n ih =>
  rw [loopLog]
  have h := bounds he hit
  have inside : Inside a (curr m a+j) 8 := currInside h (.inl (by omega))
  have dst : Inside a (prev m a+j) 8 := prevInside h (by omega)
  have al : (curr m a+j)%8 = 0 ∧ (prev m a+j)%8 = 0 := by
    have := he.stateAligned
    have := he.currAligned
    have := he.prevAligned
    unfold curr prev
    omega
  obtain ⟨u84,step84,H88⟩ := read (s := s84) ha H84 (by decide) (by decide)
    5 (curr m a+j) 8 0 (inside.fits he) al.1 (stateRAM ha inside) inside.rd 7 (by decide) 0
    (by change s84.reg 5 + 0#64 = _;rw [src,BitVec.add_zero];rfl)
    (by decide) (by cases a.preset <;> decide) (decode84 _ _ H84.board)
  let s88 := cpuPut (cpuAdvance s84 4) 7 (addr (u64At s84.mem (curr m a+j)))
  obtain ⟨u88,step88,H92,w88⟩ := write (s := s88) ha H88 (by decide) (by decide)
    7 15 (0) (prev m a+j) (u64At s84.mem (curr m a+j)) (by change s88.reg 15 + 0#64 = _;simp (config := {decide := true}) only [s88, putOther, putSelf, regPC, ptr, BitVec.add_zero] <;> rfl) (by simp (config := {decide := true}) only [s88, putOther, putSelf, regPC] <;> rfl) (dst.fits he)
    (al.2) (stateRAM ha dst) (ParticipationFlagUpdates.u64At_lt ..)
    dst.wr (by cases a.preset <;> decide) (decode88 _ _ H88.board)
  let s92 := {cpuAdvance s88 4 with mem := store64Mem s88.mem (addr (prev m a+j)) (addr (u64At s84.mem (curr m a+j)))}
  have next := pref.copyWord h (by omega) w88
  obtain ⟨u92,step92,H96⟩ := setReg (s := s92) H92 (by decide) (by decide) (addi 15 15 8)
    (by cases a.preset <;> decide) (decode92 _ _ H92.board) (retireAddi _ _ H92.agree H92.board _ _ _) rfl
    15 (addr (prev m a+j+8)) (by decide) (by
      have h : s92.reg 15 = addr (prev m a+j) := by simp (config := {decide := true}) only [s92, s88, putOther, putSelf, regPC, keep, ptr] <;> rfl
      change cpuPut _ 15 (s92.reg 15 + addr 8) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 15 (addr (prev m a+j+8))
  obtain ⟨u96,step96,H100⟩ := setReg (s := s96) H96 (by decide) (by decide) (addi 5 5 8)
    (by cases a.preset <;> decide) (decode96 _ _ H96.board) (retireAddi _ _ H96.agree H96.board _ _ _) rfl
    5 (addr (curr m a+j+8)) (by decide) (by
      have h : s96.reg 5 = addr (curr m a+j) := by simp (config := {decide := true}) only [s96, s92, s88, putOther, putSelf, regPC, keep, src] <;> rfl
      change cpuPut _ 5 (s96.reg 5 + addr 8) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 5 (addr (curr m a+j+8))
  obtain ⟨u100,step100,H104⟩ := setReg (s := s100) H100 (by decide) (by decide) (addi 17 17 (-1))
    (by cases a.preset <;> decide) (decode100 _ _ H100.board) (retireAddi _ _ H100.agree H100.board _ _ _) rfl
    17 (addr n) (by decide) (by change cpuPut _ 17 (s100.reg 17 + (-1 : Addr)) = _;rw [← predecessor n,BitVec.sub_eq_add_neg];simp (config := {decide := true}) only [s100, s96, s92, s88, putOther, putSelf, regPC, cnt, keep] <;> rfl)
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s104 := cpuPut (cpuAdvance s100 4) 17 (addr n)
  have flag104 : s104.reg 17 ≠ s104.reg 0 ↔ addr n ≠ 0 := by
    simp (config := {decide := true}) only [s104, putOther, putSelf, regPC, CPU.reg] <;> rfl
  have taken104 : s104.pc + (8172#13).signExtend 64 = pcAt e 84 := by
    rw [show s104.pc = pcAt e 104 from H104.pc,pcAt,BitVec.add_assoc];rfl
  have cpu104 : cpuStep s104 (br 17 0 8172 .BNE) = {s104 with pc := pcAt e (if addr n ≠ 0 then 84 else 108)} := by
    change (if decide (s104.reg 17 ≠ s104.reg 0) then {s104 with pc := s104.pc + (8172#13).signExtend 64} else cpuAdvance s104 4) = _
    simp only [decide_eq_true_eq,flag104,taken104]
    split
    · rfl
    · exact congrArg (fun p => {s104 with pc := p}) (advanceAt (s := s104) H104.pc 4)
  obtain ⟨u104,step104,H108⟩ := branch (s := s104) H104 (by decide) (by decide) (br 17 0 8172 .BNE)
    (by cases a.preset <;> decide) (decode104 _ _ H104.board)
    (retireBne _ s104 H104.agree H104.board 17 0 8172 (by decide) (H104.even (by decide) (by decide))) rfl _ cpu104 rfl
  generalize pcAt e (if addr n ≠ 0 then 84 else 108) = pc104 at step104 H108
  let s108 := {s104 with pc := pc104}
  change Ready e a.preset (if addr n ≠ 0 then 84 else 108) u104 s108 at H108
  have rest : Runs e m a u104 s108 (loopLog e m a (j+8) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)] at H108
      rw [loopLog]
      apply reset ha he hit _ H108 (by rw [← lim];exact next)
      · simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putOther, putSelf, regPC, keep, cu] <;> rfl
      · simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putOther, putSelf, regPC, keep, nv] <;> rfl
      · simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putOther, putSelf, regPC, keep, out] <;> rfl
    | succ k =>
      have ub := small h
      unfold blocks8 at lim
      rw [ite_eq_left ((nz (by omega)).mpr (by omega))] at H108
      apply ih k (by omega) (j+8) (by unfold blocks8;omega) s108 H108 next
      · simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putOther, putSelf, regPC, keep, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putOther, putSelf, regPC, keep, Nat.add_assoc] <;> rfl
      · simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putOther, putSelf, regPC, keep, cnt] <;> rfl
      · simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putOther, putSelf, regPC, keep, cu] <;> rfl
      · simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putOther, putSelf, regPC, keep, nv] <;> rfl
      · simp (config := {decide := true}) only [s108, s104, s100, s96, s92, s88, putOther, putSelf, regPC, keep, out] <;> rfl
  exact step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (step104.pre (rest))))))

private theorem combine (p : Preset) (d : Nat)
    (hd : d = 0 ∨ d = 8 ∨ d = 16 ∨ d = 24 ∨ d = 160) :
    ((upper (head p) +++ 0#12).signExtend 64) + (lower (head p+d)).signExtend 64 =
      addr (head p+d) := by
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> cases p <;> rfl

private theorem copy (ha : admitted e m a) (he : Entry m a) (hit : sufficient m a)
    (s52 : CPU) (H52 : Ready e a.preset 52 u s52) (mem : s52.mem = m)
    (state : s52.reg 10 = addr a.state) (out : s52.reg 13 = addr a.out)
    (base : s52.reg 14 = addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64)
    (pr : s52.reg 15 = addr (prevOff m a)) (cu : s52.reg 16 = addr (currOff m a))
    (nc : s52.reg 17 = addr (flags m a)) (nv : s52.reg 6 = addr (size m a)) :
    Runs e m a u s52 (copyLog e m a) := by
  unfold copyLog
  have ub := (small (bounds he hit)).1
  have pi : Inside a (prevCount a) 8 := fixedInside he (by unfold prevCount;omega)
  have ci : Inside a (currCount a) 8 := fixedInside he (by unfold currCount;omega)
  have al := he.stateAligned
  have hh : head a.preset % 8 = 0 := by cases a.preset <;> decide
  obtain ⟨u52,step52,H56,w52⟩ := write (s := s52) ha H52 (by decide) (by decide)
    17 14 (lower (head a.preset+8)) (prevCount a) (flags m a) (by
      have ptr : s52.reg 14 = _ := base
      rw [ptr,BitVec.add_assoc,combine _ 8 (by decide),← BitVec.ofNat_add]
      unfold prevCount;rw [Nat.add_assoc]) (nc) (pi.fits he)
    (by unfold prevCount;omega) (stateRAM ha pi) (ParticipationFlagUpdates.u64At_lt ..)
    pi.wr (by cases a.preset <;> decide) (decode52 _ _ H52.board)
  let s56 := {cpuAdvance s52 4 with mem := store64Mem s52.mem (addr (prevCount a)) (addr (flags m a))}
  obtain ⟨u56,step56,H60,w56⟩ := write (s := s56) ha H56 (by decide) (by decide)
    6 14 (lower (head a.preset+24)) (currCount a) (size m a) (by
      have ptr : s56.reg 14 = _ := show s56.reg 14 = s52.reg 14 from rfl
      rw [ptr,base,BitVec.add_assoc,combine _ 24 (by decide),← BitVec.ofNat_add]
      unfold currCount;rw [Nat.add_assoc]) (nv) (ci.fits he)
    (by unfold currCount;omega) (stateRAM ha ci) (ParticipationFlagUpdates.u64At_lt ..)
    ci.wr (by cases a.preset <;> decide) (decode56 _ _ H56.board)
  let s60 := {cpuAdvance s56 4 with mem := store64Mem s56.mem (addr (currCount a)) (addr (size m a))}
  change Write s52.mem (prevCount a) (flags m a) s56.mem at w52
  rw [mem] at w52
  have pref := start he w52 w56
  obtain ⟨u60,step60,H64⟩ := setReg (s := s60) H60 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by cases a.preset <;> decide) (decode60 _ _ H60.board) (retireAdd _ _ H60.agree H60.board _ _ _) rfl
    15 (addr (prev m a)) (by decide) (by change cpuPut _ 15 (s60.reg 10 + s60.reg 15) = _;simp (config := {decide := true}) only [s60, s56, putOther, putSelf, regPC, keep, state, pr, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s60 4) 15 (addr (prev m a))
  obtain ⟨u64,step64,H68⟩ := setReg (s := s64) H64 (by decide) (by decide) (alu 16 10 16 .ADD)
    (by cases a.preset <;> decide) (decode64 _ _ H64.board) (retireAdd _ _ H64.agree H64.board _ _ _) rfl
    16 (addr (curr m a)) (by decide) (by change cpuPut _ 16 (s64.reg 10 + s64.reg 16) = _;simp (config := {decide := true}) only [s64, s60, s56, putOther, putSelf, regPC, keep, state, cu, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s64 4) 16 (addr (curr m a))
  obtain ⟨u68,step68,H72⟩ := setReg (s := s68) H68 (by decide) (by decide) (addi 17 17 7)
    (by cases a.preset <;> decide) (decode68 _ _ H68.board) (retireAddi _ _ H68.agree H68.board _ _ _) rfl
    17 (addr (flags m a+7)) (by decide) (by
      have h : s68.reg 17 = addr (flags m a) := by simp (config := {decide := true}) only [s68, s64, s60, s56, putOther, putSelf, regPC, keep, nc] <;> rfl
      change cpuPut _ 17 (s68.reg 17 + addr 7) = _
      rw [h,← BitVec.ofNat_add])
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 17 (addr (flags m a+7))
  obtain ⟨u72,step72,H76⟩ := setReg (s := s72) H72 (by decide) (by decide) (lantern_store_size.shift 17 17 3 .SRLI)
    (by cases a.preset <;> decide) (decode72 _ _ H72.board) (retireSrl _ _ H72.agree H72.board _ _ _) rfl
    17 (addr (blocks8 (flags m a))) (by decide) (by change cpuPut _ 17 (s72.reg 17 >>> 3) = _;simp (config := {decide := true}) only [s72, putOther, putSelf, regPC, rounded ub] <;> rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s76 := cpuPut (cpuAdvance s72 4) 17 (addr (blocks8 (flags m a)))
  obtain ⟨u76,step76,H80⟩ := setReg (s := s76) H76 (by decide) (by decide) (addi 5 16 0)
    (by cases a.preset <;> decide) (decode76 _ _ H76.board) (retireAddi _ _ H76.agree H76.board _ _ _) rfl
    5 (addr (curr m a)) (by decide) (by change cpuPut _ 5 (s76.reg 16 + 0#64) = _;simp (config := {decide := true}) only [s76, s72, s68, s64, putOther, putSelf, regPC, BitVec.add_zero] <;> rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 5 (addr (curr m a))
  have flag80 : s80.reg 17 = s80.reg 0 ↔ blocks8 (flags m a) = 0 := by
    have cn : s80.reg 17 = addr (blocks8 (flags m a)) := by simp (config := {decide := true}) only [s80, s76, putOther, putSelf, regPC] <;> rfl
    change s80.reg 17 = 0 ↔ _
    rw [cn,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show blocks8 (flags m a) < 2^64 by unfold blocks8;omega)]
    rfl
  have taken80 : s80.pc + (28#13).signExtend 64 = pcAt e 108 := by
    rw [show s80.pc = pcAt e 80 from H80.pc,pcAt,BitVec.add_assoc];rfl
  have cpu80 : cpuStep s80 (br 17 0 28 .BEQ) = {s80 with pc := pcAt e (if blocks8 (flags m a) = 0 then 108 else 84)} := by
    change (if decide (s80.reg 17 = s80.reg 0) then {s80 with pc := s80.pc + (28#13).signExtend 64} else cpuAdvance s80 4) = _
    simp only [decide_eq_true_eq,flag80,taken80]
    split
    · rfl
    · exact congrArg (fun p => {s80 with pc := p}) (advanceAt (s := s80) H80.pc 4)
  obtain ⟨u80,step80,H84⟩ := branch (s := s80) H80 (by decide) (by decide) (br 17 0 28 .BEQ)
    (by cases a.preset <;> decide) (decode80 _ _ H80.board)
    (retireBeq _ s80 H80.agree H80.board 17 0 28 (by decide) (H80.even (by decide) (by decide))) rfl _ cpu80 rfl
  generalize pcAt e (if blocks8 (flags m a) = 0 then 108 else 84) = pc80 at step80 H84
  let s84 := {s80 with pc := pc80}
  change Ready e a.preset (if blocks8 (flags m a) = 0 then 108 else 84) u80 s84 at H84
  have rest : Runs e m a u80 s84 (loopLog e m a 0 (blocks8 (flags m a))) := by
    cases eq : blocks8 (flags m a) with
    | zero =>
      rw [ite_eq_left eq] at H84
      rw [loopLog]
      apply reset ha he hit _ H84 (by rw [eq];exact pref)
      · simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, s56, putOther, putSelf, regPC, keep, cu] <;> rfl
      · simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, s56, putOther, putSelf, regPC, keep, nv] <;> rfl
      · simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, s56, putOther, putSelf, regPC, keep, out] <;> rfl
    | succ n =>
      rw [ite_eq_right (by omega : ¬blocks8 (flags m a) = 0)] at H84
      apply copyLoop ha he hit n 0 (by rw [eq,Nat.zero_add]) s84 H84 pref
      · simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, s56, putOther, putSelf, regPC, keep, pr, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, s56, putOther, putSelf, regPC, keep, cu, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, s56, putOther, putSelf, regPC, keep, eq, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, s56, putOther, putSelf, regPC, keep, cu, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, s56, putOther, putSelf, regPC, keep, nv, Nat.add_zero] <;> rfl
      · simp (config := {decide := true}) only [s84, s80, s76, s72, s68, s64, s60, s56, putOther, putSelf, regPC, keep, out, Nat.add_zero] <;> rfl
  exact step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (step76.pre (step80.pre (rest))))))))

private theorem subNat {x y : Nat} (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq : addr (x-y) + addr y = addr x := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (fun v => v - addr y) eq.symm).trans (BitVec.add_sub_cancel ..)

private theorem startBody (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e a.preset 0 u s0) (mem : s0.mem = m)
    (state : s0.reg 10 = addr a.state) (out : s0.reg 13 = addr a.out) :
    Runs e m a u s0 (footprint e m a) := by
  have h1 := he.order
  have h2 : currOff m a ≤ nextOff m a := by have := he.used;omega
  have al := he.stateAligned
  have hh : head a.preset%8 = 0 := by cases a.preset <;> decide
  have vh : validators a.preset%8 = 0 := by cases a.preset <;> decide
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
  have val16 : u64At s16.mem (a.state+(head a.preset+24)+0) = flags m a := by
    change u64At s0.mem _ = _
    rw [mem];simp only [flags,Nat.add_assoc,Nat.add_zero]
  obtain ⟨u16,step16,H20⟩ := read (s := s16) ha H16 (by decide) (by decide)
    14 (a.state+(head a.preset+24)) 8 0 (inside16.fits he) (by omega) (stateRAM ha inside16) inside16.rd
    17 (by decide) (lower (head a.preset+24)) (by
      have t : s16.reg 14 = addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64 := by simp (config := {decide := true}) only [s16, s12, s8, s4, putOther, putSelf, regPC] <;> rfl
      rw [t,BitVec.add_assoc,combine _ 24 (by decide),← BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode16 _ _ H16.board)
  rw [val16] at step16 H20
  let s20 := cpuPut (cpuAdvance s16 4) 17 (addr (flags m a))
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (alu 5 16 15 .SUB)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board) (retireSub _ _ H20.agree H20.board _ _ _) rfl
    5 (addr (currOff m a - prevOff m a)) (by decide) (by change cpuPut _ 5 (s20.reg 16 - s20.reg 15) = _;simp (config := {decide := true}) only [s20, s16, s12, s8, s4, putOther, putSelf, regPC, subNat h1] <;> rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 5 (addr (currOff m a - prevOff m a))
  have ub20 : currOff m a - prevOff m a < 2^64 := by have : currOff m a < 2^64 := ParticipationFlagUpdates.u64At_lt ..;omega
  have flag24 : (s24.reg 5).toNat < (s24.reg 17).toNat ↔ currOff m a - prevOff m a < flags m a := by
    simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ub20, Nat.mod_eq_of_lt (show flags m a < 2^64 from ParticipationFlagUpdates.u64At_lt ..)] <;> rfl
  have taken24 : s24.pc + (124#13).signExtend 64 = pcAt e 148 := by
    rw [show s24.pc = pcAt e 24 from H24.pc,pcAt,BitVec.add_assoc];rfl
  have cpu24 : cpuStep s24 (br 5 17 124 .BLTU) = {s24 with pc := pcAt e (if currOff m a - prevOff m a < flags m a then 148 else 28)} := by
    change (if decide ((s24.reg 5).toNat < (s24.reg 17).toNat) then {s24 with pc := s24.pc + (124#13).signExtend 64} else cpuAdvance s24 4) = _
    simp only [decide_eq_true_eq,flag24,taken24]
    split
    · rfl
    · exact congrArg (fun p => {s24 with pc := p}) (advanceAt (s := s24) H24.pc 4)
  obtain ⟨u24,step24,H28⟩ := branch (s := s24) H24 (by decide) (by decide) (br 5 17 124 .BLTU)
    (by cases a.preset <;> decide) (decode24 _ _ H24.board)
    (retireBltu _ s24 H24.agree H24.board 5 17 124
      (by change Sail.BitVec.access (s24.pc + (124#13).signExtend 64) 0 = 0#1;rw [taken24];exact pc_access_even e.base 156 148 H24.code.aligned H24.code.window.noWrap (by decide) (by decide))) rfl _ cpu24 rfl
  generalize pcAt e (if currOff m a - prevOff m a < flags m a then 148 else 28) = pc24 at step24 H28
  let s28 := {s24 with pc := pc24}
  change Ready e a.preset (if currOff m a - prevOff m a < flags m a then 148 else 28) u24 s28 at H28
  by_cases b20 : currOff m a - prevOff m a < flags m a
  · rw [ite_eq_left b20] at H28 ⊢
    have ok : Post m a 1 s28.mem := by
      change Post m a 1 s0.mem
      rw [mem];exact postError (by unfold sufficient;omega)
    exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (finish1 ha _ H28 ok)))))))
  rw [ite_eq_right b20] at H28 ⊢
  unfold roomLog
  obtain ⟨u28,step28,H32⟩ := setReg (s := s28) H28 (by decide) (by decide) (high 6 (validators a.preset))
    (by cases a.preset <;> decide) (decode28 _ _ H28.board) (retireHigh 6 (validators a.preset) _ _ H28.agree H28.board ) rfl
    6 ((upper (validators a.preset) +++ 0#12).signExtend 64) (by decide) (rfl)
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 6 ((upper (validators a.preset) +++ 0#12).signExtend 64)
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (alu 6 10 6 .ADD)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireAdd _ _ H32.agree H32.board _ _ _) rfl
    6 (addr a.state + (upper (validators a.preset) +++ 0#12).signExtend 64) (by decide) (by change cpuPut _ 6 (s32.reg 10 + s32.reg 6) = _;simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 6 (addr a.state + (upper (validators a.preset) +++ 0#12).signExtend 64)
  have inside36 : Inside a (a.state+(validators a.preset+0)) 8 := validatorInside he
  have val36 : u64At s36.mem (a.state+(validators a.preset+0)+0) = size m a := by
    change u64At s0.mem _ = _
    rw [mem];simp only [size,Nat.add_assoc,Nat.add_zero]
  obtain ⟨u36,step36,H40⟩ := read (s := s36) ha H36 (by decide) (by decide)
    6 (a.state+(validators a.preset+0)) 8 0 (inside36.fits he) (by omega) (stateRAM ha inside36) inside36.rd
    6 (by decide) (lower (validators a.preset+0)) (by
      have t : s36.reg 6 = addr a.state + (upper (validators a.preset) +++ 0#12).signExtend 64 := by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC] <;> rfl
      rw [t,BitVec.add_assoc,show (upper (validators a.preset) +++ 0#12).signExtend 64 + (lower (validators a.preset+0)).signExtend 64 = addr (validators a.preset+0) by cases a.preset <;> rfl,← BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode36 _ _ H36.board)
  rw [val36] at step36 H40
  let s40 := cpuPut (cpuAdvance s36 4) 6 (addr (size m a))
  have inside40 : Inside a (a.state+(head a.preset+160)) 8 := fixedInside he (by omega)
  have val40 : u64At s40.mem (a.state+(head a.preset+160)+0) = nextOff m a := by
    change u64At s0.mem _ = _
    rw [mem];simp only [nextOff,Nat.add_assoc,Nat.add_zero]
  obtain ⟨u40,step40,H44⟩ := read (s := s40) ha H40 (by decide) (by decide)
    14 (a.state+(head a.preset+160)) 8 0 (inside40.fits he) (by omega) (stateRAM ha inside40) inside40.rd
    5 (by decide) (lower (head a.preset+160)) (by
      have t : s40.reg 14 = addr a.state + (upper (head a.preset) +++ 0#12).signExtend 64 := by simp (config := {decide := true}) only [s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC] <;> rfl
      rw [t,BitVec.add_assoc,combine _ 160 (by decide),← BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode40 _ _ H40.board)
  rw [val40] at step40 H44
  let s44 := cpuPut (cpuAdvance s40 4) 5 (addr (nextOff m a))
  obtain ⟨u44,step44,H48⟩ := setReg (s := s44) H44 (by decide) (by decide) (alu 5 5 16 .SUB)
    (by cases a.preset <;> decide) (decode44 _ _ H44.board) (retireSub _ _ H44.agree H44.board _ _ _) rfl
    5 (addr (nextOff m a - currOff m a)) (by decide) (by change cpuPut _ 5 (s44.reg 5 - s44.reg 16) = _;simp (config := {decide := true}) only [s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, subNat h2] <;> rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  let s48 := cpuPut (cpuAdvance s44 4) 5 (addr (nextOff m a - currOff m a))
  have ub44 : nextOff m a - currOff m a < 2^64 := by have : nextOff m a < 2^64 := ParticipationFlagUpdates.u64At_lt ..;omega
  have flag48 : (s48.reg 5).toNat < (s48.reg 6).toNat ↔ nextOff m a - currOff m a < size m a := by
    simp (config := {decide := true}) only [s48, s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ub44, Nat.mod_eq_of_lt (show size m a < 2^64 from ParticipationFlagUpdates.u64At_lt ..)] <;> rfl
  have taken48 : s48.pc + (100#13).signExtend 64 = pcAt e 148 := by
    rw [show s48.pc = pcAt e 48 from H48.pc,pcAt,BitVec.add_assoc];rfl
  have cpu48 : cpuStep s48 (br 5 6 100 .BLTU) = {s48 with pc := pcAt e (if nextOff m a - currOff m a < size m a then 148 else 52)} := by
    change (if decide ((s48.reg 5).toNat < (s48.reg 6).toNat) then {s48 with pc := s48.pc + (100#13).signExtend 64} else cpuAdvance s48 4) = _
    simp only [decide_eq_true_eq,flag48,taken48]
    split
    · rfl
    · exact congrArg (fun p => {s48 with pc := p}) (advanceAt (s := s48) H48.pc 4)
  obtain ⟨u48,step48,H52⟩ := branch (s := s48) H48 (by decide) (by decide) (br 5 6 100 .BLTU)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board)
    (retireBltu _ s48 H48.agree H48.board 5 6 100
      (by change Sail.BitVec.access (s48.pc + (100#13).signExtend 64) 0 = 0#1;rw [taken48];exact pc_access_even e.base 156 148 H48.code.aligned H48.code.window.noWrap (by decide) (by decide))) rfl _ cpu48 rfl
  generalize pcAt e (if nextOff m a - currOff m a < size m a then 148 else 52) = pc48 at step48 H52
  let s52 := {s48 with pc := pc48}
  change Ready e a.preset (if nextOff m a - currOff m a < size m a then 148 else 52) u48 s52 at H52
  by_cases b44 : nextOff m a - currOff m a < size m a
  · rw [ite_eq_left b44] at H52 ⊢
    have ok : Post m a 1 s52.mem := by
      change Post m a 1 s0.mem
      rw [mem];exact postError (by unfold sufficient;omega)
    exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (step48.pre (finish1 ha _ H52 ok)))))))))))))
  rw [ite_eq_right b44] at H52 ⊢
  have rest : Runs e m a u48 s52 (copyLog e m a) := by
    apply copy ha he (by unfold sufficient;omega) _ H52 mem
    · simp (config := {decide := true}) only [s52, s48, s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
    · simp (config := {decide := true}) only [s52, s48, s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, out] <;> rfl
    · simp (config := {decide := true}) only [s52, s48, s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
    · simp (config := {decide := true}) only [s52, s48, s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
    · simp (config := {decide := true}) only [s52, s48, s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
    · simp (config := {decide := true}) only [s52, s48, s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
    · simp (config := {decide := true}) only [s52, s48, s44, s40, s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, state] <;> rfl
  exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (step36.pre (step40.pre (step44.pre (step48.pre (rest)))))))))))))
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

end Lantern.Proofs.RISCV64.lantern_process_participation_flag_updates
