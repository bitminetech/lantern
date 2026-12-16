import LanternProofs.RISCV64.lantern_is_execution_enabled.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_execution_enabled

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ExecutionEnabled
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 := by decide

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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 28 → r ≠ 29 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 28 ∧ r ≠ 29) : s.reg r = e.cpu.reg r :=
  h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 244) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 244)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (cpu : cpuStep s op = t) (obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = ev)
    {j : Nat} (pc : t.pc = pcAt e j) (code : Placed p e.canRead e.base t.mem)
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 11 → r ≠ 12 → r ≠ 28 → r ≠ 29 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 244)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst = 14 ∨ dst = 15 ∨ dst = 16 ∨ dst  = 11 ∨ dst = 12 ∨ dst = 28 ∨ dst = 29)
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
    (even : k%2 = 0) (lim : k+4 ≤ 244)
    (base : Reg) (p n off : Nat) (mem : s.mem = m)
    (hf : Fits p n) (al : (p+off) % 8 = 0) (ram : RAMWindow (addr p) n)
    (allowed : ∀ q, Within p n q → contract.readable m a q)
    (rd : Reg) (ok : off + 8 ≤ n) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr (p + off))
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 14 ∨ rd = 15 ∨ rd = 16 ∨ rd  = 11 ∨ rd = 12 ∨ rd = 28 ∨ rd = 29)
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
    (even : k%2 = 0) (lim : k+4 ≤ 244)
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


private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 244)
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
    (evenK : k%2 = 0) (lim : k+4 ≤ 244)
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



def loopLog (e : Env) (b : Nat) (tail : List Event) : Nat → List Event
  | 0 => tail
  | n+1 => readLog e 172 (b+8) ::
    quiet e 176 :: quiet e 180 :: quiet e 184 :: quiet e 188 ::
    loopLog e (b+8) tail n

def suffixLog (e : Env) (b : Nat) (tail : List Event) :=
  readLog e 44 (b+408) ::
    quiet e 48 :: quiet e 52 :: readLog e 56 (b+416) :: quiet e 60 ::
    readLog e 64 (b+424) :: quiet e 68 :: readLog e 72 (b+432) :: quiet e 76 ::
    readLog e 80 (b+440) :: quiet e 84 :: readLog e 88 (b+456) :: quiet e 92 ::
    readLog e 96 (b+464) :: quiet e 100 :: readLog e 104 (b+472) :: quiet e 108 ::
    readLog e 112 (b+480) :: quiet e 116 :: readLog e 120 (b+488) :: quiet e 124 ::
    readLog e 128 (b+496) :: quiet e 132 :: readLog e 136 (b+504) :: quiet e 140 ::
    readLog e 144 (b+512) :: quiet e 148 :: readLog e 152 (b+520) :: quiet e 156 ::
    readLog e 160 (b+536) :: quiet e 164 :: quiet e 168 :: loopLog e b tail 50

def doneLog (e : Env) (a : Args) := writeLog e 232 a.out :: quiet e 236 ::
    quiet e 240 :: []

def secondLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 200 (a.body+payloadPart a.preset) :: quiet e 204 ::
    quiet e 208 :: quiet e 212 :: quiet e 216 :: suffixLog e (payloadBase m a)
    (quiet e 192 :: if payloadFold m a = 0 then quiet e 196 :: quiet e 220 :: quiet e 224 :: doneLog e a else quiet e 228 :: doneLog e a)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 4 :: quiet e 8 :: readLog e 12 (a.state + headerPart a.preset) ::
    quiet e 16 :: quiet e 20 :: readLog e 24 (hbase m a+528) :: readLog e 28 (hbase m a+544) ::
    quiet e 32 :: readLog e 36 (hbase m a+552) :: quiet e 40 :: suffixLog e (hbase m a)
    (quiet e 192 :: if headerFold m a = 0 then quiet e 196 :: secondLog e m a else quiet e 228 :: doneLog e a)

private theorem publishResult (ha : admitted e m a) (he : Entry m a)
    (s232 : CPU) (H232 : Ready e a.preset 232 u s232)
    (mem : s232.mem = m) (out : s232.reg 12 = addr a.out) (v : Nat)
    (val : s232.reg 14 = addr v) (b : v ≤ 1) (eq : ref m a = v) :
    Runs e m a u s232 [writeLog e 232 a.out,quiet e 236,quiet e 240] := by
  obtain ⟨u232,step232,H236,w⟩ := write ha H232 (by decide) (by decide) 14 12 0 a.out v
    ((BitVec.add_zero _).trans out) val he.outFits he.outAligned ha.2.2.2.2 (by omega)
    (fun _ h => h) (by cases a.preset <;> decide) (decode232 _ _ H232.board)
  let s236 := { cpuAdvance s232 4 with mem := store64Mem s232.mem (addr a.out) (addr v) }
  have ww : Write m a.out v s236.mem := by rw [← mem];exact w
  obtain ⟨u236,step236,H240⟩ := setReg (s := s236) H236 (by decide) (by decide) (addi 10 0 0)
    (by cases a.preset <;> decide) (decode236 _ _ H236.board) (retireAddi _ _ H236.agree H236.board _ _ _) rfl
    10 (0) (by decide) (rfl)
    (ev := quiet e 236) (Event.mk.injEq .. |>.mpr ⟨H236.pc,H236.sp,rfl,rfl⟩)
  let s240 := cpuPut (cpuAdvance s236 4) 10 (0)
  exact step232.pre (step236.pre (closeWide ha H240 (postHit he eq ww)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode240 _ _ H240.board)))

private theorem sliceRead (ha : admitted e m a) (he : Entry m a) (h : Ready e a.preset k u s)
    (even : k%2 = 0) (lim : k+4 ≤ 244)
    (base : Reg) (p : Nat) (mem : s.mem = m)
    (hs : Inside a p 8) (al : p % 8 = 0) (rd : Reg) (imm : BitVec 12)
    (ptr : s.reg base + imm.signExtend 64 = addr p)
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m p))
    ∃ v, Fragment e u s v dest (readLog e k p) ∧ Ready e a.preset (k+4) v dest := by
  have fits := he.stateFits
  have fitb := he.bodyFits
  unfold Fits at fits fitb
  unfold Inside at hs
  have ram : RAMWindow (addr p) 8 := by
    rcases hs with h | h
    · rw [show addr p = addr a.state + addr (p-a.state) by
        rw [← BitVec.ofNat_add,Nat.add_sub_of_le h.1]]
      exact ha.2.2.1.offset (by omega)
    · rw [show addr p = addr a.body + addr (p-a.body) by
        rw [← BitVec.ofNat_add,Nat.add_sub_of_le h.1]]
      exact ha.2.2.2.1.offset (by omega)
  refine read ha h even lim base p 8 0 mem (by unfold Fits;omega) al ram ?_ rd (by decide)
    imm ptr (by rcases small with rfl|rfl|rfl <;> decide) wide dec
  intro q hq
  change Readable a q
  unfold Readable Within
  unfold Within at hq
  omega

private theorem hAligned (he : Entry m a) : hbase m a % 8 = 0 := by
  have h : headerOffset m a.toArgs % 8 = 0 := he.headerAligned
  have hs : a.state % 8 = 0 := he.stateAligned
  change (a.state + headerOffset m a.toArgs) % 8 = 0
  omega

private theorem pAligned (he : Entry m a) : payloadBase m a % 8 = 0 := by
  have h := he.payloadAligned
  have hb := he.bodyAligned
  unfold payloadBase
  omega

private theorem iterate (ha : admitted e m a) (he : Entry m a) (mode : Addr) (tail : List Event)
    (n b : Nat) (v : Addr) (limit : n < 50) (hs : Inside a b (8+8*(n+1))) (al : b % 8 = 0)
    (s172 : CPU) (H172 : Ready e a.preset 172 u s172) (mem : s172.mem = m)
    (ptr : s172.reg 5 = addr b) (acc : s172.reg 6 = v) (md : s172.reg 14 = mode)
    (cnt : s172.reg 15 = addr (n+1)) (body : s172.reg 11 = addr a.body) (out : s172.reg 12 = addr a.out)
    (next : ∀ u' t, Ready e a.preset 192 u' t → t.mem = m → t.reg 14 = mode →
      t.reg 11 = addr a.body → t.reg 12 = addr a.out → t.reg 6 = scan m b v (n+1) → Runs e m a u' t tail) :
    Runs e m a u s172 (loopLog e b tail (n+1)) := by
  induction n using Nat.strongRecOn generalizing b v s172 u with
  | ind n ih =>
  rw [loopLog]
  rw [scan] at next
  obtain ⟨u172,step172,H176⟩ := sliceRead (s := s172) ha he H172 (by decide) (by decide)
    5 (b+8) mem (hs.sub (by omega) (by omega))
    (by omega) 7 8 (by change s172.reg 5 + addr 8 = _;simp (config := {decide := true}) only [putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode172 _ _ H172.board)
  obtain ⟨s176,eq172⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s172 4) 7 (addr (u64At m (b+8))) := ⟨_,rfl⟩
  rw [← eq172] at step172 H176
  have mem176 : s176.mem = m := by rw [eq172,cpuPut_mem,cpuAdvance_mem];exact mem
  obtain ⟨u176,step176,H180⟩ := setReg (s := s176) H176 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode176 _ _ H176.board) (retireOr _ _ H176.agree H176.board ) rfl
    6 (v ||| limb m b 8) (by decide) (by change cpuPut _ 6 (s176.reg 6 ||| s176.reg 7) = _;simp (config := {decide := true}) only [eq172, putOther, putSelf, regPC, acc, limb] <;> rfl)
    (ev := quiet e 176) (Event.mk.injEq .. |>.mpr ⟨H176.pc,H176.sp,rfl,rfl⟩)
  obtain ⟨s180,eq176⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s176 4) 6 (v ||| limb m b 8) := ⟨_,rfl⟩
  rw [← eq176] at step176 H180
  have mem180 : s180.mem = m := by rw [eq176,cpuPut_mem,cpuAdvance_mem];exact mem176
  obtain ⟨u180,step180,H184⟩ := setReg (s := s180) H180 (by decide) (by decide) (addi 5 5 8)
    (by cases a.preset <;> decide) (decode180 _ _ H180.board) (retireAddi _ _ H180.agree H180.board _ _ _) rfl
    5 (addr (b+8)) (by decide) (by change cpuPut _ 5 (s180.reg 5 + addr 8) = _;simp (config := {decide := true}) only [eq176, eq172, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 180) (Event.mk.injEq .. |>.mpr ⟨H180.pc,H180.sp,rfl,rfl⟩)
  obtain ⟨s184,eq180⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s180 4) 5 (addr (b+8)) := ⟨_,rfl⟩
  rw [← eq180] at step180 H184
  have mem184 : s184.mem = m := by rw [eq180,cpuPut_mem,cpuAdvance_mem];exact mem180
  obtain ⟨u184,step184,H188⟩ := setReg (s := s184) H184 (by decide) (by decide) (addi 15 15 (-1))
    (by cases a.preset <;> decide) (decode184 _ _ H184.board) (retireAddi _ _ H184.agree H184.board _ _ _) rfl
    15 (addr n) (by decide) (by change cpuPut _ 15 (s184.reg 15 + (-1 : Addr)) = _;rw [← predecessor n,BitVec.sub_eq_add_neg];simp (config := {decide := true}) only [eq180, eq176, eq172, putOther, putSelf, regPC, cnt] <;> rfl)
    (ev := quiet e 184) (Event.mk.injEq .. |>.mpr ⟨H184.pc,H184.sp,rfl,rfl⟩)
  obtain ⟨s188,eq184⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s184 4) 15 (addr n) := ⟨_,rfl⟩
  rw [← eq184] at step184 H188
  have mem188 : s188.mem = m := by rw [eq184,cpuPut_mem,cpuAdvance_mem];exact mem184
  have flag188 : s188.reg 15 ≠ s188.reg 0 ↔ n ≠ 0 := by
    have z : s188.reg 0 = 0 := rfl
    rw [z,← nz (by omega : n ≤ 50)];simp (config := {decide := true}) only [eq184, putOther, putSelf, regPC] <;> rfl
  have taken188 : s188.pc + (8176#13).signExtend 64 = pcAt e 172 := by
    rw [show s188.pc = pcAt e 188 from H188.pc,pcAt,BitVec.add_assoc];rfl
  have cpu188 : cpuStep s188 (br 15 0 8176 .BNE) = {s188 with pc := pcAt e (if n ≠ 0 then 172 else 192)} := by
    change (if decide (s188.reg 15 ≠ s188.reg 0) then {s188 with pc := s188.pc + (8176#13).signExtend 64} else cpuAdvance s188 4) = _
    simp only [decide_eq_true_eq,flag188,taken188]
    split
    · rfl
    · exact congrArg (fun p => {s188 with pc := p}) (advanceAt (s := s188) H188.pc 4)
  obtain ⟨u188,step188,H192⟩ := branch (s := s188) H188 (by decide) (by decide) (br 15 0 8176 .BNE)
    (by cases a.preset <;> decide) (decode188 _ _ H188.board)
    (retireBne _ s188 H188.agree H188.board 15 0 8176 (by decide) (H188.even (by decide) (by decide))) rfl _ cpu188 rfl
  generalize pcAt e (if n ≠ 0 then 172 else 192) = pc188 at step188 H192
  let s192 := {s188 with pc := pc188}
  change Ready e a.preset (if n ≠ 0 then 172 else 192) u188 s192 at H192
  have rest : Runs e m a u188 s192 (loopLog e (b+8) tail n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)] at H192
      rw [loopLog]
      apply next _ _ H192 mem188
      · simp (config := {decide := true}) only [s192, eq184, eq180, eq176, eq172, putOther, putSelf, regPC, md] <;> rfl
      · simp (config := {decide := true}) only [s192, eq184, eq180, eq176, eq172, putOther, putSelf, regPC, body] <;> rfl
      · simp (config := {decide := true}) only [s192, eq184, eq180, eq176, eq172, putOther, putSelf, regPC, out] <;> rfl
      · simp (config := {decide := true}) only [s192, eq184, eq180, eq176, eq172, putOther, putSelf, regPC, scan] <;> rfl
    | succ k =>
      rw [ite_eq_left (by omega)] at H192
      apply ih k (by omega) (b+8) (v ||| limb m b 8) (by omega)
        (hs.sub (by omega) (by omega)) (by omega) _ H192 mem188
      · simp (config := {decide := true}) only [s192, eq184, eq180, eq176, eq172, putOther, putSelf, regPC, ptr] <;> rfl
      · simp (config := {decide := true}) only [s192, eq184, eq180, eq176, eq172, putOther, putSelf, regPC, acc] <;> rfl
      · simp (config := {decide := true}) only [s192, eq184, eq180, eq176, eq172, putOther, putSelf, regPC, md] <;> rfl
      · simp (config := {decide := true}) only [s192, eq184, eq180, eq176, eq172, putOther, putSelf, regPC, cnt] <;> rfl
      · simp (config := {decide := true}) only [s192, eq184, eq180, eq176, eq172, putOther, putSelf, regPC, body] <;> rfl
      · simp (config := {decide := true}) only [s192, eq184, eq180, eq176, eq172, putOther, putSelf, regPC, out] <;> rfl
      · exact next
  exact step172.pre (step176.pre (step180.pre (step184.pre (step188.pre (rest)))))

private theorem sweep (ha : admitted e m a) (he : Entry m a) (mode : Addr) (tail : List Event)
    (b : Nat) (v : Addr) (hs : Inside a b 544) (al : b % 8 = 0)
    (s44 : CPU) (H44 : Ready e a.preset 44 u s44) (mem : s44.mem = m)
    (ptr : s44.reg 5 = addr b) (acc : s44.reg 6 = v) (md : s44.reg 14 = mode)
    (body : s44.reg 11 = addr a.body) (out : s44.reg 12 = addr a.out)
    (next : ∀ u' t, Ready e a.preset 192 u' t → t.mem = m → t.reg 14 = mode →
      t.reg 11 = addr a.body → t.reg 12 = addr a.out →
      t.reg 6 = scan m b (suffix m b v) 50 → Runs e m a u' t tail) :
    Runs e m a u s44 (suffixLog e b tail) := by
  unfold suffixLog
  obtain ⟨u44,step44,H48⟩ := sliceRead (s := s44) ha he H44 (by decide) (by decide)
    5 (b+408) mem (hs.sub (by omega) (by omega))
    (by omega) 7 408 (by change s44.reg 5 + addr 408 = _;simp (config := {decide := true}) only [putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode44 _ _ H44.board)
  obtain ⟨s48,eq44⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s44 4) 7 (addr (u64At m (b+408))) := ⟨_,rfl⟩
  rw [← eq44] at step44 H48
  have mem48 : s48.mem = m := by rw [eq44,cpuPut_mem,cpuAdvance_mem];exact mem
  obtain ⟨u48,step48,H52⟩ := setReg (s := s48) H48 (by decide) (by decide) (shift 7 7 32 .SLLI)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board) (retireSll _ _ H48.agree H48.board _ _ _) rfl
    7 (limb m b 408 <<< 32) (by decide) (by change cpuPut _ 7 (s48.reg 7 <<< 32) = _;simp (config := {decide := true}) only [eq44, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  obtain ⟨s52,eq48⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s48 4) 7 (limb m b 408 <<< 32) := ⟨_,rfl⟩
  rw [← eq48] at step48 H52
  have mem52 : s52.mem = m := by rw [eq48,cpuPut_mem,cpuAdvance_mem];exact mem48
  obtain ⟨u52,step52,H56⟩ := setReg (s := s52) H52 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode52 _ _ H52.board) (retireOr _ _ H52.agree H52.board ) rfl
    6 (v ||| (limb m b 408 <<< 32)) (by decide) (by change cpuPut _ 6 (s52.reg 6 ||| s52.reg 7) = _;simp (config := {decide := true}) only [eq48, eq44, putOther, putSelf, regPC, acc] <;> rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  obtain ⟨s56,eq52⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s52 4) 6 (v ||| (limb m b 408 <<< 32)) := ⟨_,rfl⟩
  rw [← eq52] at step52 H56
  have mem56 : s56.mem = m := by rw [eq52,cpuPut_mem,cpuAdvance_mem];exact mem52
  obtain ⟨u56,step56,H60⟩ := sliceRead (s := s56) ha he H56 (by decide) (by decide)
    5 (b+416) mem56 (hs.sub (by omega) (by omega))
    (by omega) 7 416 (by change s56.reg 5 + addr 416 = _;simp (config := {decide := true}) only [eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode56 _ _ H56.board)
  obtain ⟨s60,eq56⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s56 4) 7 (addr (u64At m (b+416))) := ⟨_,rfl⟩
  rw [← eq56] at step56 H60
  have mem60 : s60.mem = m := by rw [eq56,cpuPut_mem,cpuAdvance_mem];exact mem56
  obtain ⟨u60,step60,H64⟩ := setReg (s := s60) H60 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode60 _ _ H60.board) (retireOr _ _ H60.agree H60.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416) (by decide) (by change cpuPut _ 6 (s60.reg 6 ||| s60.reg 7) = _;simp (config := {decide := true}) only [eq56, eq52, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  obtain ⟨s64,eq60⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s60 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416) := ⟨_,rfl⟩
  rw [← eq60] at step60 H64
  have mem64 : s64.mem = m := by rw [eq60,cpuPut_mem,cpuAdvance_mem];exact mem60
  obtain ⟨u64,step64,H68⟩ := sliceRead (s := s64) ha he H64 (by decide) (by decide)
    5 (b+424) mem64 (hs.sub (by omega) (by omega))
    (by omega) 7 424 (by change s64.reg 5 + addr 424 = _;simp (config := {decide := true}) only [eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode64 _ _ H64.board)
  obtain ⟨s68,eq64⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s64 4) 7 (addr (u64At m (b+424))) := ⟨_,rfl⟩
  rw [← eq64] at step64 H68
  have mem68 : s68.mem = m := by rw [eq64,cpuPut_mem,cpuAdvance_mem];exact mem64
  obtain ⟨u68,step68,H72⟩ := setReg (s := s68) H68 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode68 _ _ H68.board) (retireOr _ _ H68.agree H68.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424) (by decide) (by change cpuPut _ 6 (s68.reg 6 ||| s68.reg 7) = _;simp (config := {decide := true}) only [eq64, eq60, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  obtain ⟨s72,eq68⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s68 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424) := ⟨_,rfl⟩
  rw [← eq68] at step68 H72
  have mem72 : s72.mem = m := by rw [eq68,cpuPut_mem,cpuAdvance_mem];exact mem68
  obtain ⟨u72,step72,H76⟩ := sliceRead (s := s72) ha he H72 (by decide) (by decide)
    5 (b+432) mem72 (hs.sub (by omega) (by omega))
    (by omega) 7 432 (by change s72.reg 5 + addr 432 = _;simp (config := {decide := true}) only [eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode72 _ _ H72.board)
  obtain ⟨s76,eq72⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s72 4) 7 (addr (u64At m (b+432))) := ⟨_,rfl⟩
  rw [← eq72] at step72 H76
  have mem76 : s76.mem = m := by rw [eq72,cpuPut_mem,cpuAdvance_mem];exact mem72
  obtain ⟨u76,step76,H80⟩ := setReg (s := s76) H76 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode76 _ _ H76.board) (retireOr _ _ H76.agree H76.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432) (by decide) (by change cpuPut _ 6 (s76.reg 6 ||| s76.reg 7) = _;simp (config := {decide := true}) only [eq72, eq68, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  obtain ⟨s80,eq76⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s76 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432) := ⟨_,rfl⟩
  rw [← eq76] at step76 H80
  have mem80 : s80.mem = m := by rw [eq76,cpuPut_mem,cpuAdvance_mem];exact mem76
  obtain ⟨u80,step80,H84⟩ := sliceRead (s := s80) ha he H80 (by decide) (by decide)
    5 (b+440) mem80 (hs.sub (by omega) (by omega))
    (by omega) 7 440 (by change s80.reg 5 + addr 440 = _;simp (config := {decide := true}) only [eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode80 _ _ H80.board)
  obtain ⟨s84,eq80⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s80 4) 7 (addr (u64At m (b+440))) := ⟨_,rfl⟩
  rw [← eq80] at step80 H84
  have mem84 : s84.mem = m := by rw [eq80,cpuPut_mem,cpuAdvance_mem];exact mem80
  obtain ⟨u84,step84,H88⟩ := setReg (s := s84) H84 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode84 _ _ H84.board) (retireOr _ _ H84.agree H84.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440) (by decide) (by change cpuPut _ 6 (s84.reg 6 ||| s84.reg 7) = _;simp (config := {decide := true}) only [eq80, eq76, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  obtain ⟨s88,eq84⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s84 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440) := ⟨_,rfl⟩
  rw [← eq84] at step84 H88
  have mem88 : s88.mem = m := by rw [eq84,cpuPut_mem,cpuAdvance_mem];exact mem84
  obtain ⟨u88,step88,H92⟩ := sliceRead (s := s88) ha he H88 (by decide) (by decide)
    5 (b+456) mem88 (hs.sub (by omega) (by omega))
    (by omega) 7 456 (by change s88.reg 5 + addr 456 = _;simp (config := {decide := true}) only [eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode88 _ _ H88.board)
  obtain ⟨s92,eq88⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s88 4) 7 (addr (u64At m (b+456))) := ⟨_,rfl⟩
  rw [← eq88] at step88 H92
  have mem92 : s92.mem = m := by rw [eq88,cpuPut_mem,cpuAdvance_mem];exact mem88
  obtain ⟨u92,step92,H96⟩ := setReg (s := s92) H92 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode92 _ _ H92.board) (retireOr _ _ H92.agree H92.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456) (by decide) (by change cpuPut _ 6 (s92.reg 6 ||| s92.reg 7) = _;simp (config := {decide := true}) only [eq88, eq84, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  obtain ⟨s96,eq92⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s92 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456) := ⟨_,rfl⟩
  rw [← eq92] at step92 H96
  have mem96 : s96.mem = m := by rw [eq92,cpuPut_mem,cpuAdvance_mem];exact mem92
  obtain ⟨u96,step96,H100⟩ := sliceRead (s := s96) ha he H96 (by decide) (by decide)
    5 (b+464) mem96 (hs.sub (by omega) (by omega))
    (by omega) 7 464 (by change s96.reg 5 + addr 464 = _;simp (config := {decide := true}) only [eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode96 _ _ H96.board)
  obtain ⟨s100,eq96⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s96 4) 7 (addr (u64At m (b+464))) := ⟨_,rfl⟩
  rw [← eq96] at step96 H100
  have mem100 : s100.mem = m := by rw [eq96,cpuPut_mem,cpuAdvance_mem];exact mem96
  obtain ⟨u100,step100,H104⟩ := setReg (s := s100) H100 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode100 _ _ H100.board) (retireOr _ _ H100.agree H100.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464) (by decide) (by change cpuPut _ 6 (s100.reg 6 ||| s100.reg 7) = _;simp (config := {decide := true}) only [eq96, eq92, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  obtain ⟨s104,eq100⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s100 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464) := ⟨_,rfl⟩
  rw [← eq100] at step100 H104
  have mem104 : s104.mem = m := by rw [eq100,cpuPut_mem,cpuAdvance_mem];exact mem100
  obtain ⟨u104,step104,H108⟩ := sliceRead (s := s104) ha he H104 (by decide) (by decide)
    5 (b+472) mem104 (hs.sub (by omega) (by omega))
    (by omega) 7 472 (by change s104.reg 5 + addr 472 = _;simp (config := {decide := true}) only [eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode104 _ _ H104.board)
  obtain ⟨s108,eq104⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s104 4) 7 (addr (u64At m (b+472))) := ⟨_,rfl⟩
  rw [← eq104] at step104 H108
  have mem108 : s108.mem = m := by rw [eq104,cpuPut_mem,cpuAdvance_mem];exact mem104
  obtain ⟨u108,step108,H112⟩ := setReg (s := s108) H108 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode108 _ _ H108.board) (retireOr _ _ H108.agree H108.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472) (by decide) (by change cpuPut _ 6 (s108.reg 6 ||| s108.reg 7) = _;simp (config := {decide := true}) only [eq104, eq100, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  obtain ⟨s112,eq108⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s108 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472) := ⟨_,rfl⟩
  rw [← eq108] at step108 H112
  have mem112 : s112.mem = m := by rw [eq108,cpuPut_mem,cpuAdvance_mem];exact mem108
  obtain ⟨u112,step112,H116⟩ := sliceRead (s := s112) ha he H112 (by decide) (by decide)
    5 (b+480) mem112 (hs.sub (by omega) (by omega))
    (by omega) 7 480 (by change s112.reg 5 + addr 480 = _;simp (config := {decide := true}) only [eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode112 _ _ H112.board)
  obtain ⟨s116,eq112⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s112 4) 7 (addr (u64At m (b+480))) := ⟨_,rfl⟩
  rw [← eq112] at step112 H116
  have mem116 : s116.mem = m := by rw [eq112,cpuPut_mem,cpuAdvance_mem];exact mem112
  obtain ⟨u116,step116,H120⟩ := setReg (s := s116) H116 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode116 _ _ H116.board) (retireOr _ _ H116.agree H116.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480) (by decide) (by change cpuPut _ 6 (s116.reg 6 ||| s116.reg 7) = _;simp (config := {decide := true}) only [eq112, eq108, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  obtain ⟨s120,eq116⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s116 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480) := ⟨_,rfl⟩
  rw [← eq116] at step116 H120
  have mem120 : s120.mem = m := by rw [eq116,cpuPut_mem,cpuAdvance_mem];exact mem116
  obtain ⟨u120,step120,H124⟩ := sliceRead (s := s120) ha he H120 (by decide) (by decide)
    5 (b+488) mem120 (hs.sub (by omega) (by omega))
    (by omega) 7 488 (by change s120.reg 5 + addr 488 = _;simp (config := {decide := true}) only [eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode120 _ _ H120.board)
  obtain ⟨s124,eq120⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s120 4) 7 (addr (u64At m (b+488))) := ⟨_,rfl⟩
  rw [← eq120] at step120 H124
  have mem124 : s124.mem = m := by rw [eq120,cpuPut_mem,cpuAdvance_mem];exact mem120
  obtain ⟨u124,step124,H128⟩ := setReg (s := s124) H124 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode124 _ _ H124.board) (retireOr _ _ H124.agree H124.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488) (by decide) (by change cpuPut _ 6 (s124.reg 6 ||| s124.reg 7) = _;simp (config := {decide := true}) only [eq120, eq116, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  obtain ⟨s128,eq124⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s124 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488) := ⟨_,rfl⟩
  rw [← eq124] at step124 H128
  have mem128 : s128.mem = m := by rw [eq124,cpuPut_mem,cpuAdvance_mem];exact mem124
  obtain ⟨u128,step128,H132⟩ := sliceRead (s := s128) ha he H128 (by decide) (by decide)
    5 (b+496) mem128 (hs.sub (by omega) (by omega))
    (by omega) 7 496 (by change s128.reg 5 + addr 496 = _;simp (config := {decide := true}) only [eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode128 _ _ H128.board)
  obtain ⟨s132,eq128⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s128 4) 7 (addr (u64At m (b+496))) := ⟨_,rfl⟩
  rw [← eq128] at step128 H132
  have mem132 : s132.mem = m := by rw [eq128,cpuPut_mem,cpuAdvance_mem];exact mem128
  obtain ⟨u132,step132,H136⟩ := setReg (s := s132) H132 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode132 _ _ H132.board) (retireOr _ _ H132.agree H132.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496) (by decide) (by change cpuPut _ 6 (s132.reg 6 ||| s132.reg 7) = _;simp (config := {decide := true}) only [eq128, eq124, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 132) (Event.mk.injEq .. |>.mpr ⟨H132.pc,H132.sp,rfl,rfl⟩)
  obtain ⟨s136,eq132⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s132 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496) := ⟨_,rfl⟩
  rw [← eq132] at step132 H136
  have mem136 : s136.mem = m := by rw [eq132,cpuPut_mem,cpuAdvance_mem];exact mem132
  obtain ⟨u136,step136,H140⟩ := sliceRead (s := s136) ha he H136 (by decide) (by decide)
    5 (b+504) mem136 (hs.sub (by omega) (by omega))
    (by omega) 7 504 (by change s136.reg 5 + addr 504 = _;simp (config := {decide := true}) only [eq132, eq128, eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode136 _ _ H136.board)
  obtain ⟨s140,eq136⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s136 4) 7 (addr (u64At m (b+504))) := ⟨_,rfl⟩
  rw [← eq136] at step136 H140
  have mem140 : s140.mem = m := by rw [eq136,cpuPut_mem,cpuAdvance_mem];exact mem136
  obtain ⟨u140,step140,H144⟩ := setReg (s := s140) H140 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode140 _ _ H140.board) (retireOr _ _ H140.agree H140.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504) (by decide) (by change cpuPut _ 6 (s140.reg 6 ||| s140.reg 7) = _;simp (config := {decide := true}) only [eq136, eq132, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 140) (Event.mk.injEq .. |>.mpr ⟨H140.pc,H140.sp,rfl,rfl⟩)
  obtain ⟨s144,eq140⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s140 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504) := ⟨_,rfl⟩
  rw [← eq140] at step140 H144
  have mem144 : s144.mem = m := by rw [eq140,cpuPut_mem,cpuAdvance_mem];exact mem140
  obtain ⟨u144,step144,H148⟩ := sliceRead (s := s144) ha he H144 (by decide) (by decide)
    5 (b+512) mem144 (hs.sub (by omega) (by omega))
    (by omega) 7 512 (by change s144.reg 5 + addr 512 = _;simp (config := {decide := true}) only [eq140, eq136, eq132, eq128, eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode144 _ _ H144.board)
  obtain ⟨s148,eq144⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s144 4) 7 (addr (u64At m (b+512))) := ⟨_,rfl⟩
  rw [← eq144] at step144 H148
  have mem148 : s148.mem = m := by rw [eq144,cpuPut_mem,cpuAdvance_mem];exact mem144
  obtain ⟨u148,step148,H152⟩ := setReg (s := s148) H148 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode148 _ _ H148.board) (retireOr _ _ H148.agree H148.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512) (by decide) (by change cpuPut _ 6 (s148.reg 6 ||| s148.reg 7) = _;simp (config := {decide := true}) only [eq144, eq140, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 148) (Event.mk.injEq .. |>.mpr ⟨H148.pc,H148.sp,rfl,rfl⟩)
  obtain ⟨s152,eq148⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s148 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512) := ⟨_,rfl⟩
  rw [← eq148] at step148 H152
  have mem152 : s152.mem = m := by rw [eq148,cpuPut_mem,cpuAdvance_mem];exact mem148
  obtain ⟨u152,step152,H156⟩ := sliceRead (s := s152) ha he H152 (by decide) (by decide)
    5 (b+520) mem152 (hs.sub (by omega) (by omega))
    (by omega) 7 520 (by change s152.reg 5 + addr 520 = _;simp (config := {decide := true}) only [eq148, eq144, eq140, eq136, eq132, eq128, eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode152 _ _ H152.board)
  obtain ⟨s156,eq152⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s152 4) 7 (addr (u64At m (b+520))) := ⟨_,rfl⟩
  rw [← eq152] at step152 H156
  have mem156 : s156.mem = m := by rw [eq152,cpuPut_mem,cpuAdvance_mem];exact mem152
  obtain ⟨u156,step156,H160⟩ := setReg (s := s156) H156 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode156 _ _ H156.board) (retireOr _ _ H156.agree H156.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512 ||| limb m b 520) (by decide) (by change cpuPut _ 6 (s156.reg 6 ||| s156.reg 7) = _;simp (config := {decide := true}) only [eq152, eq148, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 156) (Event.mk.injEq .. |>.mpr ⟨H156.pc,H156.sp,rfl,rfl⟩)
  obtain ⟨s160,eq156⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s156 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512 ||| limb m b 520) := ⟨_,rfl⟩
  rw [← eq156] at step156 H160
  have mem160 : s160.mem = m := by rw [eq156,cpuPut_mem,cpuAdvance_mem];exact mem156
  obtain ⟨u160,step160,H164⟩ := sliceRead (s := s160) ha he H160 (by decide) (by decide)
    5 (b+536) mem160 (hs.sub (by omega) (by omega))
    (by omega) 7 536 (by change s160.reg 5 + addr 536 = _;simp (config := {decide := true}) only [eq156, eq152, eq148, eq144, eq140, eq136, eq132, eq128, eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode160 _ _ H160.board)
  obtain ⟨s164,eq160⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s160 4) 7 (addr (u64At m (b+536))) := ⟨_,rfl⟩
  rw [← eq160] at step160 H164
  have mem164 : s164.mem = m := by rw [eq160,cpuPut_mem,cpuAdvance_mem];exact mem160
  obtain ⟨u164,step164,H168⟩ := setReg (s := s164) H164 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode164 _ _ H164.board) (retireOr _ _ H164.agree H164.board ) rfl
    6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512 ||| limb m b 520 ||| limb m b 536) (by decide) (by change cpuPut _ 6 (s164.reg 6 ||| s164.reg 7) = _;simp (config := {decide := true}) only [eq160, eq156, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 164) (Event.mk.injEq .. |>.mpr ⟨H164.pc,H164.sp,rfl,rfl⟩)
  obtain ⟨s168,eq164⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s164 4) 6 (v ||| (limb m b 408 <<< 32) ||| limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 ||| limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 ||| limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512 ||| limb m b 520 ||| limb m b 536) := ⟨_,rfl⟩
  rw [← eq164] at step164 H168
  have mem168 : s168.mem = m := by rw [eq164,cpuPut_mem,cpuAdvance_mem];exact mem164
  obtain ⟨u168,step168,H172⟩ := setReg (s := s168) H168 (by decide) (by decide) (addi 15 0 50)
    (by cases a.preset <;> decide) (decode168 _ _ H168.board) (retireAddi _ _ H168.agree H168.board _ _ _) rfl
    15 (50) (by decide) (rfl)
    (ev := quiet e 168) (Event.mk.injEq .. |>.mpr ⟨H168.pc,H168.sp,rfl,rfl⟩)
  obtain ⟨s172,eq168⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s168 4) 15 (50) := ⟨_,rfl⟩
  rw [← eq168] at step168 H172
  have mem172 : s172.mem = m := by rw [eq168,cpuPut_mem,cpuAdvance_mem];exact mem168
  exact step44.pre (step48.pre (step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (step76.pre (step80.pre (step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (step104.pre (step108.pre (step112.pre (step116.pre (step120.pre (step124.pre (step128.pre (step132.pre (step136.pre (step140.pre (step144.pre (step148.pre (step152.pre (step156.pre (step160.pre (step164.pre (step168.pre (iterate ha he mode tail 49 b (suffix m b v) (by decide)
    (hs.sub (by omega) (by omega)) al s172 H172 mem172
    (by simp (config := {decide := true}) only [eq168, eq164, eq160, eq156, eq152, eq148, eq144, eq140, eq136, eq132, eq128, eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, ptr] <;> rfl)
    (by simp (config := {decide := true}) only [eq168, eq164, putOther, putSelf, regPC, suffix] <;> rfl)
    (by simp (config := {decide := true}) only [eq168, eq164, eq160, eq156, eq152, eq148, eq144, eq140, eq136, eq132, eq128, eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, md] <;> rfl)
    (by simp (config := {decide := true}) only [eq168, eq164, eq160, eq156, eq152, eq148, eq144, eq140, eq136, eq132, eq128, eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, al] <;> rfl)
    (by simp (config := {decide := true}) only [eq168, eq164, eq160, eq156, eq152, eq148, eq144, eq140, eq136, eq132, eq128, eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, body] <;> rfl)
    (by simp (config := {decide := true}) only [eq168, eq164, eq160, eq156, eq152, eq148, eq144, eq140, eq136, eq132, eq128, eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, putOther, putSelf, regPC, out] <;> rfl)
    next))))))))))))))))))))))))))))))))

private theorem positive (ha : admitted e m a) (he : Entry m a)
    (s228 : CPU) (H228 : Ready e a.preset 228 u s228) (mem : s228.mem = m)
    (out : s228.reg 12 = addr a.out) (hit : ref m a = 1) :
    Runs e m a u s228 (quiet e 228 :: doneLog e a) := by
  obtain ⟨u228,step228,H232⟩ := setReg (s := s228) H228 (by decide) (by decide) (addi 14 0 1)
    (by cases a.preset <;> decide) (decode228 _ _ H228.board) (retireAddi _ _ H228.agree H228.board _ _ _) rfl
    14 (1) (by decide) (rfl)
    (ev := quiet e 228) (Event.mk.injEq .. |>.mpr ⟨H228.pc,H228.sp,rfl,rfl⟩)
  let s232 := cpuPut (cpuAdvance s228 4) 14 (1)
  exact step228.pre (publishResult ha he s232 H232 mem
    (by simp (config := {decide := true}) only [s232,putOther,out]) 1
    (by simp (config := {decide := true}) only [s232,putSelf] <;> rfl) (by decide) hit)

private theorem payloadExit (ha : admitted e m a) (he : Entry m a) (hh : headerFold m a = 0)
    (s192 : CPU) (H192 : Ready e a.preset 192 u s192) (mem : s192.mem = m)
    (md : s192.reg 14 = 1) (_body : s192.reg 11 = addr a.body)
    (out : s192.reg 12 = addr a.out) (acc : s192.reg 6 = payloadFold m a) :
    Runs e m a u s192 (quiet e 192 :: if payloadFold m a = 0 then
      quiet e 196 :: quiet e 220 :: quiet e 224 :: doneLog e a else quiet e 228 :: doneLog e a) := by
  have flag192 : s192.reg 6 ≠ s192.reg 0 ↔ payloadFold m a ≠ 0 := by
    rw [acc];rfl
  have taken192 : s192.pc + (36#13).signExtend 64 = pcAt e 228 := by
    rw [show s192.pc = pcAt e 192 from H192.pc,pcAt,BitVec.add_assoc];rfl
  have cpu192 : cpuStep s192 (br 6 0 36 .BNE) = {s192 with pc := pcAt e (if payloadFold m a ≠ 0 then 228 else 196)} := by
    change (if decide (s192.reg 6 ≠ s192.reg 0) then {s192 with pc := s192.pc + (36#13).signExtend 64} else cpuAdvance s192 4) = _
    simp only [decide_eq_true_eq,flag192,taken192]
    split
    · rfl
    · exact congrArg (fun p => {s192 with pc := p}) (advanceAt (s := s192) H192.pc 4)
  obtain ⟨u192,step192,H196⟩ := branch (s := s192) H192 (by decide) (by decide) (br 6 0 36 .BNE)
    (by cases a.preset <;> decide) (decode192 _ _ H192.board)
    (retireBne _ s192 H192.agree H192.board 6 0 36 (by decide) (H192.even (by decide) (by decide))) rfl _ cpu192 rfl
  generalize pcAt e (if payloadFold m a ≠ 0 then 228 else 196) = pc192 at step192 H196
  let s196 := {s192 with pc := pc192}
  change Ready e a.preset (if payloadFold m a ≠ 0 then 228 else 196) u192 s196 at H196
  by_cases h : payloadFold m a = 0
  case neg =>
    rw [ite_eq_left h] at H196
    rw [ite_eq_right h]
    exact step192.pre (positive ha he s196 H196 mem out
      (by rw [equation he,ite_eq_left hh,ite_eq_right h]))
  rw [ite_eq_right (fun hn => hn h)] at H196
  rw [ite_eq_left h]
  have flag : s196.reg 14 = 1 := md
  have flag196 : s196.reg 14 ≠ s196.reg 0 ↔ (1#64) ≠ 0 := by
    rw [flag];rfl
  have taken196 : s196.pc + (24#13).signExtend 64 = pcAt e 220 := by
    rw [show s196.pc = pcAt e 196 from H196.pc,pcAt,BitVec.add_assoc];rfl
  have cpu196 : cpuStep s196 (br 14 0 24 .BNE) = {s196 with pc := pcAt e (if (1#64) ≠ 0 then 220 else 200)} := by
    change (if decide (s196.reg 14 ≠ s196.reg 0) then {s196 with pc := s196.pc + (24#13).signExtend 64} else cpuAdvance s196 4) = _
    simp only [decide_eq_true_eq,flag196,taken196]
    split
    · rfl
    · exact congrArg (fun p => {s196 with pc := p}) (advanceAt (s := s196) H196.pc 4)
  obtain ⟨u196,step196,H200⟩ := branch (s := s196) H196 (by decide) (by decide) (br 14 0 24 .BNE)
    (by cases a.preset <;> decide) (decode196 _ _ H196.board)
    (retireBne _ s196 H196.agree H196.board 14 0 24 (by decide) (H196.even (by decide) (by decide))) rfl _ cpu196 rfl
  generalize pcAt e (if (1#64) ≠ 0 then 220 else 200) = pc196 at step196 H200
  let s200 := {s196 with pc := pc196}
  change Ready e a.preset (if (1#64) ≠ 0 then 220 else 200) u196 s200 at H200
  rw [ite_eq_left (by decide)] at H200
  let s220 := s200
  have H220 : Ready e a.preset 220 u196 s220 := H200
  obtain ⟨u220,step220,H224⟩ := setReg (s := s220) H220 (by decide) (by decide) (addi 14 0 0)
    (by cases a.preset <;> decide) (decode220 _ _ H220.board) (retireAddi _ _ H220.agree H220.board _ _ _) rfl
    14 (0) (by decide) (rfl)
    (ev := quiet e 220) (Event.mk.injEq .. |>.mpr ⟨H220.pc,H220.sp,rfl,rfl⟩)
  let s224 := cpuPut (cpuAdvance s220 4) 14 (0)
  have flag224 : s224.reg 0 = s224.reg 0 ↔ True := by
    simp
  have taken224 : s224.pc + (8#13).signExtend 64 = pcAt e 232 := by
    rw [show s224.pc = pcAt e 224 from H224.pc,pcAt,BitVec.add_assoc];rfl
  have cpu224 : cpuStep s224 (br 0 0 8 .BEQ) = {s224 with pc := pcAt e (if True then 232 else 228)} := by
    change (if decide (s224.reg 0 = s224.reg 0) then {s224 with pc := s224.pc + (8#13).signExtend 64} else cpuAdvance s224 4) = _
    simp only [decide_eq_true_eq,flag224,taken224]
    split
    · rfl
    · exact congrArg (fun p => {s224 with pc := p}) (advanceAt (s := s224) H224.pc 4)
  obtain ⟨u224,step224,H228⟩ := branch (s := s224) H224 (by decide) (by decide) (br 0 0 8 .BEQ)
    (by cases a.preset <;> decide) (decode224 _ _ H224.board)
    (retireBeq _ s224 H224.agree H224.board 0 0 8 (by decide) (H224.even (by decide) (by decide))) rfl _ cpu224 rfl
  generalize pcAt e (if True then 232 else 228) = pc224 at step224 H228
  let s228 := {s224 with pc := pc224}
  change Ready e a.preset (if True then 232 else 228) u224 s228 at H228
  rw [ite_eq_left trivial] at H228
  exact step192.pre (step196.pre (step220.pre (step224.pre (publishResult ha he s228 H228 mem
    (by simp (config := {decide := true}) only [s228,regPC,s224,putOther] <;> exact out) 0
    (by simp (config := {decide := true}) only [s228,regPC,s224,putSelf] <;> rfl) (by decide)
    (by rw [equation he,ite_eq_left hh,ite_eq_left h])))))

private theorem second (ha : admitted e m a) (he : Entry m a) (hh : headerFold m a = 0)
    (s200 : CPU) (H200 : Ready e a.preset 200 u s200) (mem : s200.mem = m)
    (body : s200.reg 11 = addr a.body) (out : s200.reg 12 = addr a.out) :
    Runs e m a u s200 (secondLog e m a) := by
  unfold secondLog
  obtain ⟨u200,step200,H204⟩ := sliceRead (s := s200) ha he H200 (by decide) (by decide)
    11 (a.body+payloadPart a.preset) mem (pptr he)
    (by have := he.bodyAligned; cases a.preset <;> simp only [payloadPart] <;> omega) 5 (BitVec.ofNat 12 (payloadPart a.preset)) (by rw [body];unfold addr;rw [BitVec.ofNat_add]; cases a.preset <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode200 _ _ H200.board)
  obtain ⟨s204,eq200⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s200 4) 5 (addr (u64At m (a.body+payloadPart a.preset))) := ⟨_,rfl⟩
  rw [← eq200] at step200 H204
  have mem204 : s204.mem = m := by rw [eq200,cpuPut_mem,cpuAdvance_mem];exact mem
  obtain ⟨u204,step204,H208⟩ := setReg (s := s204) H204 (by decide) (by decide) (alu 5 11 5 .ADD)
    (by cases a.preset <;> decide) (decode204 _ _ H204.board) (retireAdd _ _ H204.agree H204.board _ _ _) rfl
    5 (addr (payloadBase m a)) (by decide) (by change cpuPut _ 5 (s204.reg 11 + s204.reg 5) = _;simp (config := {decide := true}) only [eq200, putOther, putSelf, regPC, body, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 204) (Event.mk.injEq .. |>.mpr ⟨H204.pc,H204.sp,rfl,rfl⟩)
  obtain ⟨s208,eq204⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s204 4) 5 (addr (payloadBase m a)) := ⟨_,rfl⟩
  rw [← eq204] at step204 H208
  have mem208 : s208.mem = m := by rw [eq204,cpuPut_mem,cpuAdvance_mem];exact mem204
  obtain ⟨u208,step208,H212⟩ := setReg (s := s208) H208 (by decide) (by decide) (addi 14 0 1)
    (by cases a.preset <;> decide) (decode208 _ _ H208.board) (retireAddi _ _ H208.agree H208.board _ _ _) rfl
    14 (1) (by decide) (rfl)
    (ev := quiet e 208) (Event.mk.injEq .. |>.mpr ⟨H208.pc,H208.sp,rfl,rfl⟩)
  obtain ⟨s212,eq208⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s208 4) 14 (1) := ⟨_,rfl⟩
  rw [← eq208] at step208 H212
  have mem212 : s212.mem = m := by rw [eq208,cpuPut_mem,cpuAdvance_mem];exact mem208
  obtain ⟨u212,step212,H216⟩ := setReg (s := s212) H212 (by decide) (by decide) (addi 6 0 0)
    (by cases a.preset <;> decide) (decode212 _ _ H212.board) (retireAddi _ _ H212.agree H212.board _ _ _) rfl
    6 (0) (by decide) (rfl)
    (ev := quiet e 212) (Event.mk.injEq .. |>.mpr ⟨H212.pc,H212.sp,rfl,rfl⟩)
  obtain ⟨s216,eq212⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s212 4) 6 (0) := ⟨_,rfl⟩
  rw [← eq212] at step212 H216
  have mem216 : s216.mem = m := by rw [eq212,cpuPut_mem,cpuAdvance_mem];exact mem212
  have flag216 : s216.reg 0 = s216.reg 0 ↔ True := by
    simp
  have taken216 : s216.pc + (8020#13).signExtend 64 = pcAt e 44 := by
    rw [show s216.pc = pcAt e 216 from H216.pc,pcAt,BitVec.add_assoc];rfl
  have cpu216 : cpuStep s216 (br 0 0 8020 .BEQ) = {s216 with pc := pcAt e (if True then 44 else 220)} := by
    change (if decide (s216.reg 0 = s216.reg 0) then {s216 with pc := s216.pc + (8020#13).signExtend 64} else cpuAdvance s216 4) = _
    simp only [decide_eq_true_eq,flag216,taken216]
    split
    · rfl
    · exact congrArg (fun p => {s216 with pc := p}) (advanceAt (s := s216) H216.pc 4)
  obtain ⟨u216,step216,H220⟩ := branch (s := s216) H216 (by decide) (by decide) (br 0 0 8020 .BEQ)
    (by cases a.preset <;> decide) (decode216 _ _ H216.board)
    (retireBeq _ s216 H216.agree H216.board 0 0 8020 (by decide) (H216.even (by decide) (by decide))) rfl _ cpu216 rfl
  generalize pcAt e (if True then 44 else 220) = pc216 at step216 H220
  let s220 := {s216 with pc := pc216}
  change Ready e a.preset (if True then 44 else 220) u216 s220 at H220
  rw [ite_eq_left trivial] at H220
  exact step200.pre (step204.pre (step208.pre (step212.pre (step216.pre (sweep ha he 1 _ (payloadBase m a) 0 (pspan he) (pAligned he) s220 H220 mem216
    (by simp (config := {decide := true}) only [s220, eq212, eq208, eq204, eq200, putOther, putSelf, regPC, body] <;> rfl)
    (by simp (config := {decide := true}) only [s220, eq212, eq208, eq204, eq200, putOther, putSelf, regPC, body] <;> rfl)
    (by simp (config := {decide := true}) only [s220, eq212, eq208, eq204, eq200, putOther, putSelf, regPC, body] <;> rfl)
    (by simp (config := {decide := true}) only [s220, eq212, eq208, eq204, eq200, putOther, putSelf, regPC, body] <;> rfl)
    (by simp (config := {decide := true}) only [s220, eq212, eq208, eq204, eq200, putOther, putSelf, regPC, out] <;> rfl)
    (fun _ => payloadExit ha he hh))))))

private theorem headerExit (ha : admitted e m a) (he : Entry m a)
    (s192 : CPU) (H192 : Ready e a.preset 192 u s192) (mem : s192.mem = m)
    (md : s192.reg 14 = 0) (body : s192.reg 11 = addr a.body)
    (out : s192.reg 12 = addr a.out) (acc : s192.reg 6 = headerFold m a) :
    Runs e m a u s192 (quiet e 192 :: if headerFold m a = 0 then
      quiet e 196 :: secondLog e m a else quiet e 228 :: doneLog e a) := by
  have flag192 : s192.reg 6 ≠ s192.reg 0 ↔ headerFold m a ≠ 0 := by
    rw [acc];rfl
  have taken192 : s192.pc + (36#13).signExtend 64 = pcAt e 228 := by
    rw [show s192.pc = pcAt e 192 from H192.pc,pcAt,BitVec.add_assoc];rfl
  have cpu192 : cpuStep s192 (br 6 0 36 .BNE) = {s192 with pc := pcAt e (if headerFold m a ≠ 0 then 228 else 196)} := by
    change (if decide (s192.reg 6 ≠ s192.reg 0) then {s192 with pc := s192.pc + (36#13).signExtend 64} else cpuAdvance s192 4) = _
    simp only [decide_eq_true_eq,flag192,taken192]
    split
    · rfl
    · exact congrArg (fun p => {s192 with pc := p}) (advanceAt (s := s192) H192.pc 4)
  obtain ⟨u192,step192,H196⟩ := branch (s := s192) H192 (by decide) (by decide) (br 6 0 36 .BNE)
    (by cases a.preset <;> decide) (decode192 _ _ H192.board)
    (retireBne _ s192 H192.agree H192.board 6 0 36 (by decide) (H192.even (by decide) (by decide))) rfl _ cpu192 rfl
  generalize pcAt e (if headerFold m a ≠ 0 then 228 else 196) = pc192 at step192 H196
  let s196 := {s192 with pc := pc192}
  change Ready e a.preset (if headerFold m a ≠ 0 then 228 else 196) u192 s196 at H196
  by_cases h : headerFold m a = 0
  case neg =>
    rw [ite_eq_left h] at H196
    rw [ite_eq_right h]
    exact step192.pre (positive ha he s196 H196 mem out
      (by rw [equation he,ite_eq_right h]))
  rw [ite_eq_right (fun hn => hn h)] at H196
  rw [ite_eq_left h]
  have flag : s196.reg 14 = 0 := md
  have flag196 : s196.reg 14 ≠ s196.reg 0 ↔ (0#64) ≠ 0 := by
    rw [flag];rfl
  have taken196 : s196.pc + (24#13).signExtend 64 = pcAt e 220 := by
    rw [show s196.pc = pcAt e 196 from H196.pc,pcAt,BitVec.add_assoc];rfl
  have cpu196 : cpuStep s196 (br 14 0 24 .BNE) = {s196 with pc := pcAt e (if (0#64) ≠ 0 then 220 else 200)} := by
    change (if decide (s196.reg 14 ≠ s196.reg 0) then {s196 with pc := s196.pc + (24#13).signExtend 64} else cpuAdvance s196 4) = _
    simp only [decide_eq_true_eq,flag196,taken196]
    split
    · rfl
    · exact congrArg (fun p => {s196 with pc := p}) (advanceAt (s := s196) H196.pc 4)
  obtain ⟨u196,step196,H200⟩ := branch (s := s196) H196 (by decide) (by decide) (br 14 0 24 .BNE)
    (by cases a.preset <;> decide) (decode196 _ _ H196.board)
    (retireBne _ s196 H196.agree H196.board 14 0 24 (by decide) (H196.even (by decide) (by decide))) rfl _ cpu196 rfl
  generalize pcAt e (if (0#64) ≠ 0 then 220 else 200) = pc196 at step196 H200
  let s200 := {s196 with pc := pc196}
  change Ready e a.preset (if (0#64) ≠ 0 then 220 else 200) u196 s200 at H200
  rw [ite_eq_right (by decide)] at H200
  exact step192.pre (step196.pre (second ha he h s200 H200 mem body out))

private theorem startBody (ha : admitted e m a) (he : Entry m a)
    (s0 : CPU) (H0 : Ready e a.preset 0 u s0) (mem : s0.mem = m)
    (arg0 : s0.reg 10 = addr a.state) (arg1 : s0.reg 11 = addr a.body) (arg2 : s0.reg 12 = addr a.out) :
    Runs e m a u s0 (footprint e m a) := by
  unfold footprint
  obtain ⟨u0,step0,H4⟩ := setReg (s := s0) H0 (by decide) (by decide) (high a.preset)
    (by cases a.preset <;> decide) (decode0 _ _ H0.board) (retireHigh a.preset _ _ H0.agree H0.board ) rfl
    5 (((upper a.preset +++ 0#12).signExtend 64)) (by decide) (rfl)
    (ev := quiet e 0) (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩)
  obtain ⟨s4,eq0⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s0 4) 5 (((upper a.preset +++ 0#12).signExtend 64)) := ⟨_,rfl⟩
  rw [← eq0] at step0 H4
  have mem4 : s4.mem = m := by rw [eq0,cpuPut_mem,cpuAdvance_mem];exact mem
  obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by decide) (addi 5 5 (lower a.preset))
    (by cases a.preset <;> decide) (decode4 _ _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
    5 (addr (headerPart a.preset)) (by decide) (by change cpuPut _ 5 (s4.reg 5 + (lower a.preset).signExtend 64) = _;rw [eq0,putSelf _ _ _ _ (by decide)];cases a.preset <;> rfl)
    (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  obtain ⟨s8,eq4⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s4 4) 5 (addr (headerPart a.preset)) := ⟨_,rfl⟩
  rw [← eq4] at step4 H8
  have mem8 : s8.mem = m := by rw [eq4,cpuPut_mem,cpuAdvance_mem];exact mem4
  obtain ⟨u8,step8,H12⟩ := setReg (s := s8) H8 (by decide) (by decide) (alu 5 10 5 .ADD)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board) (retireAdd _ _ H8.agree H8.board _ _ _) rfl
    5 (addr (a.state+headerPart a.preset)) (by decide) (by change cpuPut _ 5 (s8.reg 10 + s8.reg 5) = _;simp (config := {decide := true}) only [eq4, eq0, putOther, putSelf, regPC, arg0, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  obtain ⟨s12,eq8⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s8 4) 5 (addr (a.state+headerPart a.preset)) := ⟨_,rfl⟩
  rw [← eq8] at step8 H12
  have mem12 : s12.mem = m := by rw [eq8,cpuPut_mem,cpuAdvance_mem];exact mem8
  obtain ⟨u12,step12,H16⟩ := sliceRead (s := s12) ha he H12 (by decide) (by decide)
    5 (a.state+headerPart a.preset) mem12 (hptr he)
    (by have h : a.state % 8 = 0 := he.stateAligned; cases a.preset <;> simp only [headerPart] <;> omega) 5 0 (by change s12.reg 5 + 0#64 = _;rw [BitVec.add_zero];simp (config := {decide := true}) only [eq8, putOther, putSelf, regPC, BitVec.add_zero] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode12 _ _ H12.board)
  obtain ⟨s16,eq12⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s12 4) 5 (addr (u64At m (a.state+headerPart a.preset))) := ⟨_,rfl⟩
  rw [← eq12] at step12 H16
  have mem16 : s16.mem = m := by rw [eq12,cpuPut_mem,cpuAdvance_mem];exact mem12
  obtain ⟨u16,step16,H20⟩ := setReg (s := s16) H16 (by decide) (by decide) (alu 5 10 5 .ADD)
    (by cases a.preset <;> decide) (decode16 _ _ H16.board) (retireAdd _ _ H16.agree H16.board _ _ _) rfl
    5 (addr (hbase m a)) (by decide) (by change cpuPut _ 5 (s16.reg 10 + s16.reg 5) = _;simp (config := {decide := true}) only [eq12, eq8, eq4, eq0, putOther, putSelf, regPC, arg0, ← BitVec.ofNat_add] <;> rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  obtain ⟨s20,eq16⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s16 4) 5 (addr (hbase m a)) := ⟨_,rfl⟩
  rw [← eq16] at step16 H20
  have mem20 : s20.mem = m := by rw [eq16,cpuPut_mem,cpuAdvance_mem];exact mem16
  obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (addi 14 0 0)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board) (retireAddi _ _ H20.agree H20.board _ _ _) rfl
    14 (0) (by decide) (rfl)
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  obtain ⟨s24,eq20⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s20 4) 14 (0) := ⟨_,rfl⟩
  rw [← eq20] at step20 H24
  have mem24 : s24.mem = m := by rw [eq20,cpuPut_mem,cpuAdvance_mem];exact mem20
  obtain ⟨u24,step24,H28⟩ := sliceRead (s := s24) ha he H24 (by decide) (by decide)
    5 (hbase m a+528) mem24 ((hspan he).sub (by omega) (by omega))
    (by have := hAligned he;omega) 6 528 (by change s24.reg 5 + addr 528 = _;simp (config := {decide := true}) only [eq20, eq16, eq12, eq8, eq4, eq0, putOther, putSelf, regPC, arg0, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode24 _ _ H24.board)
  obtain ⟨s28,eq24⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s24 4) 6 (addr (u64At m (hbase m a+528))) := ⟨_,rfl⟩
  rw [← eq24] at step24 H28
  have mem28 : s28.mem = m := by rw [eq24,cpuPut_mem,cpuAdvance_mem];exact mem24
  obtain ⟨u28,step28,H32⟩ := sliceRead (s := s28) ha he H28 (by decide) (by decide)
    5 (hbase m a+544) mem28 ((hspan he).sub (by omega) (by omega))
    (by have := hAligned he;omega) 7 544 (by change s28.reg 5 + addr 544 = _;simp (config := {decide := true}) only [eq24, eq20, eq16, eq12, eq8, eq4, eq0, putOther, putSelf, regPC, arg0, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode28 _ _ H28.board)
  obtain ⟨s32,eq28⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s28 4) 7 (addr (u64At m (hbase m a+544))) := ⟨_,rfl⟩
  rw [← eq28] at step28 H32
  have mem32 : s32.mem = m := by rw [eq28,cpuPut_mem,cpuAdvance_mem];exact mem28
  obtain ⟨u32,step32,H36⟩ := setReg (s := s32) H32 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board) (retireOr _ _ H32.agree H32.board ) rfl
    6 (limb m (hbase m a) 528 ||| limb m (hbase m a) 544) (by decide) (by change cpuPut _ 6 (s32.reg 6 ||| s32.reg 7) = _;simp (config := {decide := true}) only [eq28, eq24, putOther, putSelf, regPC, limb] <;> rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  obtain ⟨s36,eq32⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s32 4) 6 (limb m (hbase m a) 528 ||| limb m (hbase m a) 544) := ⟨_,rfl⟩
  rw [← eq32] at step32 H36
  have mem36 : s36.mem = m := by rw [eq32,cpuPut_mem,cpuAdvance_mem];exact mem32
  obtain ⟨u36,step36,H40⟩ := sliceRead (s := s36) ha he H36 (by decide) (by decide)
    5 (hbase m a+552) mem36 ((hspan he).sub (by omega) (by omega))
    (by have := hAligned he;omega) 7 552 (by change s36.reg 5 + addr 552 = _;simp (config := {decide := true}) only [eq32, eq28, eq24, eq20, eq16, eq12, eq8, eq4, eq0, putOther, putSelf, regPC, arg0, ← BitVec.ofNat_add] <;> rfl)
    (by decide) (by cases a.preset <;> decide) (decode36 _ _ H36.board)
  obtain ⟨s40,eq36⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s36 4) 7 (addr (u64At m (hbase m a+552))) := ⟨_,rfl⟩
  rw [← eq36] at step36 H40
  have mem40 : s40.mem = m := by rw [eq36,cpuPut_mem,cpuAdvance_mem];exact mem36
  obtain ⟨u40,step40,H44⟩ := setReg (s := s40) H40 (by decide) (by decide) (alu 6 6 7 .OR)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board) (retireOr _ _ H40.agree H40.board ) rfl
    6 (seed m (hbase m a)) (by decide) (by change cpuPut _ 6 (s40.reg 6 ||| s40.reg 7) = _;simp (config := {decide := true}) only [eq36, eq32, putOther, putSelf, regPC, seed, limb] <;> rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  obtain ⟨s44,eq40⟩ : ∃ tmp : CPU, tmp = cpuPut (cpuAdvance s40 4) 6 (seed m (hbase m a)) := ⟨_,rfl⟩
  rw [← eq40] at step40 H44
  have mem44 : s44.mem = m := by rw [eq40,cpuPut_mem,cpuAdvance_mem];exact mem40
  exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (step36.pre (step40.pre (sweep ha he 0 _ (hbase m a) (seed m (hbase m a)) ((hspan he).sub (by omega) (by omega)) (hAligned he) s44 H44 mem44
    (by simp (config := {decide := true}) only [eq40, eq36, eq32, eq28, eq24, eq20, eq16, eq12, eq8, eq4, eq0, putOther, putSelf, regPC, arg0] <;> rfl)
    (by simp (config := {decide := true}) only [eq40, eq36, eq32, eq28, eq24, eq20, eq16, eq12, eq8, eq4, eq0, putOther, putSelf, regPC, arg0] <;> rfl)
    (by simp (config := {decide := true}) only [eq40, eq36, eq32, eq28, eq24, eq20, eq16, eq12, eq8, eq4, eq0, putOther, putSelf, regPC, arg0] <;> rfl)
    (by simp (config := {decide := true}) only [eq40, eq36, eq32, eq28, eq24, eq20, eq16, eq12, eq8, eq4, eq0, putOther, putSelf, regPC, arg1] <;> rfl)
    (by simp (config := {decide := true}) only [eq40, eq36, eq32, eq28, eq24, eq20, eq16, eq12, eq8, eq4, eq0, putOther, putSelf, regPC, arg2] <;> rfl)
    (fun _ => headerExit ha he))))))))))))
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
  have arg1 : s0.reg 11 = addr a.body := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  have run := startBody ha he s0 H0 mem arg0 arg1 arg2
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_is_execution_enabled
