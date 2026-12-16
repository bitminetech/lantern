import LanternProofs.RISCV64.lantern_is_attestation_same_slot.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_attestation_same_slot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationSameSlot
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

private theorem Ready.even (h : Ready e p k u s) (hk : k % 2 = 0) (lim : k+4 ≤ 224) :
    s.pc.toNat % 2 = 0 := by
  have hb := h.code.aligned
  rw [h.pc,pcAt,pcNat h.code (by omega)]
  omega

private theorem exec32 (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 224)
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

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 224)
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
    (even : k%2 = 0) (lim : k+4 ≤ 224)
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
    (even : k%2 = 0) (lim : k+4 ≤ 224)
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


private theorem branch (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ 224)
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
    (evenK : k%2 = 0) (lim : k+4 ≤ 224)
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



def secondLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 128 (row a (slot m a-1)+184) ::
    readLog e 132 (a.vote+16) :: quiet e 136 :: readLog e 140 (row a (slot m a-1)+192) ::
    readLog e 144 (a.vote+24) :: quiet e 148 :: quiet e 152 ::
    readLog e 156 (row a (slot m a-1)+200) :: readLog e 160 (a.vote+32) :: quiet e 164 ::
    quiet e 168 :: readLog e 172 (row a (slot m a-1)+208) :: readLog e 176 (a.vote+40) ::
    quiet e 180 :: quiet e 184 :: quiet e 188 ::
    quiet e 192 :: [writeLog e 196 a.out,quiet e 200,quiet e 204]

def finishLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 36 :: quiet e 40 :: quiet e 44 ::
    quiet e 48 :: quiet e 52 :: quiet e 56 ::
    quiet e 60 :: readLog e 64 (row a (slot m a)+184) :: readLog e 68 (a.vote+16) ::
    quiet e 72 :: readLog e 76 (row a (slot m a)+192) :: readLog e 80 (a.vote+24) ::
    quiet e 84 :: quiet e 88 :: readLog e 92 (row a (slot m a)+200) ::
    readLog e 96 (a.vote+32) :: quiet e 100 :: quiet e 104 ::
    readLog e 108 (row a (slot m a)+208) :: readLog e 112 (a.vote+40) :: quiet e 116 ::
    quiet e 120 :: quiet e 124 :: secondLog e m a

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.vote) :: quiet e 4 :: quiet e 8 ::
    (if slot m a = 0 then [writeLog e 196 a.out,quiet e 200,quiet e 204] else
      readLog e 12 (a.state+48) :: quiet e 16 ::
      (if current m a ≤ slot m a then [quiet e 208,quiet e 212] else
        quiet e 20 ::
    quiet e 24 :: quiet e 28 ::
        (if ¬ slot m a + period a < 2^64 then [quiet e 216,quiet e 220] else
          quiet e 32 ::
          (if slot m a + period a ≤ current m a then [quiet e 208,quiet e 212] else finishLog e m a))))

private theorem publishResult (ha : admitted e m a) (he : Entry m a)
    (s196 : CPU) (H196 : Ready e a.preset 196 u s196)
    (mem : s196.mem = m) (out : s196.reg 12 = addr a.out) (v : Nat)
    (val : s196.reg 14 = addr v) (b : v ≤ 1) (eq : ref m a = (0,some v)) :
    Runs e m a u s196 [writeLog e 196 a.out,quiet e 200,quiet e 204] := by
  obtain ⟨u196,step196,H200,w⟩ := write ha H196 (by decide) (by decide) 14 12 0 a.out v
    ((BitVec.add_zero _).trans out) val he.outFits he.outAligned ha.2.2.2.2 (by omega)
    (fun _ h => h) (by cases a.preset <;> decide) (decode196 _ _ H196.board)
  let s200 := { cpuAdvance s196 4 with mem := store64Mem s196.mem (addr a.out) (addr v) }
  have ww : Write m a.out v s200.mem := by rw [← mem];exact w
  obtain ⟨u200,step200,H204⟩ := setReg (s := s200) H200 (by decide) (by decide) (addi 10 0 0)
    (by cases a.preset <;> decide) (decode200 _ _ H200.board) (retireAddi _ _ H200.agree H200.board _ _ _) rfl
    10 (0) (by decide) (rfl)
    (ev := quiet e 200) (Event.mk.injEq .. |>.mpr ⟨H200.pc,H200.sp,rfl,rfl⟩)
  let s204 := cpuPut (cpuAdvance s200 4) 10 (0)
  exact step196.pre (step200.pre (closeWide ha H204 (postHit eq b ww)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode204 _ _ H204.board)))

private theorem err2 (ha : admitted e m a) (s208 : CPU) (H208 : Ready e a.preset 208 u s208)
    (mem : s208.mem = m) (eq : ref m a = (2,none)) :
    Runs e m a u s208 [quiet e 208,quiet e 212] := by
  obtain ⟨u208,step208,H212⟩ := setReg (s := s208) H208 (by decide) (by decide) (addi 10 0 2)
    (by cases a.preset <;> decide) (decode208 _ _ H208.board) (retireAddi _ _ H208.agree H208.board _ _ _) rfl
    10 (2) (by decide) (rfl)
    (ev := quiet e 208) (Event.mk.injEq .. |>.mpr ⟨H208.pc,H208.sp,rfl,rfl⟩)
  let s212 := cpuPut (cpuAdvance s208 4) 10 (2)
  have post : Post m a 2 s208.mem := by rw [mem];exact postError eq
  exact step208.pre (closeWide ha H212 post (by decide) (by decide)
    (by cases a.preset <;> decide) (decode212 _ _ H212.board))

private theorem err4 (ha : admitted e m a) (s216 : CPU) (H216 : Ready e a.preset 216 u s216)
    (mem : s216.mem = m) (eq : ref m a = (4,none)) :
    Runs e m a u s216 [quiet e 216,quiet e 220] := by
  obtain ⟨u216,step216,H220⟩ := setReg (s := s216) H216 (by decide) (by decide) (addi 10 0 4)
    (by cases a.preset <;> decide) (decode216 _ _ H216.board) (retireAddi _ _ H216.agree H216.board _ _ _) rfl
    10 (4) (by decide) (rfl)
    (ev := quiet e 216) (Event.mk.injEq .. |>.mpr ⟨H216.pc,H216.sp,rfl,rfl⟩)
  let s220 := cpuPut (cpuAdvance s216 4) 10 (4)
  have post : Post m a 4 s216.mem := by rw [mem];exact postError eq
  exact step216.pre (closeWide ha H220 post (by decide) (by decide)
    (by cases a.preset <;> decide) (decode220 _ _ H220.board))

private theorem shr (a : Args) (i : Nat) :
    (addr i <<< (left a.preset).toNat) >>> (right a.preset).toNat = addr (offset a i) := by
  unfold offset period
  cases a.preset <;> simp only [left,right,addr,slotsPerHistoricalRoot,← BitVec.toNat_inj,
    BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  · change (i%2^64*2^51%2^64)/2^46 = 32*(i%8192)%2^64
    omega
  · change (i%2^64*2^58%2^64)/2^53 = 32*(i%64)%2^64
    omega

private theorem wrap (m : Lantern.Reference.Memory) (a : Args) :
    (addr (slot m a + period a)).toNat < (addr (slot m a)).toNat ↔ ¬ slot m a + period a < 2^64 := by
  have := slotLt m a
  have := periodLt a
  simp only [addr,BitVec.toNat_ofNat]
  omega

private theorem lastFlag (x : Addr) :
    (if 0 < x.toNat then (1 : Addr) else 0) = (if x = 0 then 0 else 1) := by
  split <;> split <;> first | rfl | bv_omega

private theorem firstFlag (x : Addr) :
    (if x.toNat < 1 then (1 : Addr) else 0) = (if x = 0 then 1 else 0) := by
  split <;> split <;> first | rfl | bv_omega
private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]


private theorem second (ha : admitted e m a) (he : Entry m a)
    (s128 : CPU) (H128 : Ready e a.preset 128 u s128)
    (mem : s128.mem = m) (ptr1 : s128.reg 6 = addr (row a (slot m a-1))) (cp1 : s128.reg 11 = addr a.vote)
    (out : s128.reg 12 = addr a.out) (first : s128.reg 14 = (if mask m a (slot m a) = 0 then 1 else 0))
    (hit : ref m a = (0,some (answer m a))) : Runs e m a u s128 (secondLog e m a) := by
  obtain ⟨u128,step128,H132⟩ := read (s := s128) ha H128 (by decide) (by decide)
    6 a.state (beaconStateMinBytes a.preset) (offset a (slot m a-1)+184) mem he.stateFits
    (by have := he.stateAligned;unfold offset;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by have := bounds a (slot m a-1);omega) 184 (by
      have ptr : s128.reg 6 = addr (row a (slot m a-1)) := by simp (config := {decide := true}) only [putOther, putSelf, regPC, ptr1] <;> rfl
      rw [ptr,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode128 _ _ H128.board)
  rw [← Nat.add_assoc,← row] at step128 H132
  obtain ⟨s132,eq128⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s128 4) 7 (addr (u64At m (row a (slot m a-1)+184))) := ⟨_,rfl⟩
  rw [← eq128] at step128 H132
  have mem132 : s132.mem = m := by rw [eq128,cpuPut_mem,cpuAdvance_mem];exact mem
  obtain ⟨u132,step132,H136⟩ := read (s := s132) ha H132 (by decide) (by decide)
    11 a.vote 128 16 mem132 he.voteFits (by have := he.voteAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
    29 (by decide) 16 (by
      have ptr : s132.reg 11 = addr (a.vote) := by simp (config := {decide := true}) only [eq128, putOther, putSelf, regPC, cp1] <;> rfl
      rw [ptr];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode132 _ _ H132.board)
  obtain ⟨s136,eq132⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s132 4) 29 (addr (u64At m (a.vote+16))) := ⟨_,rfl⟩
  rw [← eq132] at step132 H136
  have mem136 : s136.mem = m := by rw [eq132,cpuPut_mem,cpuAdvance_mem];exact mem132
  obtain ⟨u136,step136,H140⟩ := setReg (s := s136) H136 (by decide) (by decide) (alu 7 7 29 .XOR)
    (by cases a.preset <;> decide) (decode136 _ _ H136.board) (retireXor _ _ H136.agree H136.board _) rfl
    7 (diff m a (slot m a-1) 0) (by decide) (by change cpuPut _ 7 (s136.reg 7 ^^^ s136.reg 29) = _;simp (config := {decide := true}) only [eq132, eq128, putOther, putSelf, regPC, diff] <;> rfl)
    (ev := quiet e 136) (Event.mk.injEq .. |>.mpr ⟨H136.pc,H136.sp,rfl,rfl⟩)
  obtain ⟨s140,eq136⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s136 4) 7 (diff m a (slot m a-1) 0) := ⟨_,rfl⟩
  rw [← eq136] at step136 H140
  have mem140 : s140.mem = m := by rw [eq136,cpuPut_mem,cpuAdvance_mem];exact mem136
  obtain ⟨u140,step140,H144⟩ := read (s := s140) ha H140 (by decide) (by decide)
    6 a.state (beaconStateMinBytes a.preset) (offset a (slot m a-1)+192) mem140 he.stateFits
    (by have := he.stateAligned;unfold offset;omega) ha.2.2.1 (fun _ h => Or.inl h)
    28 (by have := bounds a (slot m a-1);omega) 192 (by
      have ptr : s140.reg 6 = addr (row a (slot m a-1)) := by simp (config := {decide := true}) only [eq136, eq132, eq128, putOther, putSelf, regPC, ptr1] <;> rfl
      rw [ptr,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode140 _ _ H140.board)
  rw [← Nat.add_assoc,← row] at step140 H144
  obtain ⟨s144,eq140⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s140 4) 28 (addr (u64At m (row a (slot m a-1)+192))) := ⟨_,rfl⟩
  rw [← eq140] at step140 H144
  have mem144 : s144.mem = m := by rw [eq140,cpuPut_mem,cpuAdvance_mem];exact mem140
  obtain ⟨u144,step144,H148⟩ := read (s := s144) ha H144 (by decide) (by decide)
    11 a.vote 128 24 mem144 he.voteFits (by have := he.voteAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
    29 (by decide) 24 (by
      have ptr : s144.reg 11 = addr (a.vote) := by simp (config := {decide := true}) only [eq140, eq136, eq132, eq128, putOther, putSelf, regPC, cp1] <;> rfl
      rw [ptr];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode144 _ _ H144.board)
  obtain ⟨s148,eq144⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s144 4) 29 (addr (u64At m (a.vote+24))) := ⟨_,rfl⟩
  rw [← eq144] at step144 H148
  have mem148 : s148.mem = m := by rw [eq144,cpuPut_mem,cpuAdvance_mem];exact mem144
  obtain ⟨u148,step148,H152⟩ := setReg (s := s148) H148 (by decide) (by decide) (alu 28 28 29 .XOR)
    (by cases a.preset <;> decide) (decode148 _ _ H148.board) (retireXor _ _ H148.agree H148.board _) rfl
    28 (diff m a (slot m a-1) 8) (by decide) (by change cpuPut _ 28 (s148.reg 28 ^^^ s148.reg 29) = _;simp (config := {decide := true}) only [eq144, eq140, putOther, putSelf, regPC, diff] <;> rfl)
    (ev := quiet e 148) (Event.mk.injEq .. |>.mpr ⟨H148.pc,H148.sp,rfl,rfl⟩)
  obtain ⟨s152,eq148⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s148 4) 28 (diff m a (slot m a-1) 8) := ⟨_,rfl⟩
  rw [← eq148] at step148 H152
  have mem152 : s152.mem = m := by rw [eq148,cpuPut_mem,cpuAdvance_mem];exact mem148
  obtain ⟨u152,step152,H156⟩ := setReg (s := s152) H152 (by decide) (by decide) (alu 7 7 28 .OR)
    (by cases a.preset <;> decide) (decode152 _ _ H152.board) (retireOr _ _ H152.agree H152.board ) rfl
    7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8) (by decide) (by change cpuPut _ 7 (s152.reg 7 ||| s152.reg 28) = _;simp (config := {decide := true}) only [eq148, eq144, eq140, eq136, eq132, putOther, putSelf, regPC] <;> rfl)
    (ev := quiet e 152) (Event.mk.injEq .. |>.mpr ⟨H152.pc,H152.sp,rfl,rfl⟩)
  obtain ⟨s156,eq152⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s152 4) 7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8) := ⟨_,rfl⟩
  rw [← eq152] at step152 H156
  have mem156 : s156.mem = m := by rw [eq152,cpuPut_mem,cpuAdvance_mem];exact mem152
  obtain ⟨u156,step156,H160⟩ := read (s := s156) ha H156 (by decide) (by decide)
    6 a.state (beaconStateMinBytes a.preset) (offset a (slot m a-1)+200) mem156 he.stateFits
    (by have := he.stateAligned;unfold offset;omega) ha.2.2.1 (fun _ h => Or.inl h)
    28 (by have := bounds a (slot m a-1);omega) 200 (by
      have ptr : s156.reg 6 = addr (row a (slot m a-1)) := by simp (config := {decide := true}) only [eq152, eq148, eq144, eq140, eq136, eq132, eq128, putOther, putSelf, regPC, ptr1] <;> rfl
      rw [ptr,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode156 _ _ H156.board)
  rw [← Nat.add_assoc,← row] at step156 H160
  obtain ⟨s160,eq156⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s156 4) 28 (addr (u64At m (row a (slot m a-1)+200))) := ⟨_,rfl⟩
  rw [← eq156] at step156 H160
  have mem160 : s160.mem = m := by rw [eq156,cpuPut_mem,cpuAdvance_mem];exact mem156
  obtain ⟨u160,step160,H164⟩ := read (s := s160) ha H160 (by decide) (by decide)
    11 a.vote 128 32 mem160 he.voteFits (by have := he.voteAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
    29 (by decide) 32 (by
      have ptr : s160.reg 11 = addr (a.vote) := by simp (config := {decide := true}) only [eq156, eq152, eq148, eq144, eq140, eq136, eq132, eq128, putOther, putSelf, regPC, cp1] <;> rfl
      rw [ptr];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode160 _ _ H160.board)
  obtain ⟨s164,eq160⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s160 4) 29 (addr (u64At m (a.vote+32))) := ⟨_,rfl⟩
  rw [← eq160] at step160 H164
  have mem164 : s164.mem = m := by rw [eq160,cpuPut_mem,cpuAdvance_mem];exact mem160
  obtain ⟨u164,step164,H168⟩ := setReg (s := s164) H164 (by decide) (by decide) (alu 28 28 29 .XOR)
    (by cases a.preset <;> decide) (decode164 _ _ H164.board) (retireXor _ _ H164.agree H164.board _) rfl
    28 (diff m a (slot m a-1) 16) (by decide) (by change cpuPut _ 28 (s164.reg 28 ^^^ s164.reg 29) = _;simp (config := {decide := true}) only [eq160, eq156, putOther, putSelf, regPC, diff] <;> rfl)
    (ev := quiet e 164) (Event.mk.injEq .. |>.mpr ⟨H164.pc,H164.sp,rfl,rfl⟩)
  obtain ⟨s168,eq164⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s164 4) 28 (diff m a (slot m a-1) 16) := ⟨_,rfl⟩
  rw [← eq164] at step164 H168
  have mem168 : s168.mem = m := by rw [eq164,cpuPut_mem,cpuAdvance_mem];exact mem164
  obtain ⟨u168,step168,H172⟩ := setReg (s := s168) H168 (by decide) (by decide) (alu 7 7 28 .OR)
    (by cases a.preset <;> decide) (decode168 _ _ H168.board) (retireOr _ _ H168.agree H168.board ) rfl
    7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8 ||| diff m a (slot m a-1) 16) (by decide) (by change cpuPut _ 7 (s168.reg 7 ||| s168.reg 28) = _;simp (config := {decide := true}) only [eq164, eq160, eq156, eq152, eq148, putOther, putSelf, regPC] <;> rfl)
    (ev := quiet e 168) (Event.mk.injEq .. |>.mpr ⟨H168.pc,H168.sp,rfl,rfl⟩)
  obtain ⟨s172,eq168⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s168 4) 7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8 ||| diff m a (slot m a-1) 16) := ⟨_,rfl⟩
  rw [← eq168] at step168 H172
  have mem172 : s172.mem = m := by rw [eq168,cpuPut_mem,cpuAdvance_mem];exact mem168
  obtain ⟨u172,step172,H176⟩ := read (s := s172) ha H172 (by decide) (by decide)
    6 a.state (beaconStateMinBytes a.preset) (offset a (slot m a-1)+208) mem172 he.stateFits
    (by have := he.stateAligned;unfold offset;omega) ha.2.2.1 (fun _ h => Or.inl h)
    28 (by have := bounds a (slot m a-1);omega) 208 (by
      have ptr : s172.reg 6 = addr (row a (slot m a-1)) := by simp (config := {decide := true}) only [eq168, eq164, eq160, eq156, eq152, eq148, eq144, eq140, eq136, eq132, eq128, putOther, putSelf, regPC, ptr1] <;> rfl
      rw [ptr,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode172 _ _ H172.board)
  rw [← Nat.add_assoc,← row] at step172 H176
  obtain ⟨s176,eq172⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s172 4) 28 (addr (u64At m (row a (slot m a-1)+208))) := ⟨_,rfl⟩
  rw [← eq172] at step172 H176
  have mem176 : s176.mem = m := by rw [eq172,cpuPut_mem,cpuAdvance_mem];exact mem172
  obtain ⟨u176,step176,H180⟩ := read (s := s176) ha H176 (by decide) (by decide)
    11 a.vote 128 40 mem176 he.voteFits (by have := he.voteAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
    29 (by decide) 40 (by
      have ptr : s176.reg 11 = addr (a.vote) := by simp (config := {decide := true}) only [eq172, eq168, eq164, eq160, eq156, eq152, eq148, eq144, eq140, eq136, eq132, eq128, putOther, putSelf, regPC, cp1] <;> rfl
      rw [ptr];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode176 _ _ H176.board)
  obtain ⟨s180,eq176⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s176 4) 29 (addr (u64At m (a.vote+40))) := ⟨_,rfl⟩
  rw [← eq176] at step176 H180
  have mem180 : s180.mem = m := by rw [eq176,cpuPut_mem,cpuAdvance_mem];exact mem176
  obtain ⟨u180,step180,H184⟩ := setReg (s := s180) H180 (by decide) (by decide) (alu 28 28 29 .XOR)
    (by cases a.preset <;> decide) (decode180 _ _ H180.board) (retireXor _ _ H180.agree H180.board _) rfl
    28 (diff m a (slot m a-1) 24) (by decide) (by change cpuPut _ 28 (s180.reg 28 ^^^ s180.reg 29) = _;simp (config := {decide := true}) only [eq176, eq172, putOther, putSelf, regPC, diff] <;> rfl)
    (ev := quiet e 180) (Event.mk.injEq .. |>.mpr ⟨H180.pc,H180.sp,rfl,rfl⟩)
  obtain ⟨s184,eq180⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s180 4) 28 (diff m a (slot m a-1) 24) := ⟨_,rfl⟩
  rw [← eq180] at step180 H184
  have mem184 : s184.mem = m := by rw [eq180,cpuPut_mem,cpuAdvance_mem];exact mem180
  obtain ⟨u184,step184,H188⟩ := setReg (s := s184) H184 (by decide) (by decide) (alu 7 7 28 .OR)
    (by cases a.preset <;> decide) (decode184 _ _ H184.board) (retireOr _ _ H184.agree H184.board ) rfl
    7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8 ||| diff m a (slot m a-1) 16 ||| diff m a (slot m a-1) 24) (by decide) (by change cpuPut _ 7 (s184.reg 7 ||| s184.reg 28) = _;simp (config := {decide := true}) only [eq180, eq176, eq172, eq168, eq164, putOther, putSelf, regPC] <;> rfl)
    (ev := quiet e 184) (Event.mk.injEq .. |>.mpr ⟨H184.pc,H184.sp,rfl,rfl⟩)
  obtain ⟨s188,eq184⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s184 4) 7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8 ||| diff m a (slot m a-1) 16 ||| diff m a (slot m a-1) 24) := ⟨_,rfl⟩
  rw [← eq184] at step184 H188
  have mem188 : s188.mem = m := by rw [eq184,cpuPut_mem,cpuAdvance_mem];exact mem184
  have mask1 : s188.reg 7 = mask m a (slot m a-1) := by simp (config := {decide := true}) only [eq184, putOther, putSelf, regPC, mask] <;> rfl
  obtain ⟨u188,step188,H192⟩ := setReg (s := s188) H188 (by decide) (by decide) (alu 15 0 7 .SLTU)
    (by cases a.preset <;> decide) (decode188 _ _ H188.board) (retireNe _ _ H188.agree H188.board ) rfl
    15 (if mask m a (slot m a-1) = 0 then 0 else 1) (by decide) (by change cpuPut _ 15 (if 0 < (s188.reg 7).toNat then 1 else 0) = _;rw [lastFlag,mask1])
    (ev := quiet e 188) (Event.mk.injEq .. |>.mpr ⟨H188.pc,H188.sp,rfl,rfl⟩)
  obtain ⟨s192,eq188⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s188 4) 15 (if mask m a (slot m a-1) = 0 then 0 else 1) := ⟨_,rfl⟩
  rw [← eq188] at step188 H192
  have mem192 : s192.mem = m := by rw [eq188,cpuPut_mem,cpuAdvance_mem];exact mem188
  have x : s192.reg 14 = (if mask m a (slot m a) = 0 then 1 else 0) := by simp (config := {decide := true}) only [eq188, eq184, eq180, eq176, eq172, eq168, eq164, eq160, eq156, eq152, eq148, eq144, eq140, eq136, eq132, eq128, putOther, putSelf, regPC, first] <;> rfl
  have y : s192.reg 15 = (if mask m a (slot m a-1) = 0 then 0 else 1) := by simp (config := {decide := true}) only [eq188, putOther, putSelf, regPC] <;> rfl
  obtain ⟨u192,step192,H196⟩ := setReg (s := s192) H192 (by decide) (by decide) (alu 14 14 15 .AND)
    (by cases a.preset <;> decide) (decode192 _ _ H192.board) (retireBoth _ _ H192.agree H192.board ) rfl
    14 (addr (answer m a)) (by decide) (by change cpuPut (cpuAdvance s192 4) 14 (s192.reg 14 &&& s192.reg 15) = _;rw [x,y];exact congrArg (cpuPut (cpuAdvance s192 4) 14) (flag m a))
    (ev := quiet e 192) (Event.mk.injEq .. |>.mpr ⟨H192.pc,H192.sp,rfl,rfl⟩)
  obtain ⟨s196,eq192⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s192 4) 14 (addr (answer m a)) := ⟨_,rfl⟩
  rw [← eq192] at step192 H196
  have mem196 : s196.mem = m := by rw [eq192,cpuPut_mem,cpuAdvance_mem];exact mem192
  have rest := publishResult ha he s196 H196 mem196 (by simp (config := {decide := true}) only [eq192, eq188, eq184, eq180, eq176, eq172, eq168, eq164, eq160, eq156, eq152, eq148, eq144, eq140, eq136, eq132, eq128, putOther, putSelf, regPC, out] <;> rfl) (answer m a) (by rw [eq192,putSelf _ _ _ _ (by decide)]) (flagBound ..) hit
  exact step128.pre (step132.pre (step136.pre (step140.pre (step144.pre (step148.pre (step152.pre (step156.pre (step160.pre (step164.pre (step168.pre (step172.pre (step176.pre (step180.pre (step184.pre (step188.pre (step192.pre (rest)))))))))))))))))

private theorem complete (ha : admitted e m a) (he : Entry m a)
    (s36 : CPU) (H36 : Ready e a.preset 36 u s36)
    (mem : s36.mem = m) (base : s36.reg 10 = addr a.state) (vote : s36.reg 11 = addr a.vote)
    (out : s36.reg 12 = addr a.out) (sl : s36.reg 5 = addr (slot m a)) (nz : slot m a ≠ 0)
    (hit : ref m a = (0,some (answer m a))) : Runs e m a u s36 (finishLog e m a) := by
  obtain ⟨u36,step36,H40⟩ := setReg (s := s36) H36 (by decide) (by decide) (addi 6 5 (-1))
    (by cases a.preset <;> decide) (decode36 _ _ H36.board) (retireAddi _ _ H36.agree H36.board _ _ _) rfl
    6 (addr (slot m a-1)) (by decide) (by change cpuPut _ 6 (s36.reg 5 + (-1 : Addr)) = _;rw [sl,← pred nz,BitVec.sub_eq_add_neg])
    (ev := quiet e 36) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  obtain ⟨s40,eq36⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s36 4) 6 (addr (slot m a-1)) := ⟨_,rfl⟩
  rw [← eq36] at step36 H40
  have mem40 : s40.mem = m := by rw [eq36,cpuPut_mem,cpuAdvance_mem];exact mem
  obtain ⟨u40,step40,H44⟩ := setReg (s := s40) H40 (by decide) (by decide) (shift 5 5 (left a.preset) .SLLI)
    (by cases a.preset <;> decide) (decode40 _ _ H40.board) (retireSll _ _ H40.agree H40.board _ _ _) rfl
    5 (addr (slot m a) <<< (left a.preset).toNat) (by decide) (by change cpuPut _ 5 (s40.reg 5 <<< (left a.preset).toNat) = _;simp (config := {decide := true}) only [eq36, putOther, putSelf, regPC, sl] <;> rfl)
    (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  obtain ⟨s44,eq40⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s40 4) 5 (addr (slot m a) <<< (left a.preset).toNat) := ⟨_,rfl⟩
  rw [← eq40] at step40 H44
  have mem44 : s44.mem = m := by rw [eq40,cpuPut_mem,cpuAdvance_mem];exact mem40
  obtain ⟨u44,step44,H48⟩ := setReg (s := s44) H44 (by decide) (by decide) (shift 6 6 (left a.preset) .SLLI)
    (by cases a.preset <;> decide) (decode44 _ _ H44.board) (retireSll _ _ H44.agree H44.board _ _ _) rfl
    6 (addr (slot m a-1) <<< (left a.preset).toNat) (by decide) (by change cpuPut _ 6 (s44.reg 6 <<< (left a.preset).toNat) = _;simp (config := {decide := true}) only [eq40, eq36, putOther, putSelf, regPC, sl] <;> rfl)
    (ev := quiet e 44) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  obtain ⟨s48,eq44⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s44 4) 6 (addr (slot m a-1) <<< (left a.preset).toNat) := ⟨_,rfl⟩
  rw [← eq44] at step44 H48
  have mem48 : s48.mem = m := by rw [eq44,cpuPut_mem,cpuAdvance_mem];exact mem44
  obtain ⟨u48,step48,H52⟩ := setReg (s := s48) H48 (by decide) (by decide) (shift 5 5 (right a.preset) .SRLI)
    (by cases a.preset <;> decide) (decode48 _ _ H48.board) (retireSrl _ _ H48.agree H48.board _ _ _) rfl
    5 (addr (offset a (slot m a))) (by decide) (by change cpuPut _ 5 (s48.reg 5 >>> (right a.preset).toNat) = _;simp (config := {decide := true}) only [eq44, eq40, eq36, putOther, putSelf, regPC, shr] <;> rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  obtain ⟨s52,eq48⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s48 4) 5 (addr (offset a (slot m a))) := ⟨_,rfl⟩
  rw [← eq48] at step48 H52
  have mem52 : s52.mem = m := by rw [eq48,cpuPut_mem,cpuAdvance_mem];exact mem48
  obtain ⟨u52,step52,H56⟩ := setReg (s := s52) H52 (by decide) (by decide) (shift 6 6 (right a.preset) .SRLI)
    (by cases a.preset <;> decide) (decode52 _ _ H52.board) (retireSrl _ _ H52.agree H52.board _ _ _) rfl
    6 (addr (offset a (slot m a-1))) (by decide) (by change cpuPut _ 6 (s52.reg 6 >>> (right a.preset).toNat) = _;simp (config := {decide := true}) only [eq48, eq44, eq40, eq36, putOther, putSelf, regPC, shr] <;> rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  obtain ⟨s56,eq52⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s52 4) 6 (addr (offset a (slot m a-1))) := ⟨_,rfl⟩
  rw [← eq52] at step52 H56
  have mem56 : s56.mem = m := by rw [eq52,cpuPut_mem,cpuAdvance_mem];exact mem52
  obtain ⟨u56,step56,H60⟩ := setReg (s := s56) H56 (by decide) (by decide) (alu 5 10 5 .ADD)
    (by cases a.preset <;> decide) (decode56 _ _ H56.board) (retireAdd _ _ H56.agree H56.board _ _ _) rfl
    5 (addr (row a (slot m a))) (by decide) (by change cpuPut _ 5 (s56.reg 10 + s56.reg 5) = _;simp (config := {decide := true}) only [eq52, eq48, eq44, eq40, eq36, putOther, putSelf, regPC, base, rowAddr] <;> rfl)
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  obtain ⟨s60,eq56⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s56 4) 5 (addr (row a (slot m a))) := ⟨_,rfl⟩
  rw [← eq56] at step56 H60
  have mem60 : s60.mem = m := by rw [eq56,cpuPut_mem,cpuAdvance_mem];exact mem56
  obtain ⟨u60,step60,H64⟩ := setReg (s := s60) H60 (by decide) (by decide) (alu 6 10 6 .ADD)
    (by cases a.preset <;> decide) (decode60 _ _ H60.board) (retireAdd _ _ H60.agree H60.board _ _ _) rfl
    6 (addr (row a (slot m a-1))) (by decide) (by change cpuPut _ 6 (s60.reg 10 + s60.reg 6) = _;simp (config := {decide := true}) only [eq56, eq52, eq48, eq44, eq40, eq36, putOther, putSelf, regPC, base, rowAddr] <;> rfl)
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  obtain ⟨s64,eq60⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s60 4) 6 (addr (row a (slot m a-1))) := ⟨_,rfl⟩
  rw [← eq60] at step60 H64
  have mem64 : s64.mem = m := by rw [eq60,cpuPut_mem,cpuAdvance_mem];exact mem60
  have ptr0 : s64.reg 5 = addr (row a (slot m a)) := by simp (config := {decide := true}) only [eq60, eq56, putOther, putSelf, regPC] <;> rfl
  have cp0 : s64.reg 11 = addr a.vote := by simp (config := {decide := true}) only [eq60, eq56, eq52, eq48, eq44, eq40, eq36, putOther, putSelf, regPC, vote] <;> rfl
  obtain ⟨u64,step64,H68⟩ := read (s := s64) ha H64 (by decide) (by decide)
    5 a.state (beaconStateMinBytes a.preset) (offset a (slot m a)+184) mem64 he.stateFits
    (by have := he.stateAligned;unfold offset;omega) ha.2.2.1 (fun _ h => Or.inl h)
    7 (by have := bounds a (slot m a);omega) 184 (by
      have ptr : s64.reg 5 = addr (row a (slot m a)) := by simp (config := {decide := true}) only [putOther, putSelf, regPC, ptr0] <;> rfl
      rw [ptr,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode64 _ _ H64.board)
  rw [← Nat.add_assoc,← row] at step64 H68
  obtain ⟨s68,eq64⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s64 4) 7 (addr (u64At m (row a (slot m a)+184))) := ⟨_,rfl⟩
  rw [← eq64] at step64 H68
  have mem68 : s68.mem = m := by rw [eq64,cpuPut_mem,cpuAdvance_mem];exact mem64
  obtain ⟨u68,step68,H72⟩ := read (s := s68) ha H68 (by decide) (by decide)
    11 a.vote 128 16 mem68 he.voteFits (by have := he.voteAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
    29 (by decide) 16 (by
      have ptr : s68.reg 11 = addr (a.vote) := by simp (config := {decide := true}) only [eq64, putOther, putSelf, regPC, cp0] <;> rfl
      rw [ptr];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode68 _ _ H68.board)
  obtain ⟨s72,eq68⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s68 4) 29 (addr (u64At m (a.vote+16))) := ⟨_,rfl⟩
  rw [← eq68] at step68 H72
  have mem72 : s72.mem = m := by rw [eq68,cpuPut_mem,cpuAdvance_mem];exact mem68
  obtain ⟨u72,step72,H76⟩ := setReg (s := s72) H72 (by decide) (by decide) (alu 7 7 29 .XOR)
    (by cases a.preset <;> decide) (decode72 _ _ H72.board) (retireXor _ _ H72.agree H72.board _) rfl
    7 (diff m a (slot m a) 0) (by decide) (by change cpuPut _ 7 (s72.reg 7 ^^^ s72.reg 29) = _;simp (config := {decide := true}) only [eq68, eq64, putOther, putSelf, regPC, diff] <;> rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  obtain ⟨s76,eq72⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s72 4) 7 (diff m a (slot m a) 0) := ⟨_,rfl⟩
  rw [← eq72] at step72 H76
  have mem76 : s76.mem = m := by rw [eq72,cpuPut_mem,cpuAdvance_mem];exact mem72
  obtain ⟨u76,step76,H80⟩ := read (s := s76) ha H76 (by decide) (by decide)
    5 a.state (beaconStateMinBytes a.preset) (offset a (slot m a)+192) mem76 he.stateFits
    (by have := he.stateAligned;unfold offset;omega) ha.2.2.1 (fun _ h => Or.inl h)
    28 (by have := bounds a (slot m a);omega) 192 (by
      have ptr : s76.reg 5 = addr (row a (slot m a)) := by simp (config := {decide := true}) only [eq72, eq68, eq64, putOther, putSelf, regPC, ptr0] <;> rfl
      rw [ptr,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode76 _ _ H76.board)
  rw [← Nat.add_assoc,← row] at step76 H80
  obtain ⟨s80,eq76⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s76 4) 28 (addr (u64At m (row a (slot m a)+192))) := ⟨_,rfl⟩
  rw [← eq76] at step76 H80
  have mem80 : s80.mem = m := by rw [eq76,cpuPut_mem,cpuAdvance_mem];exact mem76
  obtain ⟨u80,step80,H84⟩ := read (s := s80) ha H80 (by decide) (by decide)
    11 a.vote 128 24 mem80 he.voteFits (by have := he.voteAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
    29 (by decide) 24 (by
      have ptr : s80.reg 11 = addr (a.vote) := by simp (config := {decide := true}) only [eq76, eq72, eq68, eq64, putOther, putSelf, regPC, cp0] <;> rfl
      rw [ptr];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode80 _ _ H80.board)
  obtain ⟨s84,eq80⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s80 4) 29 (addr (u64At m (a.vote+24))) := ⟨_,rfl⟩
  rw [← eq80] at step80 H84
  have mem84 : s84.mem = m := by rw [eq80,cpuPut_mem,cpuAdvance_mem];exact mem80
  obtain ⟨u84,step84,H88⟩ := setReg (s := s84) H84 (by decide) (by decide) (alu 28 28 29 .XOR)
    (by cases a.preset <;> decide) (decode84 _ _ H84.board) (retireXor _ _ H84.agree H84.board _) rfl
    28 (diff m a (slot m a) 8) (by decide) (by change cpuPut _ 28 (s84.reg 28 ^^^ s84.reg 29) = _;simp (config := {decide := true}) only [eq80, eq76, putOther, putSelf, regPC, diff] <;> rfl)
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  obtain ⟨s88,eq84⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s84 4) 28 (diff m a (slot m a) 8) := ⟨_,rfl⟩
  rw [← eq84] at step84 H88
  have mem88 : s88.mem = m := by rw [eq84,cpuPut_mem,cpuAdvance_mem];exact mem84
  obtain ⟨u88,step88,H92⟩ := setReg (s := s88) H88 (by decide) (by decide) (alu 7 7 28 .OR)
    (by cases a.preset <;> decide) (decode88 _ _ H88.board) (retireOr _ _ H88.agree H88.board ) rfl
    7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8) (by decide) (by change cpuPut _ 7 (s88.reg 7 ||| s88.reg 28) = _;simp (config := {decide := true}) only [eq84, eq80, eq76, eq72, eq68, putOther, putSelf, regPC] <;> rfl)
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  obtain ⟨s92,eq88⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s88 4) 7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8) := ⟨_,rfl⟩
  rw [← eq88] at step88 H92
  have mem92 : s92.mem = m := by rw [eq88,cpuPut_mem,cpuAdvance_mem];exact mem88
  obtain ⟨u92,step92,H96⟩ := read (s := s92) ha H92 (by decide) (by decide)
    5 a.state (beaconStateMinBytes a.preset) (offset a (slot m a)+200) mem92 he.stateFits
    (by have := he.stateAligned;unfold offset;omega) ha.2.2.1 (fun _ h => Or.inl h)
    28 (by have := bounds a (slot m a);omega) 200 (by
      have ptr : s92.reg 5 = addr (row a (slot m a)) := by simp (config := {decide := true}) only [eq88, eq84, eq80, eq76, eq72, eq68, eq64, putOther, putSelf, regPC, ptr0] <;> rfl
      rw [ptr,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode92 _ _ H92.board)
  rw [← Nat.add_assoc,← row] at step92 H96
  obtain ⟨s96,eq92⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s92 4) 28 (addr (u64At m (row a (slot m a)+200))) := ⟨_,rfl⟩
  rw [← eq92] at step92 H96
  have mem96 : s96.mem = m := by rw [eq92,cpuPut_mem,cpuAdvance_mem];exact mem92
  obtain ⟨u96,step96,H100⟩ := read (s := s96) ha H96 (by decide) (by decide)
    11 a.vote 128 32 mem96 he.voteFits (by have := he.voteAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
    29 (by decide) 32 (by
      have ptr : s96.reg 11 = addr (a.vote) := by simp (config := {decide := true}) only [eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, putOther, putSelf, regPC, cp0] <;> rfl
      rw [ptr];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode96 _ _ H96.board)
  obtain ⟨s100,eq96⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s96 4) 29 (addr (u64At m (a.vote+32))) := ⟨_,rfl⟩
  rw [← eq96] at step96 H100
  have mem100 : s100.mem = m := by rw [eq96,cpuPut_mem,cpuAdvance_mem];exact mem96
  obtain ⟨u100,step100,H104⟩ := setReg (s := s100) H100 (by decide) (by decide) (alu 28 28 29 .XOR)
    (by cases a.preset <;> decide) (decode100 _ _ H100.board) (retireXor _ _ H100.agree H100.board _) rfl
    28 (diff m a (slot m a) 16) (by decide) (by change cpuPut _ 28 (s100.reg 28 ^^^ s100.reg 29) = _;simp (config := {decide := true}) only [eq96, eq92, putOther, putSelf, regPC, diff] <;> rfl)
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  obtain ⟨s104,eq100⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s100 4) 28 (diff m a (slot m a) 16) := ⟨_,rfl⟩
  rw [← eq100] at step100 H104
  have mem104 : s104.mem = m := by rw [eq100,cpuPut_mem,cpuAdvance_mem];exact mem100
  obtain ⟨u104,step104,H108⟩ := setReg (s := s104) H104 (by decide) (by decide) (alu 7 7 28 .OR)
    (by cases a.preset <;> decide) (decode104 _ _ H104.board) (retireOr _ _ H104.agree H104.board ) rfl
    7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8 ||| diff m a (slot m a) 16) (by decide) (by change cpuPut _ 7 (s104.reg 7 ||| s104.reg 28) = _;simp (config := {decide := true}) only [eq100, eq96, eq92, eq88, eq84, putOther, putSelf, regPC] <;> rfl)
    (ev := quiet e 104) (Event.mk.injEq .. |>.mpr ⟨H104.pc,H104.sp,rfl,rfl⟩)
  obtain ⟨s108,eq104⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s104 4) 7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8 ||| diff m a (slot m a) 16) := ⟨_,rfl⟩
  rw [← eq104] at step104 H108
  have mem108 : s108.mem = m := by rw [eq104,cpuPut_mem,cpuAdvance_mem];exact mem104
  obtain ⟨u108,step108,H112⟩ := read (s := s108) ha H108 (by decide) (by decide)
    5 a.state (beaconStateMinBytes a.preset) (offset a (slot m a)+208) mem108 he.stateFits
    (by have := he.stateAligned;unfold offset;omega) ha.2.2.1 (fun _ h => Or.inl h)
    28 (by have := bounds a (slot m a);omega) 208 (by
      have ptr : s108.reg 5 = addr (row a (slot m a)) := by simp (config := {decide := true}) only [eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, putOther, putSelf, regPC, ptr0] <;> rfl
      rw [ptr,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode108 _ _ H108.board)
  rw [← Nat.add_assoc,← row] at step108 H112
  obtain ⟨s112,eq108⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s108 4) 28 (addr (u64At m (row a (slot m a)+208))) := ⟨_,rfl⟩
  rw [← eq108] at step108 H112
  have mem112 : s112.mem = m := by rw [eq108,cpuPut_mem,cpuAdvance_mem];exact mem108
  obtain ⟨u112,step112,H116⟩ := read (s := s112) ha H112 (by decide) (by decide)
    11 a.vote 128 40 mem112 he.voteFits (by have := he.voteAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
    29 (by decide) 40 (by
      have ptr : s112.reg 11 = addr (a.vote) := by simp (config := {decide := true}) only [eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, putOther, putSelf, regPC, cp0] <;> rfl
      rw [ptr];exact (BitVec.ofNat_add ..).symm)
    (by decide) (by cases a.preset <;> decide) (decode112 _ _ H112.board)
  obtain ⟨s116,eq112⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s112 4) 29 (addr (u64At m (a.vote+40))) := ⟨_,rfl⟩
  rw [← eq112] at step112 H116
  have mem116 : s116.mem = m := by rw [eq112,cpuPut_mem,cpuAdvance_mem];exact mem112
  obtain ⟨u116,step116,H120⟩ := setReg (s := s116) H116 (by decide) (by decide) (alu 28 28 29 .XOR)
    (by cases a.preset <;> decide) (decode116 _ _ H116.board) (retireXor _ _ H116.agree H116.board _) rfl
    28 (diff m a (slot m a) 24) (by decide) (by change cpuPut _ 28 (s116.reg 28 ^^^ s116.reg 29) = _;simp (config := {decide := true}) only [eq112, eq108, putOther, putSelf, regPC, diff] <;> rfl)
    (ev := quiet e 116) (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩)
  obtain ⟨s120,eq116⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s116 4) 28 (diff m a (slot m a) 24) := ⟨_,rfl⟩
  rw [← eq116] at step116 H120
  have mem120 : s120.mem = m := by rw [eq116,cpuPut_mem,cpuAdvance_mem];exact mem116
  obtain ⟨u120,step120,H124⟩ := setReg (s := s120) H120 (by decide) (by decide) (alu 7 7 28 .OR)
    (by cases a.preset <;> decide) (decode120 _ _ H120.board) (retireOr _ _ H120.agree H120.board ) rfl
    7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8 ||| diff m a (slot m a) 16 ||| diff m a (slot m a) 24) (by decide) (by change cpuPut _ 7 (s120.reg 7 ||| s120.reg 28) = _;simp (config := {decide := true}) only [eq116, eq112, eq108, eq104, eq100, putOther, putSelf, regPC] <;> rfl)
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  obtain ⟨s124,eq120⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s120 4) 7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8 ||| diff m a (slot m a) 16 ||| diff m a (slot m a) 24) := ⟨_,rfl⟩
  rw [← eq120] at step120 H124
  have mem124 : s124.mem = m := by rw [eq120,cpuPut_mem,cpuAdvance_mem];exact mem120
  have mask0 : s124.reg 7 = mask m a (slot m a) := by simp (config := {decide := true}) only [eq120, putOther, putSelf, regPC, mask] <;> rfl
  obtain ⟨u124,step124,H128⟩ := setReg (s := s124) H124 (by decide) (by decide) (flagOp)
    (by cases a.preset <;> decide) (decode124 _ _ H124.board) (retireFlag _ _ H124.agree H124.board ) rfl
    14 (if mask m a (slot m a) = 0 then 1 else 0) (by decide) (by change cpuPut _ 14 (if (s124.reg 7).toNat < 1 then 1 else 0) = _;rw [firstFlag,mask0])
    (ev := quiet e 124) (Event.mk.injEq .. |>.mpr ⟨H124.pc,H124.sp,rfl,rfl⟩)
  obtain ⟨s128,eq124⟩ : ∃ b : CPU, b = cpuPut (cpuAdvance s124 4) 14 (if mask m a (slot m a) = 0 then 1 else 0) := ⟨_,rfl⟩
  rw [← eq124] at step124 H128
  have mem128 : s128.mem = m := by rw [eq124,cpuPut_mem,cpuAdvance_mem];exact mem124
  have ptr1 : s128.reg 6 = addr (row a (slot m a-1)) := by simp (config := {decide := true}) only [eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, putOther, putSelf, regPC] <;> rfl
  have cp1 : s128.reg 11 = addr a.vote := by simp (config := {decide := true}) only [eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, eq40, eq36, putOther, putSelf, regPC, vote] <;> rfl
  have rest := second ha he s128 H128 mem128 ptr1 cp1 (by simp (config := {decide := true}) only [eq124, eq120, eq116, eq112, eq108, eq104, eq100, eq96, eq92, eq88, eq84, eq80, eq76, eq72, eq68, eq64, eq60, eq56, eq52, eq48, eq44, eq40, eq36, putOther, putSelf, regPC, out] <;> rfl) (by simp (config := {decide := true}) only [eq124, putOther, putSelf, regPC] <;> rfl) hit
  exact step36.pre (step40.pre (step44.pre (step48.pre (step52.pre (step56.pre (step60.pre (step64.pre (step68.pre (step72.pre (step76.pre (step80.pre (step84.pre (step88.pre (step92.pre (step96.pre (step100.pre (step104.pre (step108.pre (step112.pre (step116.pre (step120.pre (step124.pre (rest)))))))))))))))))))))))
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
  have arg1 : s0.reg 11 = addr a.vote := h.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  have run : Runs e m a m0 s0 (footprint e m a) := by
    unfold footprint
    obtain ⟨u0,step0,H4⟩ := read (s := s0) ha H0 (by decide) (by decide)
      11 a.vote 128 0 mem he.voteFits (by have := he.voteAligned;omega) ha.2.2.2.1 (fun _ h => Or.inr h)
      5 (by decide) 0 (by
        have ptr : s0.reg 11 = addr (a.vote) := by simp (config := {decide := true}) only [putOther, putSelf, regPC, arg1] <;> rfl
        rw [ptr];exact (BitVec.ofNat_add ..).symm)
      (by decide) (by cases a.preset <;> decide) (decode0 _ _ H0.board)
    let s4 := cpuPut (cpuAdvance s0 4) 5 (addr (slot m a))
    obtain ⟨u4,step4,H8⟩ := setReg (s := s4) H4 (by decide) (by decide) (addi 14 0 1)
      (by cases a.preset <;> decide) (decode4 _ _ H4.board) (retireAddi _ _ H4.agree H4.board _ _ _) rfl
      14 (1) (by decide) (rfl)
      (ev := quiet e 4) (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
    let s8 := cpuPut (cpuAdvance s4 4) 14 (1)
    have flag8 : s8.reg 5 = s8.reg 0 ↔ slot m a = 0 := by
      have z : s8.reg 0 = 0 := rfl
      rw [z];simp (config := {decide := true}) only [s8, s4, putOther, putSelf, regPC, ← BitVec.toNat_inj, wordNat (slotLt ..), BitVec.toNat_zero] <;> rfl
    have taken8 : s8.pc + (188#13).signExtend 64 = pcAt e 196 := by
      rw [show s8.pc = pcAt e 8 from H8.pc,pcAt,BitVec.add_assoc];rfl
    have cpu8 : cpuStep s8 (br 5 0 188 .BEQ) = {s8 with pc := pcAt e (if slot m a = 0 then 196 else 12)} := by
      change (if decide (s8.reg 5 = s8.reg 0) then {s8 with pc := s8.pc + (188#13).signExtend 64} else cpuAdvance s8 4) = _
      simp only [decide_eq_true_eq,flag8,taken8]
      split
      · rfl
      · exact congrArg (fun p => {s8 with pc := p}) (advanceAt (s := s8) H8.pc 4)
    obtain ⟨u8,step8,H12⟩ := branch (s := s8) H8 (by decide) (by decide) (br 5 0 188 .BEQ)
      (by cases a.preset <;> decide) (decode8 _ _ H8.board)
      (retireBeq _ s8 H8.agree H8.board 5 0 188 (by decide) (H8.even (by decide) (by decide))) rfl _ cpu8 rfl
    generalize pcAt e (if slot m a = 0 then 196 else 12) = pc8 at step8 H12
    let s12 := {s8 with pc := pc8}
    change Ready e a.preset (if slot m a = 0 then 196 else 12) u8 s12 at H12
    by_cases h8 : slot m a = 0
    case pos =>
      rw [ite_eq_left h8] at H12 ⊢
      have rest := publishResult ha he s12 H12 mem
        (by simp (config := {decide := true}) only [s12, s8, s4, putOther, putSelf, regPC, arg2] <;> rfl) 1 (by simp (config := {decide := true}) only [s12, s8, s4, putOther, putSelf, regPC] <;> rfl) (by decide) (by rw [ref,ite_eq_left h8];rfl)
      exact step0.pre (step4.pre (step8.pre (rest)))
    rw [ite_eq_right h8] at H12 ⊢
    obtain ⟨u12,step12,H16⟩ := read (s := s12) ha H12 (by decide) (by decide)
      10 a.state (beaconStateMinBytes a.preset) 48 mem he.stateFits (by have := he.stateAligned;omega) ha.2.2.1 (fun _ h => Or.inl h)
      6 (by cases a.preset <;> decide) 48 (by
        have ptr : s12.reg 10 = addr (a.state) := by simp (config := {decide := true}) only [s12, s8, s4, putOther, putSelf, regPC, arg0] <;> rfl
        rw [ptr];exact (BitVec.ofNat_add ..).symm)
      (by decide) (by cases a.preset <;> decide) (decode12 _ _ H12.board)
    let s16 := cpuPut (cpuAdvance s12 4) 6 (addr (current m a))
    have flag16 : (s16.reg 6).toNat ≤ (s16.reg 5).toNat ↔ current m a ≤ slot m a := by
      simp (config := {decide := true}) only [s16, s12, s8, s4, putOther, putSelf, regPC, wordNat (slotLt ..), wordNat (currentLt ..)] <;> rfl
    have taken16 : s16.pc + (192#13).signExtend 64 = pcAt e 208 := by
      rw [show s16.pc = pcAt e 16 from H16.pc,pcAt,BitVec.add_assoc];rfl
    have cpu16 : cpuStep s16 (br 5 6 192 .BGEU) = {s16 with pc := pcAt e (if current m a ≤ slot m a then 208 else 20)} := by
      change (if decide ((s16.reg 6).toNat ≤ (s16.reg 5).toNat) then {s16 with pc := s16.pc + (192#13).signExtend 64} else cpuAdvance s16 4) = _
      simp only [decide_eq_true_eq,flag16,taken16]
      split
      · rfl
      · exact congrArg (fun p => {s16 with pc := p}) (advanceAt (s := s16) H16.pc 4)
    obtain ⟨u16,step16,H20⟩ := branch (s := s16) H16 (by decide) (by decide) (br 5 6 192 .BGEU)
      (by cases a.preset <;> decide) (decode16 _ _ H16.board)
      (retireBgeu _ s16 H16.agree H16.board 5 6 192 (by decide) (H16.even (by decide) (by decide))) rfl _ cpu16 rfl
    generalize pcAt e (if current m a ≤ slot m a then 208 else 20) = pc16 at step16 H20
    let s20 := {s16 with pc := pc16}
    change Ready e a.preset (if current m a ≤ slot m a then 208 else 20) u16 s20 at H20
    by_cases h16 : current m a ≤ slot m a
    case pos =>
      rw [ite_eq_left h16] at H20 ⊢
      have rest := err2 ha s20 H20 mem (by rw [ref,ite_eq_right h8,ite_eq_left h16];rfl)
      exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (rest)))))
    rw [ite_eq_right h16] at H20 ⊢
    obtain ⟨u20,step20,H24⟩ := setReg (s := s20) H20 (by decide) (by decide) (window a.preset)
      (by cases a.preset <;> decide) (decode20 _ _ H20.board) (retireWindow a.preset _ _ H20.agree H20.board ) (by cases a.preset <;> rfl)
      7 (addr (period a)) (by decide) (by unfold period;cases a.preset <;> rfl)
      (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,by cases a.preset <;> rfl,rfl⟩)
    let s24 := cpuPut (cpuAdvance s20 4) 7 (addr (period a))
    obtain ⟨u24,step24,H28⟩ := setReg (s := s24) H24 (by decide) (by decide) (alu 7 5 7 .ADD)
      (by cases a.preset <;> decide) (decode24 _ _ H24.board) (retireAdd _ _ H24.agree H24.board _ _ _) rfl
      7 (addr (slot m a + period a)) (by decide) (by change cpuPut _ 7 (s24.reg 5 + s24.reg 7) = _;simp (config := {decide := true}) only [s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, ← BitVec.ofNat_add] <;> rfl)
      (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
    let s28 := cpuPut (cpuAdvance s24 4) 7 (addr (slot m a + period a))
    have flag28 : (s28.reg 7).toNat < (s28.reg 5).toNat ↔ ¬ slot m a + period a < 2^64 := by
      simp (config := {decide := true}) only [s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, wrap] <;> rfl
    have taken28 : s28.pc + (188#13).signExtend 64 = pcAt e 216 := by
      rw [show s28.pc = pcAt e 28 from H28.pc,pcAt,BitVec.add_assoc];rfl
    have cpu28 : cpuStep s28 (br 7 5 188 .BLTU) = {s28 with pc := pcAt e (if ¬ slot m a + period a < 2^64 then 216 else 32)} := by
      change (if decide ((s28.reg 7).toNat < (s28.reg 5).toNat) then {s28 with pc := s28.pc + (188#13).signExtend 64} else cpuAdvance s28 4) = _
      simp only [decide_eq_true_eq,flag28,taken28]
      split
      · rfl
      · exact congrArg (fun p => {s28 with pc := p}) (advanceAt (s := s28) H28.pc 4)
    obtain ⟨u28,step28,H32⟩ := branch (s := s28) H28 (by decide) (by decide) (br 7 5 188 .BLTU)
      (by cases a.preset <;> decide) (decode28 _ _ H28.board)
      (retireBltu _ s28 H28.agree H28.board 7 5 (188#13) (by apply access0_of_mod2;rw [taken28,pcAt,pcNat H28.code (by decide)];have := H28.code.aligned;omega)) rfl _ cpu28 rfl
    generalize pcAt e (if ¬ slot m a + period a < 2^64 then 216 else 32) = pc28 at step28 H32
    let s32 := {s28 with pc := pc28}
    change Ready e a.preset (if ¬ slot m a + period a < 2^64 then 216 else 32) u28 s32 at H32
    by_cases h28 : ¬ slot m a + period a < 2^64
    case pos =>
      rw [ite_eq_left h28] at H32 ⊢
      have rest := err4 ha s32 H32 mem (by rw [ref,ite_eq_right h8,ite_eq_right h16,ite_eq_left h28];rfl)
      exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (rest))))))))
    rw [ite_eq_right h28] at H32 ⊢
    have flag32 : (s32.reg 7).toNat ≤ (s32.reg 6).toNat ↔ slot m a + period a ≤ current m a := by
      simp (config := {decide := true}) only [s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, wordNat (by omega : slot m a + period a < 2^64), wordNat (currentLt ..)] <;> rfl
    have taken32 : s32.pc + (176#13).signExtend 64 = pcAt e 208 := by
      rw [show s32.pc = pcAt e 32 from H32.pc,pcAt,BitVec.add_assoc];rfl
    have cpu32 : cpuStep s32 (br 6 7 176 .BGEU) = {s32 with pc := pcAt e (if slot m a + period a ≤ current m a then 208 else 36)} := by
      change (if decide ((s32.reg 7).toNat ≤ (s32.reg 6).toNat) then {s32 with pc := s32.pc + (176#13).signExtend 64} else cpuAdvance s32 4) = _
      simp only [decide_eq_true_eq,flag32,taken32]
      split
      · rfl
      · exact congrArg (fun p => {s32 with pc := p}) (advanceAt (s := s32) H32.pc 4)
    obtain ⟨u32,step32,H36⟩ := branch (s := s32) H32 (by decide) (by decide) (br 6 7 176 .BGEU)
      (by cases a.preset <;> decide) (decode32 _ _ H32.board)
      (retireBgeu _ s32 H32.agree H32.board 6 7 176 (by decide) (H32.even (by decide) (by decide))) rfl _ cpu32 rfl
    generalize pcAt e (if slot m a + period a ≤ current m a then 208 else 36) = pc32 at step32 H36
    let s36 := {s32 with pc := pc32}
    change Ready e a.preset (if slot m a + period a ≤ current m a then 208 else 36) u32 s36 at H36
    by_cases h32 : slot m a + period a ≤ current m a
    case pos =>
      rw [ite_eq_left h32] at H36 ⊢
      have rest := err2 ha s36 H36 mem (by rw [ref,ite_eq_right h8,ite_eq_right h16,ite_eq_right h28,ite_eq_left h32];rfl)
      exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (rest)))))))))
    rw [ite_eq_right h32] at H36 ⊢
    have rest := complete ha he s36 H36 mem
      (by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, arg0] <;> rfl)
      (by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, arg1] <;> rfl)
      (by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, arg2] <;> rfl)
      (by simp (config := {decide := true}) only [s36, s32, s28, s24, s20, s16, s12, s8, s4, putOther, putSelf, regPC, slot] <;> rfl)
      h8 (by rw [ref,ite_eq_right h8,ite_eq_right h16,ite_eq_right h28,ite_eq_right h32];rfl)
    exact step0.pre (step4.pre (step8.pre (step12.pre (step16.pre (step20.pre (step24.pre (step28.pre (step32.pre (rest)))))))))
  obtain ⟨out,walk,ret,sys,post⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,post.1,post.2⟩⟩

end Lantern.Proofs.RISCV64.lantern_is_attestation_same_slot
