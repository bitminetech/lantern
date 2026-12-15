import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.AppDigits.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.AppDigits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppDigits
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireBne retireBltu mulOp mulhuOp retireSll retireAdd alu)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 29 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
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
    (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 17 ∧ r ≠ 16 ∧ r ≠ 12 ∧ r ≠ 30 ∧ r ≠ 31) : s.reg r = e.cpu.reg r :=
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
    (saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 29 → r ≠ 17 → r ≠ 16 → r ≠ 12 → r ≠ 30 → r ≠ 31 → t.reg r = e.cpu.reg r) :
    ∃ v, Fragment e u s v t ev ∧ Ready e p j v t := by
  obtain ⟨v,retire,board,agree,sys⟩ := rt
  have step := step32 h.agree h.board h.code k even lim h.pc op wide dec retire
  rw [cpu] at agree
  exact ⟨v,⟨fun _ _ _ rest => toNext step agree cpu nr obs rest,sys⟩,pc,code,saved,agree,board⟩

private theorem setReg (h : Ready e p k u s) (even : k%2 = 0) (lim : k+4 ≤ length p)
    (op : instruction) (wide : isRVC (half p k) = false)
    (dec : Dec32 p u k op) (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false)
    (dst : Reg) (val : Addr) (small : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 10 ∨ dst  = 28 ∨ dst = 29 ∨ dst = 17 ∨ dst  = 16 ∨ dst = 12 ∨ dst = 30 ∨ dst = 31)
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
    (small : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd  = 28 ∨ rd = 29 ∨ rd = 17 ∨ rd  = 16 ∨ rd = 12 ∨ rd = 30 ∨ rd = 31)
    (wide : isRVC (half a.preset k) = false) (dec : Dec32 a.preset u k (readAt rd base imm)) :
    let dest := cpuPut (cpuAdvance s 4) rd (addr v)
    ∃ v, Fragment e u s v dest (readLog e k (p+off)) ∧ Ready e a.preset (k+4) v dest := by
  obtain ⟨v,rt,bd,ag,sys,cpu,acc⟩ := loadField ha h.agree h.board base p n off v mem hf al ram allowed
    rd ok imm ptr
  have ret : Retired e.canRead u s 4 (readAt rd base imm) := by
    exact ⟨v,rt,bd,cpu.symm ▸ ag,sys⟩
  apply setReg h even lim _ wide dec ret rfl rd _ small cpu
  exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,acc,rfl⟩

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


def rb (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,1⟩],none⟩
def wb (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨true,addr p,1⟩],none⟩

private theorem retireByte {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base src : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 8
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 1)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem a v } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨hexec, hboard', hram'⟩ :=
    execute_STORE1_RAM next s base src imm boardNext regsNext ramNext win
  let written := putByte next a.toNat v
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [putByte_regs]; exact lookup_setNextPC m _)]
  · exact hboard'.of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨(regsNext.setPC pc).pc, (regsNext.setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

  · apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    apply (SystemRegistersAgree.setPC written pc r hr).trans
    exact congrArg (fun regs => regs.get? r) (putByte_regs next a.toNat v)





def loopLog (e : Env) (a : Args) : Nat → List Event
  | 0 => [quiet e 48,quiet e 52]
  | n+1 => quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 28 ::
      quiet e 32 :: wb e 36 (dst a+n) :: quiet e 40 :: quiet e 44 :: loopLog e a n

private structure Row (e : Env) (m : Memory) (a : Args) (n v : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a.preset 12 u s
  num : s.reg 5 = addr v
  ten : s.reg 6 = 10
  ptr : s.reg 12 = addr (dst a)
  left : s.reg 28 = addr n
  done : Progress m a s.mem n

private theorem arithmetic {n v : Nat} (h : Row e m a (n+1) v u s) (pref : Prefix a (n+1) v) :
    ∃ u28 s28, Ready e a.preset 28 u28 s28 ∧ s28.mem = s.mem ∧
      s28.reg 30 = addr (v/10) ∧ s28.reg 31 = addr (v%10+48) ∧ s28.reg 6 = 10 ∧
      s28.reg 28 = addr (n+1) ∧ s28.reg 12 = addr (dst a) ∧
      ∀ l, Runs e m a u28 s28 l → Runs e m a u s (quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: l) := by
  let s12 := s
  have H12 := h.ready
  have hv := pref.bound
  have le := pref.le
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide) (by unfold length;decide) (quotient 30)
    (by cases a.preset <;> decide) (decode12 _ _ H12.board)
    (retireDiv _ _ H12.agree H12.board 30 (by rw [h.ten];decide)) rfl 30 (addr (v/10)) (by decide) (by
      change cpuPut (cpuAdvance s12 4) 30 (addr ((s12.reg 5).toNat / (s12.reg 6).toNat)) = _
      rw [h.num,h.ten,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv];rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 30 (addr (v/10))
  have quo : s16.reg 30 = addr (v/10) := putSelf _ _ _ _ (by decide)
  have ten : s16.reg 6 = 10 := (putOther _ _ _ _ _ (by decide)).trans h.ten
  have num : s16.reg 5 = addr v := (putOther _ _ _ _ _ (by decide)).trans h.num
  obtain ⟨u20,f16,H20⟩ := setReg (s := s16) H16 (by decide) (by unfold length;decide) (mulInst)
    (by cases a.preset <;> decide) (decode16 _ _ H16.board)
    (retireProduct _ _ H16.agree H16.board) rfl 31 (addr (v/10*10)) (by decide) (by
      change cpuPut (cpuAdvance s16 4) 31 (mult_to_bits_half .Signed .Signed (s16.reg 30) (s16.reg 6) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,quo,ten];unfold addr;rw [BitVec.ofNat_mul];rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s20 := cpuPut (cpuAdvance s16 4) 31 (addr (v/10*10))
  obtain ⟨u24,f20,H24⟩ := setReg (s := s20) H20 (by decide) (by unfold length;decide) (alu 31 5 31 .SUB)
    (by cases a.preset <;> decide) (decode20 _ _ H20.board)
    (retireSub _ _ H20.agree H20.board _ _ _) rfl 31 (addr (v%10)) (by decide) (by
      change cpuPut (cpuAdvance s20 4) 31 (s20.reg 5 - s20.reg 31) = _
      simp (config := {decide := true}) only [s20,num,putOther,putSelf]
      have hv' : addr v - addr (v/10*10) = addr (v%10) := by
        rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,show v%10+v/10*10 = v by omega]
      rw [hv'])
    (ev := quiet e 20) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s20 4) 31 (addr (v%10))
  obtain ⟨u28,f24,H28⟩ := setReg (s := s24) H24 (by decide) (by unfold length;decide) (addi 31 31 48)
    (by cases a.preset <;> decide) (decode24 _ _ H24.board)
    (retireAddi _ _ H24.agree H24.board _ _ _) rfl 31 (addr (v%10+48)) (by decide) (by
      change cpuPut (cpuAdvance s24 4) 31 (s24.reg 31 + addr 48) = _
      simp (config := {decide := true}) only [s24,← BitVec.ofNat_add,putOther,putSelf])
    (ev := quiet e 24) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s24 4) 31 (addr (v%10+48))
  refine ⟨u28,s28,H28,rfl,?_,?_,?_,?_,?_,fun _ hl => f12.pre (f16.pre (f20.pre (f24.pre hl)))⟩
  all_goals simp (config := {decide := true}) only [s28,s24,s20,s16,s12,putOther,putSelf,h.ten,h.left,h.ptr]

private theorem digitCase (he : Entry m a) (ha : admitted e m a) {n v : Nat}
    (h : Row e m a (n+1) v u s) (pref : Prefix a (n+1) v) :
    ∃ w t, Ready e a.preset 40 w t ∧ t.reg 30 = addr (v/10) ∧ t.reg 6 = 10 ∧
      t.reg 12 = addr (dst a) ∧ t.reg 28 = addr n ∧
      Progress m a t.mem n ∧ ∀ l, Runs e m a w t l →
        Runs e m a u s (quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 28 ::
          quiet e 32 :: wb e 36 (dst a+n) :: l) := by
  have le := pref.le
  have b := bounds he
  obtain ⟨u28,s28,H28,m28,quo,digit28,ten,cnt,ptr,pre⟩ := arithmetic h pref
  obtain ⟨u32,f28,H32⟩ := setReg (s := s28) H28 (by decide) (by unfold length;decide) (addi 28 28 4095)
    (by cases a.preset <;> decide) (decode28 _ _ H28.board)
    (retireAddi _ _ H28.agree H28.board _ _ _) rfl 28 (addr n) (by decide) (by
      change cpuPut (cpuAdvance s28 4) 28 (s28.reg 28 + (4095 : BitVec 12).signExtend 64) = _
      simp (config := {decide := true}) only [cnt,putOther]
      have eq : addr (n+1) + (4095 : BitVec 12).signExtend 64 = addr n := by
        unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
      rw [eq])
    (ev := quiet e 28) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  let s32 := cpuPut (cpuAdvance s28 4) 28 (addr n)
  obtain ⟨u36,f32,H36⟩ := setReg (s := s32) H32 (by decide) (by unfold length;decide) (alu 10 12 28 .ADD)
    (by cases a.preset <;> decide) (decode32 _ _ H32.board)
    (retireAdd _ _ H32.agree H32.board _ _ _) rfl 10 (addr (dst a+n)) (by decide) (by
      change cpuPut (cpuAdvance s32 4) 10 (s32.reg 12 + s32.reg 28) = _
      simp (config := {decide := true}) only [s32,ptr,← BitVec.ofNat_add,putOther,putSelf])
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s32 4) 10 (addr (dst a+n))
  have m36 : s36.mem = s.mem := m28
  have dig : s36.reg 31 = addr (v%10+48) := by
    simp (config := {decide := true}) only [s36,s32,digit28,putOther,putSelf]
  have loc : s36.reg 10 + (0 : BitVec 12).signExtend 64 = addr (dst a+n) := by
    rw [show s36.reg 10 = addr (dst a+n) from putSelf _ _ _ _ (by decide)]
    exact BitVec.add_zero _
  have ram : RAMWindow (s36.reg 10 + (0 : BitVec 12).signExtend 64) 1 := by
    rw [loc,show addr (dst a+n) = addr (dst a) + addr n from BitVec.ofNat_add ..]
    exact ha.2.2.2.2.offset (k := n) le
  obtain ⟨w,rw',bw,aw,sys'⟩ := retireByte u36 s36 H36.agree H36.board 10 31 0 ram
  have st : Retired e.canRead u36 s36 4 emitByte := ⟨w,rw',bw,aw,sys'⟩
  let post := writeMem1 s.mem (addr (dst a+n)) (digit a.num (count a) n)
  let c := {cpuAdvance s36 4 with mem := post}
  have digitVal : (s36.reg 31).setWidth 8 = digit a.num (count a) n := by
    rw [dig,pref.last]
  have cpu' : cpuStep s36 emitByte = c := by
    change {cpuAdvance s36 4 with mem := writeMem1 s36.mem (s36.reg 10 + (0 : BitVec 12).signExtend 64) ((s36.reg 31).setWidth 8)} = _
    rw [loc,digitVal,m36]
  have H := h.ready
  have frame : ∀ q, q ≠ addr (dst a+n) → post q = s.mem q :=
    fun q hn => by simp [post,writeMem1,hn,Ne.symm hn]
  have done : Progress m a post n :=
    advance he h.done (by omega) (by simp [post,writeMem1]) frame
  have hw : Writable a (addr (dst a+n)) := inRange (n := count a) b.1 le
  have code : Placed a.preset e.canRead e.base post := by
    refine ⟨H.code.window,H.code.aligned,?_,H.code.mapped⟩
    intro j hj
    have im : image e (e.base + addr j) := by
      have hw := H.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun eq => ha.2.1.dataApart _ (eq.symm ▸ hw) im)).trans (H.code.loaded j hj)

  obtain ⟨z,f36,Z⟩ := exec32 (s := s36) H36 (by decide) (by unfold length;decide) emitByte
    (by cases a.preset <;> decide) (decode36 _ _ H36.board) st rfl cpu'
    (ev := wb e 36 (dst a+n)) (Event.mk.injEq .. |>.mpr
      ⟨H36.pc,H36.sp,congrArg (fun x => [DataAccess.mk true x 1]) loc,rfl⟩) (j := 40)
    (advanceAt (s := s36) H36.pc 4) code H36.saved
  refine ⟨z,c,Z,?_,?_,?_,?_,done,?_⟩
  · change s36.reg 30 = _
    simp (config := {decide := true}) only [s36,s32,quo,putOther]
  · change s36.reg 6 = _
    simp (config := {decide := true}) only [s36,s32,ten,putOther]
  · change s36.reg 12 = _
    simp (config := {decide := true}) only [s36,s32,ptr,putOther]
  · change s36.reg 28 = _
    simp (config := {decide := true}) only [s36,s32,putOther,putSelf]
  intro l hl
  exact pre _ (f28.pre (f32.pre (f36.pre hl)))

private theorem loop (he : Entry m a) (ha : admitted e m a) {n v : Nat}
    (h : Row e m a n v u s) (pref : Prefix a n v) (pos : 0 < n) :
    Runs e m a u s (loopLog e a n) := by
  induction n generalizing u s v with
  | zero => omega
  | succ n ih =>
    rw [loopLog]
    have := pref.le
    have := bounds he
    obtain ⟨u40,s40,H40,num,ten,ptr,cnt,done,pre⟩ := digitCase he ha h pref
    apply pre
    obtain ⟨u44,f40,H44⟩ := setReg (s := s40) H40 (by decide) (by unfold length;decide) (addi 5 30 0)
      (by cases a.preset <;> decide) (decode40 _ _ H40.board)
      (retireAddi _ _ H40.agree H40.board _ _ _) rfl 5 (addr (v/10)) (by decide) (by
        change cpuPut (cpuAdvance s40 4) 5 (s40.reg 30 + 0#64) = _
        rw [num,BitVec.add_zero])
      (ev := quiet e 40) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
    let s44 := cpuPut (cpuAdvance s40 4) 5 (addr (v/10))
    have val : s44.reg 28 = addr n := by simp (config := {decide := true}) only [s44,cnt,putOther]
    have ne : s44.reg 28 ≠ s44.reg 0 ↔ n ≠ 0 := by
      rw [val]
      change addr (n) ≠ 0 ↔ _
      rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)];rfl
    let next := if n ≠ 0 then 12 else 48
    have cpu : cpuStep s44 (br 28 0 8160 .BNE) = {s44 with pc := pcAt e next} := by
      change (if decide (s44.reg 28 ≠ s44.reg 0) then
        {s44 with pc := s44.pc + (8160 : BitVec 13).signExtend 64} else cpuAdvance s44 4) = _
      have taken : s44.pc + (8160 : BitVec 13).signExtend 64 = pcAt e 12 := by
        rw [H44.pc,pcAt,BitVec.add_assoc];unfold pcAt;apply congrArg (fun x => e.base+x);decide
      simp only [decide_eq_true_eq,ne,taken,next]
      split
      · rfl
      · exact congrArg (fun pc => {s44 with pc := pc}) (advanceAt (s := s44) H44.pc 4)
    obtain ⟨w,f44,J⟩ := branch (s := s44) H44 (by decide) (by unfold length;decide) (br 28 0 8160 .BNE)
      (by cases a.preset <;> decide) (decode44 _ _ H44.board)
      (retireBne _ _ H44.agree H44.board 28 0 8160 (by decide)
        (H44.even (by decide) (by unfold length;decide))) rfl next cpu rfl
    let t := {s44 with pc := pcAt e next}
    apply f40.pre
    apply f44.pre
    have ht : Ready e a.preset next w t := J
    by_cases z : n = 0
    · have j : next = 48 := ite_eq_right (by simp [z])
      rw [j] at ht
      rw [z] at done ⊢
      exact finish ha ht (after he done) (by decide) (by unfold length;decide)
        (by cases a.preset <;> decide) (by cases a.preset <;> decide) (decode48 _ _ ht.board) (decode52 _)
    · have j : next = 12 := ite_eq_left z
      rw [j] at ht
      apply ih _ pref.next (by omega)
      refine ⟨ht,?_,?_,?_,val,done⟩
      · change s44.reg 5 = _
        simp (config := {decide := true}) only [s44,ten,ptr,putOther,putSelf]
      · change s44.reg 6 = _
        simp (config := {decide := true}) only [s44,ten,ptr,putOther,putSelf]
      · change s44.reg 12 = _
        simp (config := {decide := true}) only [s44,ten,ptr,putOther,putSelf]

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) : List Event :=
  readLog e 0 a.value :: readLog e 4 a.len :: quiet e 8 :: loopLog e a (count a)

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
  have arg0 : s0.reg 10 = addr a.value := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.len := h.argRegs 1 (by simp [argsList])

  obtain ⟨u4,f0,H4⟩ := read ha H0 (by decide) (by unfold length;decide)
    10 a.value 8 0 a.num (by change u64At s0.mem _ = _;rw [mem];exact he.numEq)
    he.valueFit he.valueAligned ha.2.2.1 (fun _ hq => .inl hq) 5 (by decide) 0
    (by rw [arg0];exact BitVec.add_zero _) (by decide)
    (by cases a.preset <;> decide) (decode0 _ _ H0.board)
  let s4 := cpuPut (cpuAdvance s0 4) 5 (addr a.num)
  obtain ⟨u8,f4,H8⟩ := read ha H4 (by decide) (by unfold length;decide)
    11 a.len 8 0 a.size (by change u64At s4.mem _ = _;rw [← he.sizeEq,← mem];rfl)
    he.lenFit he.lenAligned ha.2.2.2.1 (fun _ hq => .inr hq) 28 (by decide) 0
    (by rw [show s4.reg 11 = _ from (putOther s0 4 5 11 (addr a.num) (by decide)).trans arg1];exact BitVec.add_zero _) (by decide)
    (by cases a.preset <;> decide) (decode4 _ _ H4.board)
  let s8 := cpuPut (cpuAdvance s4 4) 28 (addr a.size)
  obtain ⟨u12,f8,H12⟩ := setReg (s := s8) H8 (by decide) (by unfold length;decide) (addi 6 0 10)
    (by cases a.preset <;> decide) (decode8 _ _ H8.board)
    (retireAddi _ _ H8.agree H8.board _ _ _) rfl 6 (10) (by decide) (by
      change cpuPut (cpuAdvance s8 4) 6 (s8.reg 0 + 10) = _
      rfl)
    (ev := quiet e 8) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s12 := cpuPut (cpuAdvance s8 4) 6 (10)
  have arg2 : s0.reg 12 = addr (dst a) := h.argRegs 2 (by simp [argsList])
  have tRun : Runs e m a u12 s12 (loopLog e a (count a)) := by
    apply loop he ha _ (first he) he.positive
    refine ⟨H12,?_,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s12,s8,s4,putOther,putSelf]
    · exact putSelf _ _ _ _ (by decide)
    · simp (config := {decide := true}) only [s12,s8,s4,putOther,arg2]
    · simp (config := {decide := true}) only [s12,s8,putOther,putSelf,count]
    · change Progress m a s0.mem _
      rw [mem];exact start _ _
  have run : Runs e m a m0 s0 (footprint e m a) := f0.pre (f4.pre (f8.pre tRun))
  obtain ⟨out,walk,ret,sys,ok⟩ := run
  exact ⟨⟨out,walk,⟨ret,sys⟩,ok.1,ok.2⟩⟩

end Lantern.Proofs.RISCV64.AppDigits
