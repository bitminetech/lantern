import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.WithdrawalAppend.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.WithdrawalAppend

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WithdrawalAppend
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSll)
open lantern_store_size (alu retireAdd)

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

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[],none⟩
def rd (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩
def wr (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨true,addr p,8⟩],none⟩


def rb (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,1⟩],none⟩
def wb (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨true,addr p,1⟩],none⟩

def successLog (k : Source) (e : Env) (a : Args) :=
  [rd e 12 (countPtr a), quiet e 16,
    quiet e 20, quiet e 24,
    quiet e 28, wr e 32 (dst a),
    rd e 36 a.validatorIndex, wr e 40 (dst a+8),
    wr e 44 (dst a+32), rb e 48 (src k a+0),
    wb e 52 (dst a+16+0), rb e 56 (src k a+1),
    wb e 60 (dst a+16+1), rb e 64 (src k a+2),
    wb e 68 (dst a+16+2), rb e 72 (src k a+3),
    wb e 76 (dst a+16+3), rb e 80 (src k a+4),
    wb e 84 (dst a+16+4), rb e 88 (src k a+5),
    wb e 92 (dst a+16+5), rb e 96 (src k a+6),
    wb e 100 (dst a+16+6), rb e 104 (src k a+7),
    wb e 108 (dst a+16+7), rb e 112 (src k a+8),
    wb e 116 (dst a+16+8), rb e 120 (src k a+9),
    wb e 124 (dst a+16+9), rb e 128 (src k a+10),
    wb e 132 (dst a+16+10), rb e 136 (src k a+11),
    wb e 140 (dst a+16+11), rb e 144 (src k a+12),
    wb e 148 (dst a+16+12), rb e 152 (src k a+13),
    wb e 156 (dst a+16+13), rb e 160 (src k a+14),
    wb e 164 (dst a+16+14), rb e 168 (src k a+15),
    wb e 172 (dst a+16+15), rb e 176 (src k a+16),
    wb e 180 (dst a+16+16), rb e 184 (src k a+17),
    wb e 188 (dst a+16+17), rb e 192 (src k a+18),
    wb e 196 (dst a+16+18), rb e 200 (src k a+19),
    wb e 204 (dst a+16+19), rd e 208 a.amount,
    wr e 212 (dst a+40), quiet e 216,
    wr e 220 (countPtr a), quiet e 224,
    quiet e 226]

def footprint (k : Source) (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  rd e 0 a.index :: quiet e 4 :: quiet e 8 ::
    (if a.number+1 < 2^64 then successLog k e a else [quiet e 228,quiet e 230])

variable {k : Source}

structure Replay (k : Source) (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint k e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec k).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec k).writable m a q → final.cpu.mem q = m q

private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted k e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed k e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬(spec k).writable m a p → mem p = e.cpu.mem p) : Placed k e.canRead e.base mem := by
  refine ⟨hs.window, hs.aligned, ?_, hs.mapped⟩
  intro j hj
  have hi : image e (e.base + addr j) := by
    have hw := hs.window.noWrap
    unfold image Within
    rw [ha.1.size, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    omega
  exact (h _ (fun hw => ha.2.1.dataApart _ hw hi)).trans (hs.loaded j hj)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 := by decide

private structure Ready (k : Source) (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  frame : ∀ p, ¬Writable a p → s.mem p = m p
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready k e m a i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide)

private def Runs (k : Source) (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ (spec k).result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬(spec k).writable m a q → f.cpu.mem q = m q)

private theorem Ready.code {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat}
    {u : SailMachine} {s : CPU} (h : Ready k e m a i u s) (ha : admitted k e m a) :
    Placed k e.canRead e.base s.mem := by
  apply keepCode ha (ha.1.placed ▸ ha.2.1.placed)
  intro q hq
  exact (h.frame q hq).trans (ha.2.1.memory q).symm

private theorem Ready.update {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat} {u u' : SailMachine} {s : CPU} (h : Ready k e m a j u s)
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 28 ∨ r = 10)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready k e m a (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.frame,?_,ag,bd⟩
  intro k x y z w t
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t)

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted k e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready k e m a i u s)
    (ins : instruction) (room : i+4 ≤ 232) (align : i%2 = 0)
    (wide : isRVC (half k i) = false) (decode : Dec32 k u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 10)
    (v : Addr) (data : List DataAccess)
    (exec : ∃ w, (retireScalar 4 ins).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w (cpuPut (cpuAdvance s 4) rd v) ∧ SystemRegistersAgree u w ∧
      cpuStep s ins = cpuPut (cpuAdvance s 4) rd v ∧ accesses s ins = data)
    (log : List Event)
    (next : ∀ w t, Ready k e m a (i+4) w t → t.mem = s.mem → t.reg rd = v →
      (∀ k, k ≠ rd → t.reg k = s.reg k) → Runs k e m a w t log) :
    Runs k e m a u s (⟨pcAt e i,e.cpu.reg 2,data,none⟩ :: log) := by
  have code : Placed k e.canRead e.base s.mem := h.code ha
  obtain ⟨w,rt,bd,ag,sys,cpu,acc⟩ := exec
  have step := step32 h.agree h.board code i align room h.pc ins wide decode rt
  let t := cpuPut (cpuAdvance s 4) rd v
  have obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ⟨pcAt e i,e.cpu.reg 2,data,none⟩ := by
    rw [h.pc,h.sp,acc]
  have ready : Ready k e m a (i+4) w t := h.update rd v (by rcases dst with rfl|rfl|rfl|rfl|rfl <;> decide) ag bd
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t ready (by unfold t;rw [cpuPut_mem];rfl) (putSelf s 4 rd v hn) (fun k => putOther s 4 rd k v)
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩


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


private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted k e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready k e m a i u s)
    (r base : Reg) (imm : BitVec 12) (p : Nat)
    (ptr : s.reg base + imm.signExtend 64 = addr p) (fit : Fits p 8)
    (aligned : p % 8 = 0) (ram : RAMWindow (addr p) 8)
    (perm : ∀ q, Within p 8 q → Readable k a q) (v : Nat) (val : u64At s.mem p = v) :
    let ins := readAt r base imm
    let dest := cpuPut (cpuAdvance s 4) r (addr v)
    ∃ w, (retireScalar 4 ins).run u = .ok true w ∧ ScalarBoard w ∧ StateAgrees e.canRead w dest ∧
      SystemRegistersAgree u w ∧ cpuStep s ins = dest ∧
      accesses s ins = [⟨false, addr p, 8⟩] := by
  intro ins dest
  have win : RAMWindow (s.reg base + imm.signExtend 64) 8 := ptr.symm ▸ ram
  have hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),aligned]
  have hr : canReadSpan e.canRead (s.reg base + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (perm _
      (addr_within_sub fit (by decide : 0+8 ≤ 8) hj)))
  obtain ⟨w,rt,bw,aw,sys⟩ := NodeForkLimit.retire_load_8 u s h.agree h.board 4 base r imm win hal hr
  have eq : read64Mem s.mem (s.reg base + imm.signExtend 64) = addr v := by
    rw [ptr,read64Mem_eq_ofNat_u64At s.mem _ fit,val]
  refine ⟨w,rt,bw,?_,sys,?_,congrArg (fun p => [DataAccess.mk false p 8]) ptr⟩
  · unfold dest;rw [← eq];exact aw
  · unfold dest;rw [← eq];rfl

private theorem branchEq {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted k e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready k e m a i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 232) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half k i) = false) (decode : Dec32 k u i (br r y delta .BEQ))
    (pc : addr i + delta.signExtend 64 = addr j)
    (log : List Event)
    (next : ∀ v t, Ready k e m a (if s.reg r = s.reg y then j else i+4) v t →
      t.mem = s.mem → (∀ k, t.reg k = s.reg k) → Runs k e m a v t log) :
    Runs k e m a u s (quiet e i :: log) := by
  have code : Placed k e.canRead e.base s.mem := h.code ha
  have evenPc : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcAt,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := NodeStreamList.retireBeq u s h.agree h.board r y delta even evenPc
  have step := step32 h.agree h.board code i align room h.pc (br r y delta .BEQ) wide decode rt
  let t := cpuStep s (br r y delta .BEQ)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r y delta .BEQ),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if s.reg r = s.reg y then j else i+4)} := by
    change (if decide (s.reg r = s.reg y) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [decide_eq_true_eq]
    by_cases z : s.reg r = s.reg y
    · rw [ite_eq_left z,ite_eq_left z,dest]
    · rw [ite_eq_right z,ite_eq_right z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
  have ready : Ready k e m a (if s.reg r = s.reg y then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.frame,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq]) (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩


private structure Copying (k : Source) (m : Lantern.Reference.Memory) (a : Args) (n : Nat)
    (mem : Lantern.Reference.Memory) : Prop where
  head : Filled k m a 2 mem
  bytes : ∀ j, j < n ∨ (20 ≤ j ∧ j < 24) →
    mem (addr (dst a+16+j)) = padded (recipient k m a) (addr j)

private theorem beginCopy {m mem : Lantern.Reference.Memory} {a : Args}
    (he : Entry k m a) (h : Filled k m a 2 mem) :
    Copying k m a 0 (store64Mem mem (addr (dst a+32)) 0) := by
  have fit := he.wordFit (by decide : 4 < 6)
  have outside := store64Mem_outside mem (dst a+32) 0 fit
  have lim := he.outFit
  unfold Fits at lim
  constructor
  · constructor
    · intro q hq
      exact (outside q (fun hw => hq (offsetWrite (by decide : 4 < 6) hw))).trans (h.frame q hq)
    intro j hj
    have eq := h.words j hj
    refine ⟨eq.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) eq.2⟩
    intro i hi
    apply outside
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  intro j hj
  rw [show dst a+16+j = dst a+32+(j-16) by omega,store64Mem_byte mem _ _ fit _ (by omega)]
  unfold padded
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),dite_eq_right (by omega)]
  simp

private theorem Copying.next {m mem : Lantern.Reference.Memory} {a : Args} {n : Nat}
    (h : Copying k m a n mem) (he : Entry k m a) (hn : n < 20) :
    Copying k m a (n+1) (writeMem1 mem (addr (dst a+16+n)) (m (addr (src k a+n)))) := by
  have lim := he.outFit
  unfold Fits at lim
  have written : Writable a (addr (dst a+16+n)) := by
    right
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have neq (x : Nat) (hx : x < 2^64) (ne : x ≠ dst a+16+n) : addr x ≠ addr (dst a+16+n) := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (by omega)] at this
    contradiction
  constructor
  · constructor
    · intro q hq
      rw [writeMem1,ite_eq_right (show q ≠ _ from fun eq => hq (eq.symm ▸ written))]
      exact h.head.frame q hq
    intro j hj
    have eq := h.head.words j hj
    refine ⟨eq.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) eq.2⟩
    intro i hi
    exact ite_eq_right (neq _ (by omega) (by omega))
  intro j hj
  by_cases e : j = n
  · subst j
    rw [writeMem1,ite_eq_left rfl,pad_eq hn]
  rw [writeMem1,ite_eq_right (neq _ (by omega) (by omega))]
  exact h.bytes j (by omega)

private theorem Copying.done {m mem : Lantern.Reference.Memory} {a : Args}
    (h : Copying k m a 20 mem) (he : Entry k m a) : Filled k m a 5 mem := by
  refine ⟨h.head.frame,?_⟩
  intro j hj
  by_cases small : j < 2
  · exact h.head.words j small
  refine ⟨value_lt he j,?_⟩
  rw [← word_eq he]
  have eq : word (newRow k m a) j = u64At (padded (recipient k m a)) ((j-2)*8) := by
    rcases (show j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl <;> rfl
  rw [eq]
  apply readCongr
  intro i hi
  rw [show dst a+j*8 + i = dst a+16+((j-2)*8 + i) by omega]
  exact h.bytes _ (by omega)

private theorem byteStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted k e m a) (he : Entry k m a)
    (n i : Nat) (hn : n < 20) (hi : i+8 ≤ 232) (al : i%2 = 0)
    (x y : BitVec 12) (hx : x.signExtend 64 = addr (k.skip+n)) (hy : y.signExtend 64 = addr (40+n))
    (wide : isRVC (half k i) = false) (wide' : isRVC (half k (i+4)) = false)
    (dec : ∀ u, ScalarBoard u → Dec32 k u i (getByte x))
    (dec' : ∀ u, ScalarBoard u → Dec32 k u (i+4) (putByteAt y))
    {u : SailMachine} {s : CPU} (h : Ready k e m a i u s)
    (out : s.reg 7 = addr (base a)) (count : s.reg 6 = addr a.count) (input : s.reg 10 = addr a.list)
    (done : Copying k m a n s.mem) (log : List Event)
    (next : ∀ v t, Ready k e m a (i+8) v t → t.reg 7 = addr (base a) →
      t.reg 6 = addr a.count → t.reg 10 = addr a.list → Copying k m a (n+1) t.mem →
      Runs k e m a v t log) :
    Runs k e m a u s (rb e i (src k a+n)::wb e (i+4) (dst a+16+n)::log) := by
  let q := addr (src k a+n)
  refine putStep ha h (getByte x) (by omega) al wide (dec u h.board) rfl 5 (by decide)
    ((m q).zeroExtend 64) [⟨false,q,1⟩] ?_ _ ?_
  · have row : s.reg 13 = addr a.source :=
      (h.saved _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (ha.2.1.argRegs 3 (by simp [argsList]))
    have loc : s.reg 13 + x.signExtend 64 = q := by
      unfold q src
      rw [row,hx,← BitVec.ofNat_add,Nat.add_assoc]
    have fit := he.srcFit
    unfold Fits at fit
    have perm : e.canRead q 1 = true := by
      apply ha.2.1.readPerm
      refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      unfold q Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    have win : RAMWindow (s.reg 13 + x.signExtend 64) 1 := loc.symm ▸ ha.1.readableRAM _ perm
    have allowed : canReadSpan e.canRead (s.reg 13 + x.signExtend 64) 1 = true := by
      rw [loc];simp [canReadSpan,perm]
    have run := execute_LOAD1_RAM (setNextPC u (cpuAdvance s 4).pc) s 13 5 x true
      (h.board.of_system (SystemRegistersAgree.setNextPC u _)) (h.agree.regs.next _)
      (h.agree.ram.of_mem_eq rfl) win allowed
    obtain ⟨v,rt,bd,ag,sys⟩ := AppSpace.retireGpr h.agree h.board 4 (getByte x) 5 _ run
    have val : s.mem (s.reg 13 + x.signExtend 64) = m q := by
      rw [loc]
      apply h.frame
      intro hw
      have inside := he.writtenInside hw
      have apart := he.sourceApart
      have lim : k.skip+20 ≤ k.width := by cases k <;> decide
      unfold Within q at inside
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at inside
      unfold src at inside
      unfold Apart at apart
      omega
    refine ⟨v,rt,bd,?_,sys,?_,congrArg (fun r => [DataAccess.mk false r 1]) loc⟩
    · rw [← val];exact ag
    · rw [← val];rfl
  intro v b B same val keep
  have dest : b.reg 7 = addr (base a) := (keep 7 (by decide)).trans out
  have ptr : b.reg 7 + y.signExtend 64 = addr (dst a+16+n) := by
    rw [dest,hy,← BitVec.ofNat_add,show base a+(40+n) = dst a+16+n by unfold dst;omega]
  have win : RAMWindow (b.reg 7 + y.signExtend 64) 1 := by
    rw [ptr, Nat.add_assoc,show addr (dst a+(16+n)) = addr (dst a)+addr (16+n) from BitVec.ofNat_add ..]
    exact ha.2.2.2.2.2.2.offset (k := 16+n) (by omega)
  obtain ⟨w,rt,bw,aw,sys⟩ := retireByte v b B.agree B.board 7 5 y win
  have step := step32 B.agree B.board (B.code ha) (i+4) (by omega) hi B.pc
    (putByteAt y) wide' (dec' v B.board) rt
  let post := writeMem1 s.mem (addr (dst a+16+n)) (m q)
  let c := { cpuAdvance b 4 with mem := post }
  have cpu : cpuStep b (putByteAt y) = c := by
    change { cpuAdvance b 4 with mem := writeMem1 b.mem (b.reg 7 + y.signExtend 64) ((b.reg 5).setWidth 8) } = _
    rw [ptr,val,same]
    simp [c,post]
  change StateAgrees e.canRead w (cpuStep b (putByteAt y)) at aw
  rw [cpu] at aw
  have copied : Copying k m a (n+1) c.mem := done.next he hn
  have C : Ready k e m a (i+8) w c :=
    ⟨advanceAt (s := b) B.pc 4,copied.head.frame,B.saved,aw,bw⟩
  have obs : (⟨b.pc,b.reg 2,accesses b (putByteAt y),none⟩ : Event) = wb e (i+4) (dst a+16+n) :=
    Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,congrArg (fun p => [DataAccess.mk true p 1]) ptr,rfl⟩
  obtain ⟨f,wk,abi,sys',rest⟩ := next w c C dest ((keep 6 (by decide)).trans count)
    ((keep 10 (by decide)).trans input) copied
  exact ⟨f,toNext (e := e) step aw cpu rfl obs wk,abi,sys.trans sys',rest⟩


private theorem storeStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted k e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready k e m a i u s)
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 232) (align : i%2 = 0)
    (wide : isRVC (half k i) = false) (decode : Dec32 k u i (publish r b imm))
    (p : Nat) (ptr : s.reg b + imm.signExtend 64 = addr p) (fit : Fits p 8)
    (aligned : p % 8 = 0) (ram : RAMWindow (addr p) 8)
    (perm : ∀ q, Within p 8 q → Writable a q) (v : Addr) (val : s.reg r = v)
    (log : List Event)
    (next : ∀ w t, Ready k e m a (i+4) w t → t.mem = store64Mem s.mem (addr p) v →
      (∀ j, t.reg j = s.reg j) → Runs k e m a w t log) :
    Runs k e m a u s (wr e i p :: log) := by
  have win : RAMWindow (s.reg b + imm.signExtend 64) 8 := ptr.symm ▸ ram
  have hal : (s.reg b + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),aligned]
  obtain ⟨w,rt,bw,aw,sys⟩ := NodeForkLimit.retire_store_8 u s h.agree h.board 4 r b imm win hal
  have step := step32 h.agree h.board (h.code ha) i align room h.pc (publish r b imm) wide decode rt
  let post := store64Mem s.mem (addr p) v
  let t := { cpuAdvance s 4 with mem := post }
  have cpu : cpuStep s (publish r b imm) = t := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg b + imm.signExtend 64) (s.reg r) } = _
    rw [ptr,val]
  change StateAgrees e.canRead w (cpuStep s (publish r b imm)) at aw
  rw [cpu] at aw
  have H : Ready k e m a (i+4) w t := by
    refine ⟨advanceAt (s := s) h.pc 4,?_,h.saved,aw,bw⟩
    intro q hq
    exact (store64Mem_outside s.mem p v fit q (fun hw => hq (perm _ hw))).trans (h.frame q hq)
  have obs : (⟨s.pc,s.reg 2,accesses s (publish r b imm),none⟩ : Event) = wr e i p :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t H rfl (fun _ => rfl)
  exact ⟨f,toNext (e := e) step aw cpu rfl obs wk,abi,sys.trans sys',rest⟩

private theorem outputWindow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted k e m a) (n : Nat) (hn : n < 6) :
    RAMWindow (addr (dst a+n*8)) 8 := by
  rw [show addr (dst a+n*8) = addr (dst a)+addr (n*8) from BitVec.ofNat_add ..]
  exact ha.2.2.2.2.2.2.offset (by omega)

private theorem progress {m mem mem' : Lantern.Reference.Memory} {a : Args} {n : Nat}
    (h : Filled k m a n mem) (he : Entry k m a) (hn : n < 6)
    (eq : mem' = store64Mem mem (addr (dst a+n*8)) (addr (value k m a n))) :
    Filled k m a (n+1) mem' := by
  subst mem'
  exact h.next he hn
    ⟨value_lt he n,(u64At_store64Mem mem _ _ (he.wordFit hn)).trans (Nat.mod_eq_of_lt (value_lt he n))⟩
    (store64Mem_outside mem _ _ (he.wordFit hn))

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted k e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready k e m a 224 m1 s1)
    (post : Result k m a 0 s1.mem) :
    Runs k e m a m1 s1 [quiet e 224,quiet e 226] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 224 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by cases k <;> decide) (decode224 k m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 226 := advanceAt (s := s1) (i := 224) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 226 (by decide) (by decide) pc2 (by decide)
    returnInst (by cases k <;> decide) (decode226 k m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 224 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 226 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 226] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  refine ⟨final,toNext (e := e) step1 ag2 cpu1 rfl obs1 last,⟨?_,?_⟩,sys1.trans sys2,?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]
    exact ⟨post,init.frame⟩

private theorem finish4 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted k e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready k e m a 228 m1 s1)
    (post : Result k m a 4 s1.mem) :
    Runs k e m a m1 s1 [quiet e 228,quiet e 230] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 2) 10 4
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 4 (by decide)
  have step1 := step16 ag1 bd1 updated 228 (by decide) (by decide) pc1 (by decide)
    (cStatus 4) (by cases k <;> decide) (decode228 k m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 4) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 4)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 4)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 230 := advanceAt (s := s1) (i := 228) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 4 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 230 (by decide) (by decide) pc2 (by decide)
    returnInst (by cases k <;> decide) (decode230 k m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 4), none⟩ : Event) = quiet e 228 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 230 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 230] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  refine ⟨final,toNext (e := e) step1 ag2 cpu1 rfl obs1 last,⟨?_,?_⟩,sys1.trans sys2,?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

  · have hz : final.cpu.reg 10 = 4 := putSelf s1 2 10 4 (by decide)
    rw [hz]
    exact ⟨post,init.frame⟩


private theorem successPath {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted k e m a) (he : Entry k m a) (ok : a.number+1 < 2^64)
    {m12 : SailMachine} {s12 : CPU} (H12 : Ready k e m a 12 m12 s12)
    (input : s12.reg 10 = addr a.list) (num : s12.reg 5 = addr a.number) (same : s12.mem = m) :
    Runs k e m a m12 s12 (successLog k e a) := by
  have args12 : s12.reg 10 = addr a.list := input
  refine putStep ha H12 (readAt 6 10 16) (by decide) (by decide) (by cases k <;> decide)
    (decode12 k m12 H12.board) rfl 6 (by decide) _ _
    (loadField ha H12 6 10 16 (countPtr a) (by rw [args12];exact (BitVec.ofNat_add ..).symm)
      he.countFit (by have := he.listAligned;unfold countPtr;omega) ha.2.2.1
      (fun q h => Or.inl h) a.count (by rw [same,he.countEq])) _ ?_
  intro m16 s16 H16 mem16 val16 keep16
  refine putStep ha H16 (alu 7 6 6 .ADD) (by decide) (by decide) (by cases k <;> decide)
    (decode16 k m16 H16.board) rfl 7 (by decide)
    (s16.reg 6 + s16.reg 6) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m16 s16 H16.agree H16.board 7 6 6
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m20 s20 H20 mem20 val20 keep20
  refine putStep ha H20 (alu 7 7 6 .ADD) (by decide) (by decide) (by cases k <;> decide)
    (decode20 k m20 H20.board) rfl 7 (by decide)
    (s20.reg 7 + s20.reg 6) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m20 s20 H20.agree H20.board 7 7 6
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m24 s24 H24 mem24 val24 keep24
  refine putStep ha H24 (shift 7 7 4 .SLLI) (by decide) (by decide) (by cases k <;> decide)
    (decode24 k m24 H24.board) rfl 7 (by decide)
    (s24.reg 7 <<< 4) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireSll m24 s24 H24.agree H24.board 7 7 4
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m28 s28 H28 mem28 val28 keep28
  refine putStep ha H28 (alu 7 10 7 .ADD) (by decide) (by decide) (by cases k <;> decide)
    (decode28 k m28 H28.board) rfl 7 (by decide)
    (s28.reg 10 + s28.reg 7) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m28 s28 H28.agree H28.board 7 10 7
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m32 s32 H32 mem32 val32 keep32
  have dst32 : s32.reg 7 = addr (base a) := by
    rw [val32,keep28 10 (by decide),keep24 10 (by decide),keep20 10 (by decide),keep16 10 (by decide),
      input,val28,val24,val20,keep20 6 (by decide),val16,base_eq]
  have num32 : s32.reg 5 = addr a.number := by rw [keep32 5 (by decide),keep28 5 (by decide),keep24 5 (by decide),keep20 5 (by decide),keep16 5 (by decide),num]
  have filled32 : Filled k m a 0 s32.mem := initial k a (by rw [mem32,mem28,mem24,mem20,mem16,same];intro;rfl)
  refine storeStep ha H32 5 7 24 (by decide) (by decide) (by cases k <;> decide)
    (decode32 k m32 H32.board)
    (dst a+0*8) (by rw [dst32];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit (by decide : 0 < 6))
    (by have := he.listAligned;unfold dst base;omega) (outputWindow ha 0 (by decide))
    (fun _ hq => offsetWrite (by decide : 0 < 6) hq) (addr a.number) num32 _ ?_
  intro m36 s36 H36 mem36 keep36
  have filled36 := progress filled32 he (by decide) mem36
  have args36 : s36.reg 12 = addr a.validatorIndex := (H36.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList]))
  refine putStep ha H36 (readAt 5 12 0) (by decide) (by decide) (by cases k <;> decide)
    (decode36 k m36 H36.board) rfl 5 (by decide) _ _
    (loadField ha H36 5 12 0 a.validatorIndex (by rw [args36];exact BitVec.add_zero _)
      he.validatorFit he.validatorAligned ha.2.2.2.2.1
      (fun q h => Or.inr (Or.inr (Or.inl h))) (u64At m a.validatorIndex) (filled36.read he he.validatorFit he.validatorApart)) _ ?_
  intro m40 s40 H40 mem40 val40 keep40
  have filled40 : Filled k m a 1 s40.mem := mem40.symm ▸ filled36
  have dst40 : s40.reg 7 = addr (base a) := by rw [keep40 7 (by decide),keep36,dst32]
  refine storeStep ha H40 5 7 32 (by decide) (by decide) (by cases k <;> decide)
    (decode40 k m40 H40.board)
    (dst a+1*8) (by rw [dst40];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit (by decide : 1 < 6))
    (by have := he.listAligned;unfold dst base;omega) (outputWindow ha 1 (by decide))
    (fun _ hq => offsetWrite (by decide : 1 < 6) hq) (addr (u64At m a.validatorIndex)) val40 _ ?_
  intro m44 s44 H44 mem44 keep44
  have filled44 := progress filled40 he (by decide) mem44
  have dst44 : s44.reg 7 = addr (base a) := by rw [keep44,dst40]
  refine storeStep ha H44 0 7 56 (by decide) (by decide) (by cases k <;> decide)
    (decode44 k m44 H44.board)
    (dst a+4*8) (by rw [dst44];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit (by decide : 4 < 6))
    (by have := he.listAligned;unfold dst base;omega) (outputWindow ha 4 (by decide))
    (fun _ hq => offsetWrite (by decide : 4 < 6) hq) 0 rfl _ ?_
  intro m48 s48 H48 mem48 keep48
  have copy48 : Copying k m a 0 s48.mem := by rw [mem48];exact beginCopy he filled44
  have dst48 : s48.reg 7 = addr (base a) := by rw [keep48,dst44]
  have cnt48 : s48.reg 6 = addr a.count := by rw [keep48 6,keep44 6,keep40 6 (by decide),keep36 6,keep32 6 (by decide),keep28 6 (by decide),keep24 6 (by decide),keep20 6 (by decide),val16]
  have input48 : s48.reg 10 = addr a.list := by rw [keep48 10,keep44 10,keep40 10 (by decide),keep36 10,keep32 10 (by decide),keep28 10 (by decide),keep24 10 (by decide),keep20 10 (by decide),keep16 10 (by decide),input]
  refine byteStep ha he 0 48 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+0)) 40
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode48 k) (decode52 k) H48 dst48 cnt48 input48 copy48 _ ?_
  intro m56 s56 H56 dst56 cnt56 input56 copy56
  refine byteStep ha he 1 56 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+1)) 41
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode56 k) (decode60 k) H56 dst56 cnt56 input56 copy56 _ ?_
  intro m64 s64 H64 dst64 cnt64 input64 copy64
  refine byteStep ha he 2 64 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+2)) 42
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode64 k) (decode68 k) H64 dst64 cnt64 input64 copy64 _ ?_
  intro m72 s72 H72 dst72 cnt72 input72 copy72
  refine byteStep ha he 3 72 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+3)) 43
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode72 k) (decode76 k) H72 dst72 cnt72 input72 copy72 _ ?_
  intro m80 s80 H80 dst80 cnt80 input80 copy80
  refine byteStep ha he 4 80 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+4)) 44
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode80 k) (decode84 k) H80 dst80 cnt80 input80 copy80 _ ?_
  intro m88 s88 H88 dst88 cnt88 input88 copy88
  refine byteStep ha he 5 88 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+5)) 45
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode88 k) (decode92 k) H88 dst88 cnt88 input88 copy88 _ ?_
  intro m96 s96 H96 dst96 cnt96 input96 copy96
  refine byteStep ha he 6 96 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+6)) 46
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode96 k) (decode100 k) H96 dst96 cnt96 input96 copy96 _ ?_
  intro m104 s104 H104 dst104 cnt104 input104 copy104
  refine byteStep ha he 7 104 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+7)) 47
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode104 k) (decode108 k) H104 dst104 cnt104 input104 copy104 _ ?_
  intro m112 s112 H112 dst112 cnt112 input112 copy112
  refine byteStep ha he 8 112 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+8)) 48
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode112 k) (decode116 k) H112 dst112 cnt112 input112 copy112 _ ?_
  intro m120 s120 H120 dst120 cnt120 input120 copy120
  refine byteStep ha he 9 120 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+9)) 49
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode120 k) (decode124 k) H120 dst120 cnt120 input120 copy120 _ ?_
  intro m128 s128 H128 dst128 cnt128 input128 copy128
  refine byteStep ha he 10 128 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+10)) 50
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode128 k) (decode132 k) H128 dst128 cnt128 input128 copy128 _ ?_
  intro m136 s136 H136 dst136 cnt136 input136 copy136
  refine byteStep ha he 11 136 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+11)) 51
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode136 k) (decode140 k) H136 dst136 cnt136 input136 copy136 _ ?_
  intro m144 s144 H144 dst144 cnt144 input144 copy144
  refine byteStep ha he 12 144 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+12)) 52
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode144 k) (decode148 k) H144 dst144 cnt144 input144 copy144 _ ?_
  intro m152 s152 H152 dst152 cnt152 input152 copy152
  refine byteStep ha he 13 152 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+13)) 53
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode152 k) (decode156 k) H152 dst152 cnt152 input152 copy152 _ ?_
  intro m160 s160 H160 dst160 cnt160 input160 copy160
  refine byteStep ha he 14 160 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+14)) 54
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode160 k) (decode164 k) H160 dst160 cnt160 input160 copy160 _ ?_
  intro m168 s168 H168 dst168 cnt168 input168 copy168
  refine byteStep ha he 15 168 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+15)) 55
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode168 k) (decode172 k) H168 dst168 cnt168 input168 copy168 _ ?_
  intro m176 s176 H176 dst176 cnt176 input176 copy176
  refine byteStep ha he 16 176 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+16)) 56
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode176 k) (decode180 k) H176 dst176 cnt176 input176 copy176 _ ?_
  intro m184 s184 H184 dst184 cnt184 input184 copy184
  refine byteStep ha he 17 184 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+17)) 57
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode184 k) (decode188 k) H184 dst184 cnt184 input184 copy184 _ ?_
  intro m192 s192 H192 dst192 cnt192 input192 copy192
  refine byteStep ha he 18 192 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+18)) 58
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode192 k) (decode196 k) H192 dst192 cnt192 input192 copy192 _ ?_
  intro m200 s200 H200 dst200 cnt200 input200 copy200
  refine byteStep ha he 19 200 (by decide) (by decide) (by decide) (BitVec.ofNat 12 (k.skip+19)) 59
    (by cases k <;> rfl) rfl (by cases k <;> decide) (by cases k <;> decide)
    (decode200 k) (decode204 k) H200 dst200 cnt200 input200 copy200 _ ?_
  intro m208 s208 H208 dst208 cnt208 input208 copy208
  have filled208 := copy208.done he
  have args208 : s208.reg 14 = addr a.amount := (H208.saved 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 4 (by simp [argsList]))
  refine putStep ha H208 (readAt 5 14 0) (by decide) (by decide) (by cases k <;> decide)
    (decode208 k m208 H208.board) rfl 5 (by decide) _ _
    (loadField ha H208 5 14 0 a.amount (by rw [args208];exact BitVec.add_zero _)
      he.amountFit he.amountAligned ha.2.2.2.2.2.1
      (fun q h => Or.inr (Or.inr (Or.inr (Or.inr h)))) (u64At m a.amount) (filled208.read he he.amountFit he.amountApart)) _ ?_
  intro m212 s212 H212 mem212 val212 keep212
  have filled212 : Filled k m a 5 s212.mem := mem212.symm ▸ filled208
  have dst212 : s212.reg 7 = addr (base a) := by rw [keep212 7 (by decide),dst208]
  refine storeStep ha H212 5 7 64 (by decide) (by decide) (by cases k <;> decide)
    (decode212 k m212 H212.board)
    (dst a+5*8) (by rw [dst212];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit (by decide : 5 < 6))
    (by have := he.listAligned;unfold dst base;omega) (outputWindow ha 5 (by decide))
    (fun _ hq => offsetWrite (by decide : 5 < 6) hq) (addr (u64At m a.amount)) val212 _ ?_
  intro m216 s216 H216 mem216 keep216
  have filled216 := progress filled212 he (by decide) mem216
  refine putStep ha H216 (addi 6 6 1) (by decide) (by decide) (by cases k <;> decide)
    (decode216 k m216 H216.board) rfl 6 (by decide)
    (s216.reg 6 + 1) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m216 s216 H216.agree H216.board 6 6 1
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m220 s220 H220 mem220 val220 keep220
  have filled220 : Filled k m a 6 s220.mem := mem220.symm ▸ filled216
  have input220 : s220.reg 10 = addr a.list := by rw [keep220 10 (by decide),keep216,keep212 10 (by decide),input208]
  have cnt220 : s220.reg 6 = addr (a.count+1) := by
    rw [val220,keep216,keep212 6 (by decide),cnt208]
    exact (BitVec.ofNat_add ..).symm
  refine storeStep ha H220 6 10 16 (by decide) (by decide) (by cases k <;> decide)
    (decode220 k m220 H220.board) (countPtr a) (by rw [input220];exact (BitVec.ofNat_add ..).symm)
    he.countFit (by have := he.listAligned;unfold countPtr;omega) ha.2.2.1
    (fun _ hq => Or.inl hq) (addr (a.count+1)) cnt220 _ ?_
  intro m224 s224 H224 mem224 _
  apply finish0 ha H224
  rw [mem224]
  exact (filled220.finish he ok
    ⟨he.countLt,(u64At_store64Mem s220.mem _ (addr (a.count+1)) he.countFit).trans (Nat.mod_eq_of_lt he.countLt)⟩
    (store64Mem_outside s220.mem _ _ he.countFit)).1

theorem replay (k : Source) (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted k e m a) (he : Entry k m a) : Nonempty (Replay k e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed k e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.list := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready k e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs k e m a m0 s0 (footprint k e m a) := by
    have args0 : s0.reg 11 = addr a.index := (H0.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))
    refine putStep ha H0 (readAt 5 11 0) (by decide) (by decide) (by cases k <;> decide)
      (decode0 k m0 H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 11 0 a.index (by rw [args0];exact BitVec.add_zero _)
        he.indexFit he.indexAligned ha.2.2.2.1
        (fun q h => Or.inr (Or.inl h)) a.number (by rw [mem0,he.indexEq])) _ ?_
    intro m4 s4 H4 mem4 val4 keep4
    refine putStep ha H4 (addi 6 5 1) (by decide) (by decide) (by cases k <;> decide)
      (decode4 k m4 H4.board) rfl 6 (by decide)
      (s4.reg 5 + 1) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m4 s4 H4.agree H4.board 6 5 1
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m8 s8 H8 mem8 val8 keep8
    refine branchEq ha H8 6 0 220 228 (by decide) (by decide) (by decide)
      (by cases k <;> decide) (decode8 k m8 H8.board) rfl _ ?_
    intro m12 s12 H12 mem12 keep12
    have num : s8.reg 6 = addr (a.number+1) := by
      rw [val8,val4]
      exact (BitVec.ofNat_add ..).symm
    have same : s12.mem = m := mem12.trans (mem8.trans (mem4.trans mem0))
    rw [num,show s8.reg 0 = (0 : Addr) from rfl] at H12
    have bound := he.numberLt
    by_cases ok : a.number+1 < 2^64
    · have ne : addr (a.number+1) ≠ 0 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok,show (0 : Addr).toNat = 0 from rfl] at this
        omega
      rw [ite_eq_right ne] at H12
      rw [ite_eq_left ok]
      exact successPath ha he ok H12 (by rw [keep12,keep8 10 (by decide),keep4 10 (by decide),input])
        (by rw [keep12,keep8 5 (by decide),val4]) same
    · have eq : addr (a.number+1) = 0 := by rw [show a.number+1 = 2^64 by omega];decide
      rw [ite_eq_left eq] at H12
      rw [ite_eq_right ok]
      apply finish4 ha H12
      rw [same]
      exact overflow he ok
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.WithdrawalAppend
