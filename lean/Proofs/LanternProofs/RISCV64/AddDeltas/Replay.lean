import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.AddDeltas.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.AddDeltas

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddDeltas
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSll)
open lantern_store_size (alu retireAdd accesses)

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



def after (e : Env) (a : Args) (write : Bool) (i : Nat) (tail : List Event) :=
  let rest := quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: tail
  quiet e 36 :: (if write then wr e 40 (cell a.dst i) :: rest else rest)

def scan (e : Env) (a : Args) (write : Bool) (tail : List Event) : Nat → Nat → List Event
  | _, 0 => tail
  | i, n+1 => quiet e 16 :: rd e 20 (cell a.dst i) :: rd e 24 (cell a.src i) :: quiet e 28 :: quiet e 32 ::
      after e a write i (scan e a write tail (i+1) n)

def startLog (e : Env) (a : Args) (tail : List Event) :=
  rd e 4 a.query :: quiet e 8 :: quiet e 12 :: tail

def failLog (e : Env) (a : Args) (i : Nat) :=
  quiet e 16 :: rd e 20 (cell a.dst i) :: rd e 24 (cell a.src i) :: quiet e 28 :: quiet e 32 ::
    [quiet e 76,quiet e 78]

def successLog (e : Env) :=
  [quiet e 16,quiet e 60,quiet e 72,quiet e 74]

def suffixLog (e : Env) (a : Args) (i : Nat) :=
  if i = a.count then
    quiet e 16 :: quiet e 60 :: quiet e 64 :: quiet e 68 :: startLog e a (scan e a true (successLog e) 0 a.count)
  else failLog e a i

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: startLog e a (scan e a false (suffixLog e a (stop m a)) 0 (stop m a))

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : spec.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬spec.writable m a q → final.cpu.mem q = m q

private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬spec.writable m a p → mem p = e.cpu.mem p) : Placed e.canRead e.base mem := by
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 30 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 31 := by decide

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  frame : ∀ p, ¬Within a.dst a.extent p → s.mem p = m p
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 28 → r ≠ 29 → r ≠ 30 → r ≠ 31 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e m a i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ spec.result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬spec.writable m a q → f.cpu.mem q = m q)

private theorem Ready.code {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e m a i u s) (ha : admitted e m a) :
    Placed e.canRead e.base s.mem := by
  apply keepCode ha (ha.1.placed ▸ ha.2.1.placed)
  intro q hq
  exact (h.frame q hq).trans (ha.2.1.memory q).symm

private theorem Ready.update {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat} {u u' : SailMachine} {s : CPU} (h : Ready e m a j u s)
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 28 ∨ r = 29 ∨ r = 30 ∨ r = 31 )
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e m a (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.frame,?_,ag,bd⟩
  intro k x y z t l o b
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z t l o b)

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 80) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29 ∨ rd = 30 ∨ rd = 31 )
    (v : Addr) (data : List DataAccess)
    (exec : ∃ w, (retireScalar 4 ins).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w (cpuPut (cpuAdvance s 4) rd v) ∧ SystemRegistersAgree u w ∧
      cpuStep s ins = cpuPut (cpuAdvance s 4) rd v ∧ accesses s ins = data)
    (log : List Event)
    (next : ∀ w t, Ready e m a (i+4) w t → t.mem = s.mem → t.reg rd = v →
      (∀ k, k ≠ rd → t.reg k = s.reg k) → Runs e m a w t log) :
    Runs e m a u s (⟨pcAt e i,e.cpu.reg 2,data,none⟩ :: log) := by
  have code : Placed e.canRead e.base s.mem := h.code ha
  obtain ⟨w,rt,bd,ag,sys,cpu,acc⟩ := exec
  have step := step32 h.agree h.board code i align room h.pc ins wide decode rt
  let t := cpuPut (cpuAdvance s 4) rd v
  have obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ⟨pcAt e i,e.cpu.reg 2,data,none⟩ := by
    rw [h.pc,h.sp,acc]
  have ready : Ready e m a (i+4) w t := h.update rd v (by rcases dst with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) ag bd
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t ready (by unfold t;rw [cpuPut_mem];rfl) (putSelf s 4 rd v hn) (fun k => putOther s 4 rd k v)
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩


private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (r base : Reg) (imm : BitVec 12) (p : Nat)
    (ptr : s.reg base + imm.signExtend 64 = addr p) (fit : Fits p 8)
    (aligned : p % 8 = 0) (ram : RAMWindow (addr p) 8)
    (perm : ∀ q, Within p 8 q → Readable a q) (v : Nat) (val : u64At s.mem p = v) :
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
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 80) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (br r y delta .BEQ))
    (pc : addr i + delta.signExtend 64 = addr j)
    (log : List Event)
    (next : ∀ v t, Ready e m a (if s.reg r = s.reg y then j else i+4) v t →
      t.mem = s.mem → (∀ k, t.reg k = s.reg k) → Runs e m a v t log) :
    Runs e m a u s (quiet e i :: log) := by
  have code : Placed e.canRead e.base s.mem := h.code ha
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
  have ready : Ready e m a (if s.reg r = s.reg y then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.frame,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq]) (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩


private theorem branchNe {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 80) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (br r y delta .BNE))
    (pc : addr i + delta.signExtend 64 = addr j)
    (log : List Event)
    (next : ∀ v t, Ready e m a (if s.reg r ≠ s.reg y then j else i+4) v t →
      t.mem = s.mem → (∀ k, t.reg k = s.reg k) → Runs e m a v t log) :
    Runs e m a u s (quiet e i :: log) := by
  have code : Placed e.canRead e.base s.mem := h.code ha
  have evenPc : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcAt,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := lantern_store_size.retireBne u s h.agree h.board r y delta even evenPc
  have step := step32 h.agree h.board code i align room h.pc (br r y delta .BNE) wide decode rt
  let t := cpuStep s (br r y delta .BNE)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r y delta .BNE),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if s.reg r ≠ s.reg y then j else i+4)} := by
    change (if decide (s.reg r ≠ s.reg y) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [decide_eq_true_eq]
    by_cases z : s.reg r ≠ s.reg y
    · rw [ite_eq_left z,ite_eq_left z,dest]
    · rw [ite_eq_right z,ite_eq_right z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
  have ready : Ready e m a (if s.reg r ≠ s.reg y then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.frame,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq]) (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩


private theorem storeStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 80) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (publish r b imm))
    (p : Nat) (ptr : s.reg b + imm.signExtend 64 = addr p) (fit : Fits p 8)
    (aligned : p % 8 = 0) (ram : RAMWindow (addr p) 8)
    (perm : ∀ q, Within p 8 q → Within a.dst a.extent q) (v : Addr) (val : s.reg r = v)
    (log : List Event)
    (next : ∀ w t, Ready e m a (i+4) w t → t.mem = store64Mem s.mem (addr p) v →
      (∀ j, t.reg j = s.reg j) → Runs e m a w t log) :
    Runs e m a u s (wr e i p :: log) := by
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
  have H : Ready e m a (i+4) w t := by
    refine ⟨advanceAt (s := s) h.pc 4,?_,h.saved,aw,bw⟩
    intro q hq
    exact (store64Mem_outside s.mem p v fit q (fun hw => hq (perm _ hw))).trans (h.frame q hq)
  have obs : (⟨s.pc,s.reg 2,accesses s (publish r b imm),none⟩ : Event) = wr e i p :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t H rfl (fun _ => rfl)
  exact ⟨f,toNext (e := e) step aw cpu rfl obs wk,abi,sys.trans sys',rest⟩

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]


private theorem branchLt {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 80) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (br r y delta .BLTU))
    (pc : addr i + delta.signExtend 64 = addr j)
    (log : List Event)
    (next : ∀ v t, Ready e m a (if (s.reg r).toNat < (s.reg y).toNat then j else i+4) v t →
      t.mem = s.mem → (∀ k, t.reg k = s.reg k) → Runs e m a v t log) :
    Runs e m a u s (quiet e i :: log) := by
  have code : Placed e.canRead e.base s.mem := h.code ha
  have low : Sail.BitVec.access (s.pc + delta.signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [h.pc,pcAt,BitVec.toNat_add,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := lantern_store_size.retireBltu u s h.agree h.board r y delta low
  have step := step32 h.agree h.board code i align room h.pc (br r y delta .BLTU) wide decode rt
  let t := cpuStep s (br r y delta .BLTU)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r y delta .BLTU),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if (s.reg r).toNat < (s.reg y).toNat then j else i+4)} := by
    change (if decide ((s.reg r).toNat < (s.reg y).toNat) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [decide_eq_true_eq]
    by_cases z : (s.reg r).toNat < (s.reg y).toNat
    · rw [ite_eq_left z,ite_eq_left z,dest]
    · rw [ite_eq_right z,ite_eq_right z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
  have ready : Ready e m a (if (s.reg r).toNat < (s.reg y).toNat then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.frame,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq]) (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩


private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 72 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 72,quiet e 74] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 72 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decodeStatus m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 74 := advanceAt (s := s1) (i := 72) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 74 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet74 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 72 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 74 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 74] := by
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
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 76 m1 s1)
    (post : result m a 4 s1.mem) :
    Runs e m a m1 s1 [quiet e 76,quiet e 78] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 2) 10 4
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 4 (by decide)
  have step1 := step16 ag1 bd1 updated 76 (by decide) (by decide) pc1 (by decide)
    (cStatus 4) (by decide) (decodeFail m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 4) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 4)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 4)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 78 := advanceAt (s := s1) (i := 76) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 4 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 78 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet78 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 4), none⟩ : Event) = quiet e 76 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 78 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 78] := by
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



private theorem stored {s t : CPU} {p v : Nat} (fit : Fits p 8) (lt : v < 2^64)
    (eq : t.mem = store64Mem s.mem (addr p) (addr v)) :
    Lantern.Reference.AddDeltas.Store s.mem t.mem p v := by
  rw [eq]
  exact ⟨⟨lt,(u64At_store64Mem _ _ _ fit).trans (Nat.mod_eq_of_lt lt)⟩,store64Mem_outside _ _ _ fit⟩



variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i n : Nat}

private theorem cellRam {base extent : Nat} (h : RAMWindow (addr base) extent)
    (fit : 24+a.count*8 ≤ extent) (lt : i < a.count) : RAMWindow (addr (cell base i)) 8 := by
  rw [show addr (cell base i) = addr base + addr (24 + i * 8) from by
        rw [cell,Nat.add_assoc];exact BitVec.ofNat_add ..]
  exact h.offset (by omega)

private def flag (w : Bool) : Addr := if w then 1 else 0

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (w : Bool)
    (i : Nat) (tail : List Event) :=
  ∀ u s, Ready e m a 16 u s → Prefix m a (if w then i else 0) s.mem →
    s.reg 5 = addr (cell a.dst i) → s.reg 6 = addr (cell a.src i) →
    s.reg 7 = addr (a.count - i) → s.reg 30 = flag w → Runs e m a u s tail

private def Updated (e : Env) (m : Lantern.Reference.Memory) (a : Args) (w : Bool)
    (i : Nat) (tail : List Event) :=
  ∀ u s, Ready e m a 44 u s → Prefix m a (if w then i+1 else 0) s.mem →
    s.reg 5 = addr (cell a.dst i) → s.reg 6 = addr (cell a.src i) →
    s.reg 7 = addr (a.count - i) → s.reg 30 = flag w → Runs e m a u s tail


variable {w : Bool} {tail : List Event}

private theorem advance (ha : admitted e m a) (lt : i < a.count)
    (next : Chain e m a w (i+1) tail) :
    Updated e m a w i (quiet e 44 :: quiet e 48 :: quiet e 52 :: quiet e 56 :: tail) := by
  intro m44 s44 H44 pre dst src cnt mode
  refine putStep ha H44 (addi 5 5 8) (by decide) (by decide) (by decide)
    (decode44 m44 H44.board) rfl 5 (by decide) (s44.reg 5 + 8) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m44 s44 H44.agree H44.board 5 5 8
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m48 s48 H48 mem48 val48 keep48
  refine putStep ha H48 (addi 6 6 8) (by decide) (by decide) (by decide)
    (decode48 m48 H48.board) rfl 6 (by decide) (s48.reg 6 + 8) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m48 s48 H48.agree H48.board 6 6 8
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m52 s52 H52 mem52 val52 keep52
  refine putStep ha H52 (addi 7 7 (-1)) (by decide) (by decide) (by decide)
    (decode52 m52 H52.board) rfl 7 (by decide) (s52.reg 7 + (-1)) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m52 s52 H52.agree H52.board 7 7 (-1)
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m56 s56 H56 mem56 val56 keep56
  refine branchEq ha H56 0 0 (-40) 16 (by decide) (by decide) (by decide)
    (by decide) (decode56 m56 H56.board) (by decide) _ ?_
  intro m60 s60 H60 mem60 keep60
  rw [ite_eq_left rfl] at H60
  exact next m60 s60 H60 (by rw [mem60,mem56,mem52,mem48];exact pre)
    (by rw [keep60,keep56 _ (by decide),keep52 _ (by decide),val48,dst,nextCell])
    (by rw [keep60,keep56 _ (by decide),val52,keep48 _ (by decide),src,nextCell])
    (by rw [keep60,val56,keep52 _ (by decide),keep48 _ (by decide),cnt,← pred lt];bv_omega)
    (by rw [keep60,keep56 _ (by decide),keep52 _ (by decide),keep48 _ (by decide),mode])

private theorem commit (ha : admitted e m a) (he : Entry m a) (lt : i < stop m a)
    (next : Chain e m a w (i+1) tail)
    {m36 : SailMachine} {s36 : CPU} (H36 : Ready e m a 36 m36 s36)
    (pre : Prefix m a (if w then i else 0) s36.mem)
    (dst : s36.reg 5 = addr (cell a.dst i)) (src : s36.reg 6 = addr (cell a.src i))
    (cnt : s36.reg 7 = addr (a.count - i)) (mode : s36.reg 30 = flag w)
    (sum : s36.reg 29 = addr (total m a i)) :
    Runs e m a m36 s36 (after e a w i tail) := by
  have low := Nat.lt_of_lt_of_le lt (bound m a)
  unfold after
  dsimp only
  refine branchEq ha H36 30 0 8 44 (by decide) (by decide) (by decide)
    (by decide) (decode36 m36 H36.board) (by decide) _ ?_
  intro m40 s40 H40 mem40 keep40
  have zero : s36.reg 0 = 0 := rfl
  cases w with
  | false =>
    rw [ite_eq_left (mode.trans zero.symm)] at H40
    exact advance ha low next m40 s40 H40 (by rw [mem40];exact pre)
      ((keep40 _).trans dst) ((keep40 _).trans src) ((keep40 _).trans cnt) ((keep40 _).trans mode)
  | true =>
    rw [ite_eq_right (by rw [mode,zero];decide)] at H40
    refine storeStep ha H40 29 5 0 (by decide) (by decide) (by decide) (decode40 m40 H40.board)
      _ (by rw [keep40,dst];exact BitVec.add_zero _) (he.dstFit low)
      (by have := he.dstAligned;unfold cell;omega) (cellRam ha.2.2.1 he.dstRoom low)
      (he.dst low) _ ((keep40 _).trans sum) _ ?_
    intro m44 s44 H44 mem44 keep44
    have st := stored (s := s40) (t := s44) (he.dstFit low) (success m a lt) mem44
    rw [mem40] at st
    exact advance ha low next m44 s44 H44 (Prefix.next pre he low st)
      (by rw [keep44,keep40,dst])
      (by rw [keep44,keep40,src])
      (by rw [keep44,keep40,cnt])
      (by rw [keep44,keep40,mode])

private theorem inspect (ha : admitted e m a) (he : Entry m a) (lt : i < a.count)
    (next : ∀ u s, Ready e m a (if 2^64 ≤ total m a i then 76 else 36) u s →
      Prefix m a (if w then i else 0) s.mem →
      s.reg 5 = addr (cell a.dst i) → s.reg 6 = addr (cell a.src i) →
      s.reg 7 = addr (a.count - i) → s.reg 30 = flag w → s.reg 29 = addr (total m a i) →
      Runs e m a u s tail) :
    Chain e m a w i (quiet e 16 :: rd e 20 (cell a.dst i) :: rd e 24 (cell a.src i) ::
      quiet e 28 :: quiet e 32 :: tail) := by
  intro m16 s16 H16 pre dst src cnt mode
  obtain ⟨l,r⟩ := pre.access he lt (by split <;> omega)
  refine branchEq ha H16 7 0 44 60 (by decide) (by decide) (by decide)
    (by decide) (decode16 m16 H16.board) (by decide) _ ?_
  intro m20 s20 H20 mem20 keep20
  have zero : s16.reg 0 = 0 := rfl
  have ne : s16.reg 7 ≠ s16.reg 0 := by rw [cnt,zero,ne_eq,he.remaining (Nat.le_of_lt lt)];omega
  rw [ite_eq_right ne] at H20
  refine putStep ha H20 (readAt 28 5 0) (by decide) (by decide) (by decide)
    (decode20 m20 H20.board) rfl 28 (by decide) _ _
    (loadField ha H20 28 5 0 (cell a.dst i) (by rw [keep20,dst];exact BitVec.add_zero _)
      (he.dstFit lt) (by have := he.dstAligned;unfold cell;omega) (cellRam ha.2.2.1 he.dstRoom lt)
      (fun q hw => .inl (he.dst lt q hw)) (left m a i) (by rw [mem20];exact l)) _ ?_
  intro m24 s24 H24 mem24 val24 keep24
  refine putStep ha H24 (readAt 29 6 0) (by decide) (by decide) (by decide)
    (decode24 m24 H24.board) rfl 29 (by decide) _ _
    (loadField ha H24 29 6 0 (cell a.src i)
      (by rw [keep24 _ (by decide),keep20,src];exact BitVec.add_zero _)
      (he.srcFit lt) (by have := he.srcAligned;unfold cell;omega) (cellRam ha.2.2.2.1 he.srcRoom lt)
      (fun q hw => .inr (.inl (he.src lt q hw))) (right m a i) (by rw [mem24,mem20];exact r)) _ ?_
  intro m28 s28 H28 mem28 val28 keep28
  refine putStep ha H28 (alu 29 28 29 .ADD) (by decide) (by decide) (by decide)
    (decode28 m28 H28.board) rfl 29 (by decide) (s28.reg 28 + s28.reg 29) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m28 s28 H28.agree H28.board 29 28 29
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m32 s32 H32 mem32 val32 keep32
  refine branchLt ha H32 29 28 44 76 (by decide) (by decide) (by decide)
    (by decide) (decode32 m32 H32.board) (by decide) _ ?_
  intro m36 s36 H36 mem36 keep36
  have v : s32.reg 29 = addr (total m a i) := by
    rw [val32,keep28 _ (by decide),val24,val28,addrTotal]
  have p : s32.reg 28 = addr (left m a i) := by rw [keep32 _ (by decide),keep28 _ (by decide),val24]
  simp only [v,p,carry] at H36
  exact next m36 s36 H36 (by rw [mem36,mem32,mem28,mem24,mem20];exact pre)
    (by rw [keep36,keep32 _ (by decide),keep28 _ (by decide),keep24 _ (by decide),keep20,dst])
    (by rw [keep36,keep32 _ (by decide),keep28 _ (by decide),keep24 _ (by decide),keep20,src])
    (by rw [keep36,keep32 _ (by decide),keep28 _ (by decide),keep24 _ (by decide),keep20,cnt])
    (by rw [keep36,keep32 _ (by decide),keep28 _ (by decide),keep24 _ (by decide),keep20,mode])
    ((keep36 _).trans v)

private theorem loop (ha : admitted e m a) (he : Entry m a) (n i : Nat) (le : i+n ≤ stop m a)
    (next : Chain e m a w (i+n) tail) : Chain e m a w i (scan e a w tail i n) := by
  induction n generalizing i with
  | zero => rw [scan];exact next
  | succ n ih =>
    have lt : i < stop m a := by omega
    rw [scan]
    refine inspect ha he (Nat.lt_of_lt_of_le lt (bound m a)) ?_
    intro u s H pre dst src cnt mode sum
    rw [ite_eq_right (Nat.not_le.mpr (success m a lt))] at H
    rw [show i+(n+1) = i+1+n by omega] at next
    exact commit ha he lt (ih (i+1) (by omega) next) H pre dst src cnt mode sum


private theorem start (ha : admitted e m a) (he : Entry m a)
    (next : Chain e m a w 0 tail)
    {m4 : SailMachine} {s4 : CPU} (H4 : Ready e m a 4 m4 s4) (mem : s4.mem = m)
    (mode : s4.reg 30 = flag w) : Runs e m a m4 s4 (startLog e a tail) := by
  unfold startLog
  have dst : s4.reg 10 = addr a.dst :=
    (H4.saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 0 (by simp [argsList]))
  have src : s4.reg 11 = addr a.src :=
    (H4.saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))
  have query : s4.reg 12 = addr a.query :=
    (H4.saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList]))
  refine putStep ha H4 (readAt 7 12 0) (by decide) (by decide) (by decide)
    (decode4 m4 H4.board) rfl 7 (by decide) _ _
    (loadField ha H4 7 12 0 a.query (by rw [query];exact BitVec.add_zero _)
      he.queryFit he.queryAligned ha.2.2.2.2 (fun _ hw => .inr (.inr hw)) a.count
      (by rw [mem,he.countEq])) _ ?_
  intro m8 s8 H8 mem8 val8 keep8
  refine putStep ha H8 (addi 5 10 24) (by decide) (by decide) (by decide)
    (decode8 m8 H8.board) rfl 5 (by decide) (s8.reg 10 + 24) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m8 s8 H8.agree H8.board 5 10 24
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m12 s12 H12 mem12 val12 keep12
  refine putStep ha H12 (addi 6 11 24) (by decide) (by decide) (by decide)
    (decode12 m12 H12.board) rfl 6 (by decide) (s12.reg 11 + 24) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m12 s12 H12.agree H12.board 6 11 24
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m16 s16 H16 mem16 val16 keep16
  exact next m16 s16 H16 (by rw [mem16,mem12,mem8,mem];simp only [ite_self];exact empty (fun _ => rfl))
    (by rw [keep16 _ (by decide),val12,keep8 _ (by decide),dst];exact (BitVec.ofNat_add ..).symm)
    (by rw [val16,keep12 _ (by decide),keep8 _ (by decide),src];exact (BitVec.ofNat_add ..).symm)
    (by rw [keep16 _ (by decide),keep12 _ (by decide),val8,Nat.sub_zero])
    (by rw [keep16 _ (by decide),keep12 _ (by decide),keep8 _ (by decide),mode])

private theorem finish (ha : admitted e m a) (ok : stop m a = a.count) :
    Chain e m a true a.count (successLog e) := by
  intro m16 s16 H16 pre dst src cnt mode
  unfold successLog
  refine branchEq ha H16 7 0 44 60 (by decide) (by decide) (by decide)
    (by decide) (decode16 m16 H16.board) (by decide) _ ?_
  intro m60 s60 H60 mem60 keep60
  have eq : s16.reg 7 = s16.reg 0 := by rw [cnt,Nat.sub_self];rfl
  rw [ite_eq_left eq] at H60
  refine branchNe ha H60 30 0 12 72 (by decide) (by decide) (by decide)
    (by decide) (decode60 m60 H60.board) (by decide) _ ?_
  intro m72 s72 H72 mem72 keep72
  have ne : s60.reg 30 ≠ s60.reg 0 := by
    rw [keep60,mode,show s60.reg 0 = 0 from rfl]
    decide
  rw [ite_eq_left ne] at H72
  apply finish0 ha H72
  rw [mem72,mem60]
  exact Prefix.done pre ok

private theorem suffix (ha : admitted e m a) (he : Entry m a) :
    Chain e m a false (stop m a) (suffixLog e a (stop m a)) := by
  unfold suffixLog
  by_cases ok : stop m a = a.count
  · rw [ite_eq_left ok,ok]
    intro m16 s16 H16 pre dst src cnt mode
    refine branchEq ha H16 7 0 44 60 (by decide) (by decide) (by decide)
      (by decide) (decode16 m16 H16.board) (by decide) _ ?_
    intro m60 s60 H60 mem60 keep60
    have eq : s16.reg 7 = s16.reg 0 := by rw [cnt,Nat.sub_self];rfl
    rw [ite_eq_left eq] at H60
    refine branchNe ha H60 30 0 12 72 (by decide) (by decide) (by decide)
      (by decide) (decode60 m60 H60.board) (by decide) _ ?_
    intro m64 s64 H64 mem64 keep64
    have eq : s60.reg 30 = s60.reg 0 := by rw [keep60,mode];rfl
    rw [ite_eq_right (fun h => h eq)] at H64
    refine putStep ha H64 (addi 30 0 1) (by decide) (by decide) (by decide)
      (decode64 m64 H64.board) rfl 30 (by decide) (s64.reg 0 + 1) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m64 s64 H64.agree H64.board 30 0 1
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m68 s68 H68 mem68 val68 keep68
    refine branchEq ha H68 0 0 (-64) 4 (by decide) (by decide) (by decide)
      (by decide) (decode68 m68 H68.board) (by decide) _ ?_
    intro m72 s72 H72 mem72 keep72
    rw [ite_eq_left rfl] at H72
    have next : Chain e m a true 0 (scan e a true (successLog e) 0 a.count) :=
      loop ha he _ _ (by omega) (by rw [Nat.zero_add];exact finish ha ok)
    exact start ha he next H72
      (by rw [mem72,mem68,mem64,mem60];exact funext (Prefix.same pre))
      (by rw [keep72,val68];rfl)
  have := bound m a
  have lt : stop m a < a.count := by omega
  rw [ite_eq_right ok,failLog]
  refine inspect ha he lt ?_
  intro u s H pre _ _ _ _ _
  rw [ite_eq_left (overflow m a lt)] at H
  exact finish4 ha H (failResult lt (Prefix.same pre))

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by
    unfold footprint
    refine putStep ha H0 (addi 30 0 0) (by decide) (by decide) (by decide)
      (decode0 m0 H0.board) rfl 30 (by decide) (s0.reg 0 + 0) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m0 s0 H0.agree H0.board 30 0 0
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m4 s4 H4 mem4 val4 keep4
    have next : Chain e m a false 0 (scan e a false (suffixLog e a (stop m a)) 0 (stop m a)) :=
      loop ha he _ _ (by omega) (by rw [Nat.zero_add];exact suffix ha he)
    exact start ha he next H4 (mem4.trans mem0) (by rw [val4];rfl)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.AddDeltas
end
