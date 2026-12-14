import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.NodeP2pLeft.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeP2pLeft

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeP2pLeft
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



def carry (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 52 :: (if (progress m a i).first = a.bytes then quiet e 56 :: tail else tail)

def picked (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 40 :: (if (progress m a i).skip = 0 then
    carry e m a i (rd e 60 (atIndex m a i+16) :: quiet e 64 :: tail)
    else quiet e 44 :: quiet e 48 :: tail)

def classify (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 24 :: rd e 28 (atIndex m a i+8) :: quiet e 32 :: quiet e 36 ::
    (if kind m a i = 8 then picked e m a i tail else tail)

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => [quiet e 20,wr e 80 a.out,wr e 84 (a.out+8),quiet e 88,quiet e 90]
  | i, n+1 => quiet e 20 :: classify e m a i (rd e 68 (atIndex m a i+0) :: quiet e 72 ::
      quiet e 76 :: scan e m a (i+1) n)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  rd e 0 a.query :: rd e 4 a.accepted :: quiet e 8 :: quiet e 12 :: quiet e 16 ::
    scan e m a 0 (count m a)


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
  frame : ∀ p, ¬Within a.out 16 p → s.mem p = m p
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
    (ins : instruction) (room : i+4 ≤ 92) (align : i%2 = 0)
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
    (room : i+4 ≤ 92) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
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
    (room : i+4 ≤ 92) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 92) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (publish r b imm))
    (p : Nat) (ptr : s.reg b + imm.signExtend 64 = addr p) (fit : Fits p 8)
    (aligned : p % 8 = 0) (ram : RAMWindow (addr p) 8)
    (perm : ∀ q, Within p 8 q → Within a.out 16 q) (v : Addr) (val : s.reg r = v)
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

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 88 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 88,quiet e 90] := by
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
  have step1 := step16 ag1 bd1 updated 88 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decodeStatus m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 90 := advanceAt (s := s1) (i := 88) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 90 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 88 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 90 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 90] := by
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



private theorem stored {s t : CPU} {p v : Nat} (fit : Fits p 8) (lt : v < 2^64)
    (eq : t.mem = store64Mem s.mem (addr p) (addr v)) :
    Lantern.Reference.NodeP2pLeft.Store s.mem t.mem p v := by
  rw [eq]
  exact ⟨⟨lt,(u64At_store64Mem _ _ _ fit).trans (Nat.mod_eq_of_lt lt)⟩,store64Mem_outside _ _ _ fit⟩


private theorem cellRam {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {i : Nat} (lt : i < count m a)
    {d : Nat} (hd : d+8 ≤ lengthAt m a i) :
    RAMWindow (addr (atIndex m a i+d)) 8 := by
  have h : addr (atIndex m a i+d) = addr a.table + addr (position m a i+d) := by
    change addr (a.table + position m a i+d) = _
    rw [Nat.add_assoc];exact BitVec.ofNat_add ..
  rw [h]
  have := he.room lt
  exact ha.2.2.1.offset (by omega)

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m80 : SailMachine} {s80 : CPU}
    (H80 : Ready e m a 80 m80 s80) (mem : s80.mem = m)
    (first : s80.reg 28 = addr (ref m a).first)
    (total : s80.reg 29 = addr (ref m a).total) :
    Runs e m a m80 s80 [wr e 80 a.out,wr e 84 (a.out+8),quiet e 88,quiet e 90] := by
  have out : s80.reg 13 = addr a.out :=
    (H80.saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 3 (by simp [argsList]))
  have ram := ha.2.2.2.2.2
  have ram0 : RAMWindow (addr a.out) 8 := by
    simpa using ram.offset (by decide : 0+8 ≤ 16)
  refine storeStep ha H80 28 13 0 (by decide) (by decide) (by decide) (decode80 m80 H80.board)
    a.out (by rw [out];exact BitVec.add_zero _) he.outFit he.outAligned ram0
    (by intros;unfold Within at *;omega) _ first _ ?_
  intro m84 s84 H84 mem84 keep84
  have ram8 : RAMWindow (addr (a.out+8)) 8 := by
    rw [show addr (a.out+8) = addr a.out + addr 8 from BitVec.ofNat_add ..];exact ram.offset (by decide)
  refine storeStep ha H84 29 13 8 (by decide) (by decide) (by decide) (decode84 m84 H84.board)
    (a.out+8) (by rw [keep84,out];exact (BitVec.ofNat_add ..).symm) he.outFit8
    (by have := he.outAligned;omega) ram8 (by intros;unfold Within at *;omega)
    _ ((keep84 _).trans total) _ ?_
  intro m88 s88 H88 mem88 _
  apply finish0 ha H88
  have h1 := stored (s := s80) (t := s84) he.outFit (he.firstLt (Nat.le_refl _)) mem84
  rw [mem] at h1
  exact publishBoth he h1 (stored (s := s84) (t := s88) he.outFit8 (he.totalLt (Nat.le_refl _)) mem88)


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ u s, Ready e m a 20 u s → s.mem = m → s.reg 5 = addr (position m a i) → s.reg 6 = addr a.bytes →
    s.reg 7 = addr (progress m a i).skip → s.reg 28 = addr (progress m a i).first →
    s.reg 29 = addr (progress m a i).total → Runs e m a u s (scan e m a i n)

private def Continue (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  ∀ u s, Ready e m a 68 u s → s.mem = m → s.reg 5 = addr (position m a i) → s.reg 6 = addr a.bytes →
    s.reg 7 = addr (progress m a (i+1)).skip → s.reg 28 = addr (progress m a (i+1)).first →
    s.reg 29 = addr (progress m a (i+1)).total → s.reg 30 = addr (atIndex m a i) → Runs e m a u s tail

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i n : Nat}

private theorem resume (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (ih : Chain e m a (i+1) n) : Continue e m a i
    (rd e 68 (atIndex m a i+0) :: quiet e 72 :: quiet e 76 :: scan e m a (i+1) n) := by
  intro m68 s68 H68 mem pos size skip first total ptr
  have hd : 0+8 ≤ lengthAt m a i := Nat.le_trans (by decide : 0+8 ≤ 16) (he.valid lt).1
  refine putStep ha H68 (readAt 31 30 0) (by decide) (by decide) (by decide)
    (decode68 m68 H68.board) rfl 31 (by decide) _ _
    (loadField ha H68 31 30 0 (atIndex m a i+0)
      (by rw [ptr];exact (BitVec.ofNat_add ..).symm) (he.fit lt hd)
      (by have := he.aligned lt;omega) (cellRam ha he lt hd) (he.within lt hd)
      (lengthAt m a i) (by rw [mem] <;> rfl)) _ ?_
  intro m72 s72 H72 mem72 val72 keep72
  refine putStep ha H72 (alu 5 5 31 .ADD) (by decide) (by decide) (by decide)
    (decode72 m72 H72.board) rfl 5 (by decide) (s72.reg 5 + s72.reg 31) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m72 s72 H72.agree H72.board 5 5 31
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m76 s76 H76 mem76 val76 keep76
  refine branchEq ha H76 0 0 (-56) 20 (by decide) (by decide) (by decide)
    (by decide) (decode76 m76 H76.board) (by decide) _ ?_
  intro m80 s80 H80 mem80 keep80
  rw [ite_eq_left rfl] at H80
  exact ih m80 s80 H80 (by rw [mem80,mem76,mem72,mem])
    (by rw [keep80,val76,keep72 _ (by decide),pos,val72,Lantern.Reference.NodeP2pLeft.next]
        exact (BitVec.ofNat_add ..).symm)
    (by rw [keep80,keep76 _ (by decide),keep72 _ (by decide),size])
    (by rw [keep80,keep76 _ (by decide),keep72 _ (by decide),skip])
    (by rw [keep80,keep76 _ (by decide),keep72 _ (by decide),first])
    (by rw [keep80,keep76 _ (by decide),keep72 _ (by decide),total])

private theorem addLength (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (k : kind m a i = 8) (z : (progress m a i).skip = 0)
    {tail : List Event} (cont : Continue e m a i tail)
    {m60 : SailMachine} {s60 : CPU} (H60 : Ready e m a 60 m60 s60) (mem : s60.mem = m)
    (pos : s60.reg 5 = addr (position m a i)) (size : s60.reg 6 = addr a.bytes)
    (skip : s60.reg 7 = addr (progress m a i).skip)
    (first : s60.reg 28 = addr (progress m a (i+1)).first)
    (total : s60.reg 29 = addr (progress m a i).total)
    (ptr : s60.reg 30 = addr (atIndex m a i)) :
    Runs e m a m60 s60 (rd e 60 (atIndex m a i+16) :: quiet e 64 :: tail) := by
  have hd : 16+8 ≤ lengthAt m a i := by have := (he.valid lt).2.2 k;omega
  refine putStep ha H60 (readAt 31 30 16) (by decide) (by decide) (by decide)
    (decode60 m60 H60.board) rfl 31 (by decide) _ _
    (loadField ha H60 31 30 16 (atIndex m a i+16)
      (by rw [ptr];exact (BitVec.ofNat_add ..).symm) (he.fit lt hd)
      (by have := he.aligned lt;omega) (cellRam ha he lt hd) (he.within lt hd)
      (inside m a i) (by rw [mem] <;> rfl)) _ ?_
  intro m64 s64 H64 mem64 val64 keep64
  refine putStep ha H64 (alu 29 29 31 .ADD) (by decide) (by decide) (by decide)
    (decode64 m64 H64.board) rfl 29 (by decide) (s64.reg 29 + s64.reg 31) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m64 s64 H64.agree H64.board 29 29 31
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m68 s68 H68 mem68 val68 keep68
  exact cont m68 s68 H68 (by rw [mem68,mem64,mem]) (by rw [keep68 _ (by decide),keep64 _ (by decide),pos]) (by rw [keep68 _ (by decide),keep64 _ (by decide),size])
    (by rw [keep68 _ (by decide),keep64 _ (by decide),skip,advance,ite_eq_left k,ite_eq_left z,z]) (by rw [keep68 _ (by decide),keep64 _ (by decide),first])
    (by rw [val68,keep64 _ (by decide),total,val64,advance,ite_eq_left k,ite_eq_left z]
        exact (BitVec.ofNat_add ..).symm)
    (by rw [keep68 _ (by decide),keep64 _ (by decide),ptr])

private theorem recordFirst (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (k : kind m a i = 8) (z : (progress m a i).skip = 0)
    {tail : List Event} (cont : Continue e m a i tail)
    {m52 : SailMachine} {s52 : CPU} (H52 : Ready e m a 52 m52 s52) (mem : s52.mem = m)
    (pos : s52.reg 5 = addr (position m a i)) (size : s52.reg 6 = addr a.bytes)
    (skip : s52.reg 7 = addr (progress m a i).skip)
    (first : s52.reg 28 = addr (progress m a i).first)
    (total : s52.reg 29 = addr (progress m a i).total)
    (ptr : s52.reg 30 = addr (atIndex m a i)) :
    Runs e m a m52 s52 (carry e m a i (rd e 60 (atIndex m a i+16) :: quiet e 64 :: tail)) := by
  unfold carry
  refine branchNe ha H52 28 6 8 60 (by decide) (by decide) (by decide)
    (by decide) (decode52 m52 H52.board) (by decide) _ ?_
  intro m56 s56 H56 mem56 keep56
  simp only [first,size,ne_eq,he.firstEq (Nat.le_of_lt lt)] at H56
  by_cases f : (progress m a i).first = a.bytes
  · rw [ite_eq_right (fun h => h f)] at H56
    rw [ite_eq_left f]
    refine putStep ha H56 (addi 28 5 0) (by decide) (by decide) (by decide)
      (decode56 m56 H56.board) rfl 28 (by decide) (s56.reg 5 + 0) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m56 s56 H56.agree H56.board 28 5 0
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m60 s60 H60 mem60 val60 keep60
    exact addLength ha he lt k z cont H60 (by rw [mem60,mem56,mem])
      (by rw [keep60 _ (by decide),keep56,pos]) (by rw [keep60 _ (by decide),keep56,size])
      (by rw [keep60 _ (by decide),keep56,skip])
      (by rw [val60,keep56,pos,advance];simp only [k,z,f,ite_true];exact BitVec.add_zero _)
      (by rw [keep60 _ (by decide),keep56,total]) (by rw [keep60 _ (by decide),keep56,ptr])
  rw [ite_eq_left f] at H56
  rw [ite_eq_right f]
  exact addLength ha he lt k z cont H56 (mem56.trans mem)
    ((keep56 _).trans pos) ((keep56 _).trans size) ((keep56 _).trans skip)
    (by rw [keep56,first,advance];simp only [k,z,f,ite_true,ite_false])
    ((keep56 _).trans total) ((keep56 _).trans ptr)


private theorem consume (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (k : kind m a i = 8) {tail : List Event} (cont : Continue e m a i tail)
    {m40 : SailMachine} {s40 : CPU} (H40 : Ready e m a 40 m40 s40) (mem : s40.mem = m)
    (pos : s40.reg 5 = addr (position m a i)) (size : s40.reg 6 = addr a.bytes)
    (skip : s40.reg 7 = addr (progress m a i).skip)
    (first : s40.reg 28 = addr (progress m a i).first)
    (total : s40.reg 29 = addr (progress m a i).total)
    (ptr : s40.reg 30 = addr (atIndex m a i)) :
    Runs e m a m40 s40 (picked e m a i tail) := by
  unfold picked
  refine branchEq ha H40 7 0 12 52 (by decide) (by decide) (by decide)
    (by decide) (decode40 m40 H40.board) (by decide) _ ?_
  intro m44 s44 H44 mem44 keep44
  have zero : s40.reg 0 = 0 := rfl
  simp only [skip,zero,he.skipZero (Nat.le_of_lt lt)] at H44
  by_cases z : (progress m a i).skip = 0
  · rw [ite_eq_left z] at H44
    rw [ite_eq_left z]
    exact recordFirst ha he lt k z cont H44 (mem44.trans mem)
      ((keep44 _).trans pos) ((keep44 _).trans size) ((keep44 _).trans skip)
      ((keep44 _).trans first) ((keep44 _).trans total) ((keep44 _).trans ptr)
  rw [ite_eq_right z] at H44
  rw [ite_eq_right z]
  refine putStep ha H44 (addi 7 7 (-1)) (by decide) (by decide) (by decide)
    (decode44 m44 H44.board) rfl 7 (by decide) (s44.reg 7 + (-1)) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m44 s44 H44.agree H44.board 7 7 (-1)
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m48 s48 H48 mem48 val48 keep48
  refine branchEq ha H48 0 0 20 68 (by decide) (by decide) (by decide)
    (by decide) (decode48 m48 H48.board) (by decide) _ ?_
  intro m52 s52 H52 mem52 keep52
  rw [ite_eq_left rfl] at H52
  have pred : addr (progress m a i).skip + (-1) = addr ((progress m a i).skip-1) := by
    have eq : (progress m a i).skip = (progress m a i).skip-1+1 := by omega
    conv => lhs;rw [eq]
    rw [show addr ((progress m a i).skip-1+1) = addr ((progress m a i).skip-1)+1 from BitVec.ofNat_add ..]
    bv_omega
  have upd : progress m a (i+1) =
      ⟨(progress m a i).skip-1,(progress m a i).first,(progress m a i).total⟩ := by
    rw [advance];simp only [k,z,ite_true,ite_false]
  exact cont m52 s52 H52 (by rw [mem52,mem48,mem44,mem]) (by rw [keep52,keep48 _ (by decide),keep44,pos]) (by rw [keep52,keep48 _ (by decide),keep44,size])
    (by rw [keep52,val48,keep44,skip,pred,upd])
    (by rw [keep52,keep48 _ (by decide),keep44,first,upd]) (by rw [keep52,keep48 _ (by decide),keep44,total,upd]) (by rw [keep52,keep48 _ (by decide),keep44,ptr])

private theorem inspect (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    {tail : List Event} (cont : Continue e m a i tail)
    {m24 : SailMachine} {s24 : CPU} (H24 : Ready e m a 24 m24 s24) (mem0 : s24.mem = m)
    (pos : s24.reg 5 = addr (position m a i)) (size : s24.reg 6 = addr a.bytes)
    (skip : s24.reg 7 = addr (progress m a i).skip)
    (first : s24.reg 28 = addr (progress m a i).first)
    (total : s24.reg 29 = addr (progress m a i).total) :
    Runs e m a m24 s24 (classify e m a i tail) := by
  unfold classify
  refine putStep ha H24 (alu 30 10 5 .ADD) (by decide) (by decide) (by decide)
    (decode24 m24 H24.board) rfl 30 (by decide) (s24.reg 10 + s24.reg 5) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m24 s24 H24.agree H24.board 30 10 5
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m28 s28 H28 mem28 val28 keep28
  have base : s24.reg 10 = addr a.table :=
    (H24.saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 0 (by simp [argsList]))
  have ptr : s28.reg 30 = addr (atIndex m a i) := by
    rw [val28,base,pos];exact (BitVec.ofNat_add ..).symm
  have mem := mem28.trans mem0
  have hd : 8+8 ≤ lengthAt m a i := (he.valid lt).1
  refine putStep ha H28 (readAt 31 30 8) (by decide) (by decide) (by decide)
    (decode28 m28 H28.board) rfl 31 (by decide) _ _
    (loadField ha H28 31 30 8 (atIndex m a i+8)
      (by rw [ptr];exact (BitVec.ofNat_add ..).symm) (he.fit lt hd)
      (by have := he.aligned lt;omega) (cellRam ha he lt hd) (he.within lt hd)
      (kind m a i) (by rw [mem] <;> rfl)) _ ?_
  intro m32 s32 H32 mem32 val32 keep32
  refine putStep ha H32 (addi 31 31 (-8)) (by decide) (by decide) (by decide)
    (decode32 m32 H32.board) rfl 31 (by decide) (s32.reg 31 + (-8)) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m32 s32 H32.agree H32.board 31 31 (-8)
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m36 s36 H36 mem36 val36 keep36
  refine branchNe ha H36 31 0 32 68 (by decide) (by decide) (by decide)
    (by decide) (decode36 m36 H36.board) (by decide) _ ?_
  intro m40 s40 H40 mem40 keep40
  have test : s36.reg 31 = s36.reg 0 ↔ kind m a i = 8 := by
    rw [val36,val32,← kindEq,show s36.reg 0 = 0 from rfl]
    bv_omega
  simp only [ne_eq,test] at H40
  have nextPos := (show s40.reg 5 = addr (position m a i) from by rw [keep40,keep36 _ (by decide),keep32 _ (by decide),keep28 _ (by decide),pos])
  have nextSize : s40.reg 6 = addr a.bytes := (by rw [keep40,keep36 _ (by decide),keep32 _ (by decide),keep28 _ (by decide),size])
  have nextSkip : s40.reg 7 = addr (progress m a i).skip := (by rw [keep40,keep36 _ (by decide),keep32 _ (by decide),keep28 _ (by decide),skip])
  have nextFirst : s40.reg 28 = addr (progress m a i).first := (by rw [keep40,keep36 _ (by decide),keep32 _ (by decide),keep28 _ (by decide),first])
  have nextTotal : s40.reg 29 = addr (progress m a i).total := (by rw [keep40,keep36 _ (by decide),keep32 _ (by decide),keep28 _ (by decide),total])
  have nextPtr : s40.reg 30 = addr (atIndex m a i) := (by rw [keep40,keep36 _ (by decide),keep32 _ (by decide),ptr])
  have nextMem : s40.mem = m := by rw [mem40,mem36,mem32,mem]
  by_cases k : kind m a i = 8
  · rw [ite_eq_right (fun h => h k)] at H40
    rw [ite_eq_left k]
    exact consume ha he lt k cont H40 nextMem nextPos nextSize nextSkip nextFirst nextTotal nextPtr
  rw [ite_eq_left k] at H40
  rw [ite_eq_right k]
  have eq : progress m a (i+1) = progress m a i := by rw [advance];simp only [k,ite_false]
  exact cont m40 s40 H40 nextMem nextPos nextSize (eq.symm ▸ nextSkip) (eq.symm ▸ nextFirst)
    (eq.symm ▸ nextTotal) nextPtr

private theorem loop (ha : admitted e m a) (he : Entry m a) (n i : Nat) (sum : i+n = count m a) :
    Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    have eq : i = count m a := by omega
    subst i
    intro m20 s20 H20 mem pos size skip first total
    rw [scan]
    refine branchEq ha H20 5 6 60 80 (by decide) (by decide) (by decide)
      (by decide) (decode20 m20 H20.board) (by decide) _ ?_
    intro m24 s24 H24 mem24 keep24
    have eq : s20.reg 5 = s20.reg 6 := by rw [pos,size,he.last]
    rw [ite_eq_left eq] at H24
    exact finish ha he H24 (mem24.trans mem) ((keep24 _).trans first) ((keep24 _).trans total)
  | succ n ih =>
    intro m20 s20 H20 mem pos size skip first total
    have lt : i < count m a := by omega
    rw [scan]
    refine branchEq ha H20 5 6 60 80 (by decide) (by decide) (by decide)
      (by decide) (decode20 m20 H20.board) (by decide) _ ?_
    intro m24 s24 H24 mem24 keep24
    have ne : s20.reg 5 ≠ s20.reg 6 := by rw [pos,size,ne_eq,he.atEnd (Nat.le_of_lt lt)];omega
    rw [ite_eq_right ne] at H24
    exact inspect ha he lt (resume ha he lt (ih (i+1) (by omega))) H24
      (mem24.trans mem) ((keep24 _).trans pos) ((keep24 _).trans size)
      ((keep24 _).trans skip) ((keep24 _).trans first) ((keep24 _).trans total)

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.table := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by
    have query : s0.reg 11 = addr a.query := h.argRegs 1 (by simp [argsList])
    have accepted : s0.reg 12 = addr a.accepted := h.argRegs 2 (by simp [argsList])
    refine putStep ha H0 (readAt 6 11 0) (by decide) (by decide) (by decide)
      (decode0 m0 H0.board) rfl 6 (by decide) _ _
      (loadField ha H0 6 11 0 a.query (by rw [query];exact BitVec.add_zero _)
          he.queryFit he.queryAligned ha.2.2.2.1 (fun _ hw => .inr (.inl hw))
          a.bytes (by rw [mem0,he.bytesEq])) _ ?_
    intro m4 s4 H4 mem4 val4 keep4
    refine putStep ha H4 (readAt 7 12 0) (by decide) (by decide) (by decide)
      (decode4 m4 H4.board) rfl 7 (by decide) _ _
      (loadField ha H4 7 12 0 a.accepted (by rw [keep4 _ (by decide),accepted];exact BitVec.add_zero _)
          he.acceptedFit he.acceptedAligned ha.2.2.2.2.1 (fun _ hw => .inr (.inr hw))
          a.taken (by rw [mem4,mem0,he.takenEq])) _ ?_
    intro m8 s8 H8 mem8 val8 keep8
    refine putStep ha H8 (addi 5 0 0) (by decide) (by decide) (by decide)
      (decode8 m8 H8.board) rfl 5 (by decide) (s8.reg 0 + 0) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m8 s8 H8.agree H8.board 5 0 0
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m12 s12 H12 mem12 val12 keep12
    refine putStep ha H12 (addi 28 6 0) (by decide) (by decide) (by decide)
      (decode12 m12 H12.board) rfl 28 (by decide) (s12.reg 6 + 0) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m12 s12 H12.agree H12.board 28 6 0
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m16 s16 H16 mem16 val16 keep16
    refine putStep ha H16 (addi 29 0 0) (by decide) (by decide) (by decide)
      (decode16 m16 H16.board) rfl 29 (by decide) (s16.reg 0 + 0) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m16 s16 H16.agree H16.board 29 0 0
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m20 s20 H20 mem20 val20 keep20
    exact loop ha he (count m a) 0 (Nat.zero_add _) m20 s20 H20
      (by rw [mem20,mem16,mem12,mem8,mem4,mem0])
      (by rw [keep20 _ (by decide),keep16 _ (by decide),val12];rfl)
      (by rw [keep20 _ (by decide),keep16 _ (by decide),keep12 _ (by decide),keep8 _ (by decide),val4])
      (by rw [keep20 _ (by decide),keep16 _ (by decide),keep12 _ (by decide),val8,start he])
      (by rw [keep20 _ (by decide),val16,keep12 _ (by decide),keep8 _ (by decide),val4,start he];exact BitVec.add_zero _)
      (by rw [val20,start he];rfl)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.NodeP2pLeft
end
