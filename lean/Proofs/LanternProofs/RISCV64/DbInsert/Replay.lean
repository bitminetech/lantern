import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.DbInsert.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.DbInsert

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbInsert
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



def finishLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  [quiet e 52,quiet e 56,rd e 60 a.value,wr e 64 (dest m a),quiet e 68,quiet e 70]

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | i, 0 => quiet e 24 :: quiet e 28 :: rd e 32 (slot a (probe m a i)) :: quiet e 36 :: finishLog e m a
  | i, n+1 => quiet e 24 :: quiet e 28 :: rd e 32 (slot a (probe m a i)) :: quiet e 36 ::
      quiet e 40 :: quiet e 44 :: quiet e 48 :: scan e m a (i+1) n

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  rd e 0 (a.db+40) :: quiet e 4 :: rd e 8 (a.db+48) :: quiet e 12 ::
    rd e 16 a.root :: quiet e 20 :: scan e m a 0 (steps m a)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 := by decide

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  frame : ∀ p, ¬Within (dest m a) 8 p → s.mem p = m p
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e m a i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 28 ∨ r = 10)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e m a (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.frame,?_,ag,bd⟩
  intro k x y z w t
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t)

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 72) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 10)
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
  have ready : Ready e m a (i+4) w t := h.update rd v (by rcases dst with rfl|rfl|rfl|rfl|rfl <;> decide) ag bd
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl|rfl <;> decide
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
    (room : i+4 ≤ 72) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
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


private theorem storeStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 72) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (publish r b imm))
    (p : Nat) (ptr : s.reg b + imm.signExtend 64 = addr p) (fit : Fits p 8)
    (aligned : p % 8 = 0) (ram : RAMWindow (addr p) 8)
    (perm : ∀ q, Within p 8 q → Within (dest m a) 8 q) (v : Addr) (val : s.reg r = v)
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
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 68 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 68,quiet e 70] := by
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
  have step1 := step16 ag1 bd1 updated 68 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decodeStatus m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 70 := advanceAt (s := s1) (i := 68) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 70 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 68 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 70 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 70] := by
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


private theorem cellRam {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (i : Nat) (hi : i < a.count) :
    RAMWindow (addr (slot a i)) 8 := by
  rw [show addr (slot a i) = addr (table a) + addr (i*8) from BitVec.ofNat_add ..]
  exact ha.2.2.2.2.2.offset (by omega)

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m52 : SailMachine} {s52 : CPU}
    (H52 : Ready e m a 52 m52 s52) (mem : s52.mem = m)
    (base : s52.reg 5 = addr (table a)) (ix : s52.reg 7 = addr (probe m a (steps m a))) :
    Runs e m a m52 s52 (finishLog e m a) := by
  refine putStep ha H52 (shift 28 7 3 .SLLI) (by decide) (by decide) (by decide)
    (decode52 m52 H52.board) rfl 28 (by decide) (s52.reg 7 <<< 3) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireSll m52 s52 H52.agree H52.board 28 7 3
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m56 s56 H56 mem56 val56 keep56
  refine putStep ha H56 (alu 28 5 28 .ADD) (by decide) (by decide) (by decide)
    (decode56 m56 H56.board) rfl 28 (by decide) (s56.reg 5 + s56.reg 28) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m56 s56 H56.agree H56.board 28 5 28
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m60 s60 H60 mem60 val60 keep60
  have ptr : s60.reg 12 = addr a.value :=
    (H60.saved _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 2 (by simp [argsList]))
  refine putStep ha H60 (readAt 6 12 0) (by decide) (by decide) (by decide)
    (decode60 m60 H60.board) rfl 6 (by decide) _ _
    (loadField ha H60 6 12 0 a.value (by rw [ptr];exact BitVec.add_zero _)
      he.valueFit he.valueAligned ha.2.2.2.2.1 (fun _ h => Or.inr (Or.inr (Or.inl h)))
      (u64At m a.value) (by rw [mem60,mem56,mem])) _ ?_
  intro m64 s64 H64 mem64 val64 keep64
  have atDest : s64.reg 28 = addr (dest m a) := by
    rw [keep64 _ (by decide),val60,keep56 _ (by decide),base,val56,ix,slot_eq];rfl
  refine storeStep ha H64 6 28 0 (by decide) (by decide) (by decide) (decode64 m64 H64.board)
    (dest m a) (by rw [atDest];exact BitVec.add_zero _) he.destFit (he.slotAligned _)
    (cellRam ha _ (he.probeLt _)) (fun _ h => h) _ val64 _ ?_
  intro m68 s68 H68 mem68 _
  apply finish0 ha H68
  apply he.writeResult
  rw [mem68]
  exact (u64At_store64Mem _ _ _ he.destFit).trans (Nat.mod_eq_of_lt (SeenSize.u64At_lt m _))

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ u s, Ready e m a 24 u s → s.mem = m → s.reg 5 = addr (table a) → s.reg 6 = addr a.count - 1 →
    s.reg 7 = addr (probe m a i) → Runs e m a u s (scan e m a i n)

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m40 : SailMachine} {s40 : CPU}
    (H40 : Ready e m a 40 m40 s40) (mem : s40.mem = m) (i n : Nat)
    (base : s40.reg 5 = addr (table a)) (mask : s40.reg 6 = addr a.count - 1)
    (ix : s40.reg 7 = addr (probe m a i)) (next : Chain e m a (i+1) n) :
    Runs e m a m40 s40 (quiet e 40 :: quiet e 44 :: quiet e 48 :: scan e m a (i+1) n) := by
  refine putStep ha H40 (addi 7 7 1) (by decide) (by decide) (by decide)
    (decode40 m40 H40.board) rfl 7 (by decide) (s40.reg 7 + 1) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m40 s40 H40.agree H40.board 7 7 1
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m44 s44 H44 mem44 val44 keep44
  refine putStep ha H44 (alu 7 7 6 .AND) (by decide) (by decide) (by decide)
    (decode44 m44 H44.board) rfl 7 (by decide) (s44.reg 7 &&& s44.reg 6) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := AppSpace.retireGpr H44.agree H44.board 4 _ 7 _
        (exec_RTYPE _ s44 (H44.agree.regs.next _) 6 7 7 .AND)
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m48 s48 H48 mem48 val48 keep48
  refine branchEq ha H48 0 0 (-24) 24 (by decide) (by decide) (by decide)
    (by decide) (decode48 m48 H48.board) (by decide) _ ?_
  intro u t T mt kt
  rw [ite_eq_left rfl] at T
  exact next u t T (by rw [mt,mem48,mem44,mem])
    (by rw [kt,keep48 _ (by decide),keep44 _ (by decide),base])
    (by rw [kt,keep48 _ (by decide),keep44 _ (by decide),mask])
    (by rw [kt,val48,keep44 6 (by decide),mask,val44,ix,he.next])


private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (n i : Nat) (sum : i+n = steps m a) :
    Chain e m a i n := by
  induction n generalizing i <;> (
    intro m24 s24 H24 mem base mask ix
    refine putStep ha H24 (shift 28 7 3 .SLLI) (by decide) (by decide) (by decide)
      (decode24 m24 H24.board) rfl 28 (by decide) (s24.reg 7 <<< 3) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireSll m24 s24 H24.agree H24.board 28 7 3
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m28 s28 H28 mem28 val28 keep28
    refine putStep ha H28 (alu 28 5 28 .ADD) (by decide) (by decide) (by decide)
      (decode28 m28 H28.board) rfl 28 (by decide) (s28.reg 5 + s28.reg 28) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m28 s28 H28.agree H28.board 28 5 28
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m32 s32 H32 mem32 val32 keep32
    have loc : s32.reg 28 = addr (slot a (probe m a i)) := by
      rw [val32,keep28 5 (by decide),base,val28,ix,slot_eq]
    refine putStep ha H32 (readAt 28 28 0) (by decide) (by decide) (by decide)
      (decode32 m32 H32.board) rfl 28 (by decide) _ _
      (loadField ha H32 28 28 0 (slot a (probe m a i)) (by rw [loc];exact BitVec.add_zero _)
          (he.slotFit (he.probeLt i)) (he.slotAligned _) (cellRam ha _ (he.probeLt i)) (he.slotWithin i)
          (u64At m (slot a (probe m a i))) (by rw [mem32,mem28,mem])) _ ?_
    intro m36 s36 H36 mem36 val36 keep36
    refine branchEq ha H36 28 0 16 52 (by decide) (by decide) (by decide)
      (by decide) (decode36 m36 H36.board) (by decide) _ ?_
    intro u t T mt kt
    have test : s36.reg 28 = s36.reg 0 ↔ i = steps m a := by
      rw [val36]
      exact he.wordZero (by omega)
    have b : t.reg 5 = addr (table a) := by
      rw [kt,keep36 _ (by decide),keep32 _ (by decide),keep28 _ (by decide),base]
    have k : t.reg 7 = addr (probe m a i) := by
      rw [kt,keep36 _ (by decide),keep32 _ (by decide),keep28 _ (by decide),ix]
    have mm : t.mem = m := by rw [mt,mem36,mem32,mem28,mem]
    first
    | (have endIx : i = steps m a := by omega
       rw [ite_eq_left (test.mpr endIx)] at T
       rw [endIx] at k
       exact finish ha he T mm b k)
    | (rw [ite_eq_right (fun z => by have := test.mp z;omega)] at T
       rename_i n ih
       exact advance ha he T mm i n b
         (by rw [kt,keep36 _ (by decide),keep32 _ (by decide),keep28 _ (by decide),mask])
         k (ih (i+1) (by omega))))

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.db := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by
    have fits (n : Nat) (l : 40 ≤ n) (r : n ≤ 48) : Fits (a.db+n) 8 := by
      have := he.headFit
      unfold Fits at *
      omega
    have ram (n : Nat) (hn : n ≤ 8) : RAMWindow (addr (a.db+40+n)) 8 := by
      rw [show addr (a.db+40+n) = addr (a.db+40)+addr n from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by omega)
    refine putStep ha H0 (readAt 5 10 40) (by decide) (by decide) (by decide)
      (decode0 m0 H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 40 (a.db+40) (by rw [input];exact (BitVec.ofNat_add ..).symm)
        (fits 40 (by decide) (by decide)) (by have := he.dbAligned;omega) (ram 0 (by decide))
        (fun _ h => Or.inl (by unfold Within at *;omega)) a.roots (by rw [mem0,he.rootsEq])) _ ?_
    intro m4 s4 H4 mem4 val4 keep4
    refine putStep ha H4 (alu 5 10 5 .ADD) (by decide) (by decide) (by decide)
      (decode4 m4 H4.board) rfl 5 (by decide) (s4.reg 10 + s4.reg 5) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m4 s4 H4.agree H4.board 5 10 5
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m8 s8 H8 mem8 val8 keep8
    have db8 : s8.reg 10 = addr a.db := by rw [keep8 _ (by decide),keep4 _ (by decide),input]
    have b8 : s8.reg 5 = addr (table a) := by
      rw [val8,keep4 10 (by decide),input,val4];exact (BitVec.ofNat_add ..).symm
    refine putStep ha H8 (readAt 6 10 48) (by decide) (by decide) (by decide)
      (decode8 m8 H8.board) rfl 6 (by decide) _ _
      (loadField ha H8 6 10 48 (a.db+48) (by rw [db8];exact (BitVec.ofNat_add ..).symm)
        (fits 48 (by decide) (by decide)) (by have := he.dbAligned;omega) (ram 8 (by decide))
        (fun _ h => Or.inl (by unfold Within at *;omega)) a.count (by rw [mem8,mem4,mem0,he.countEq])) _ ?_
    intro m12 s12 H12 mem12 val12 keep12
    refine putStep ha H12 (addi 6 6 (-1)) (by decide) (by decide) (by decide)
      (decode12 m12 H12.board) rfl 6 (by decide) (s12.reg 6 + (-1)) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m12 s12 H12.agree H12.board 6 6 (-1)
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m16 s16 H16 mem16 val16 keep16
    have root : s16.reg 11 = addr a.root :=
      (H16.saved _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (h.argRegs 1 (by simp [argsList]))
    have mask : s16.reg 6 = addr a.count - 1 := by rw [val16,val12,BitVec.sub_eq_add_neg]
    refine putStep ha H16 (readAt 7 11 0) (by decide) (by decide) (by decide)
      (decode16 m16 H16.board) rfl 7 (by decide) _ _
      (loadField ha H16 7 11 0 a.root (by rw [root];exact BitVec.add_zero _)
        he.rootWord he.rootAligned ha.2.2.2.1 (fun _ h => Or.inr (Or.inl h))
        (u64At m a.root) (by rw [mem16,mem12,mem8,mem4,mem0])) _ ?_
    intro m20 s20 H20 mem20 val20 keep20
    refine putStep ha H20 (alu 7 7 6 .AND) (by decide) (by decide) (by decide)
      (decode20 m20 H20.board) rfl 7 (by decide) (s20.reg 7 &&& s20.reg 6) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := AppSpace.retireGpr H20.agree H20.board 4 _ 7 _
          (exec_RTYPE _ s20 (H20.agree.regs.next _) 6 7 7 .AND)
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m24 s24 H24 mem24 val24 keep24
    exact loop ha he (steps m a) 0 (Nat.zero_add _) m24 s24 H24
      (by rw [mem24,mem20,mem16,mem12,mem8,mem4,mem0])
      (by rw [keep24 _ (by decide),keep20 _ (by decide),keep16 _ (by decide),keep12 _ (by decide),b8])
      (by rw [keep24 _ (by decide),keep20 _ (by decide),mask])
      (by rw [val24,keep20 6 (by decide),val20,mask,he.first])
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.DbInsert
end
