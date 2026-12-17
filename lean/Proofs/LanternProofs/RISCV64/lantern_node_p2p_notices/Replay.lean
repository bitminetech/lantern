import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_p2p_notices.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_p2p_notices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeP2pNotices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 32000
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


private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬(spec).writable m a p → mem p = e.cpu.mem p) : Placed e.canRead e.base mem := by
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 := by decide

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  frame : ∀ p, ¬Writable a p → s.mem p = m p
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 29 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e m a i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ (spec).result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬(spec).writable m a q → f.cpu.mem q = m q)

private theorem Ready.code {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e m a i u s) (ha : admitted e m a) :
    Placed e.canRead e.base s.mem := by
  apply keepCode ha (ha.1.placed ▸ ha.2.1.placed)
  intro q hq
  exact (h.frame q hq).trans (ha.2.1.memory q).symm

private theorem Ready.update {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat} {u u' : SailMachine} {s : CPU} (h : Ready e m a j u s)
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 28 ∨ r = 29 ∨ r = 10)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e m a (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.frame,?_,ag,bd⟩
  intro k x y z w t q
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t q)

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 68) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29 ∨ rd = 10)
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
  have ready : Ready e m a (i+4) w t := h.update rd v (by rcases dst with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) ag bd
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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

private theorem storeStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 68) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (publish r b imm))
    (p : Nat) (ptr : s.reg b + imm.signExtend 64 = addr p) (fit : Fits p 8)
    (aligned : p % 8 = 0) (ram : RAMWindow (addr p) 8)
    (perm : ∀ q, Within p 8 q → Writable a q) (v : Addr) (val : s.reg r = v)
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

private theorem progress {m mem mem' : Lantern.Reference.Memory} {a : Args} {n : Nat}
    (h : Filled m a n mem) (he : Entry m a) (hn : n < 2)
    (eq : mem' = store64Mem mem (addr (cell a n)) (addr (value m a n))) :
    Filled m a (n+1) mem' := by
  subst mem'
  exact h.next he hn
    ⟨valueLt m a n,(u64At_store64Mem mem _ _ (he.wordFit hn)).trans (Nat.mod_eq_of_lt (valueLt m a n))⟩
    (store64Mem_outside mem _ _ (he.wordFit hn))

private def wake (x : Addr) : Addr :=
  if (x + (-6)).toNat < 1 then 1 else 0

private def below (x : Addr) (n : Nat) : Addr := if x.toNat < n then 1 else 0

private theorem dispatchEq (x y z : BitVec 64) :
    below x 23 - below x 7 = transition x y z 0 := by
  simp only [below,transition,dispatch,ite_true]
  by_cases h : x.toNat < 7
  · rw [ite_eq_left (show x.toNat < 23 from by omega),ite_eq_left h,ite_eq_right (by omega)]
    rfl
  · rw [ite_eq_right h,show (0 : Addr) = 0#64 from rfl,BitVec.sub_zero]
    simp only [Nat.le_of_not_lt h,true_and]

private theorem wakeEq (x y z : BitVec 64) :
    (y &&& (0 - wake x)) ||| (z &&& (wake x + (-1))) = transition x y z 1 := by
  have eq : (x + (-6)).toNat < 1 ↔ x = 6 := by
    have hz (v : BitVec 64) : v.toNat < 1 ↔ v = 0 := by
      rw [← BitVec.toNat_inj];simp
    rw [hz]
    bv_omega
  change _ = if x = 6 then y else z
  by_cases h : x = 6
  · rw [ite_eq_left h,show wake x = 1 from ite_eq_left (eq.mpr h)]
    rw [show (1 : BitVec 64) + (-1) = 0#64 from rfl,BitVec.and_zero,BitVec.or_zero]
    exact BitVec.and_allOnes (x := y)
  · rw [ite_eq_right h,show wake x = 0 from ite_eq_right (mt eq.mp h)]
    rw [show (0 : BitVec 64) - 0 = 0#64 from rfl,BitVec.and_zero,BitVec.zero_or]
    exact BitVec.and_allOnes (x := z)

private theorem decision (m : Lantern.Reference.Memory) (a : Args) :
    let x := addr (u64At m a.view)
    let y := addr (u64At m (a.view+8))
    let z := addr (u64At m (a.view+16))
    let b := wake x
    below x 23 - below x 7 = addr (value m a 0) ∧
      (y &&& (0 - b)) ||| (z &&& (b + (-1))) = addr (value m a 1) := by
  have formula (x y z : Addr) :
      let b := wake x
      below x 23 - below x 7 = transition x y z 0 ∧
        (y &&& (0 - b)) ||| (z &&& (b + (-1))) = transition x y z 1 := by
    exact ⟨dispatchEq x y z,wakeEq x y z⟩
  simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact formula (addr (u64At m a.view)) (addr (u64At m (a.view+8))) (addr (u64At m (a.view+16)))

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 60 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 60,quiet e 64] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 4) 10 0
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2.1 hr.2.2.2.2.2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 0
  have step1 := step32 ag1 bd1 updated 60 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode60 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 64 := advanceAt (s := s1) (i := 60) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 64 (by decide) (by decide) pc2
    wideRet (by decide) (decode64 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 60 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 64 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 64] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  refine ⟨final,toNext (e := e) step1 ag2 cpu1 rfl obs1 last,⟨?_,?_⟩,sys1.trans sys2,?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

  · have hz : final.cpu.reg 10 = 0 := putSelf s1 4 10 0 (by decide)
    rw [hz]
    exact ⟨post,init.frame⟩




def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) : List Event :=
  [rd e 0 a.view,rd e 4 (a.view+8),rd e 8 (a.view+16),quiet e 12,
   quiet e 16,quiet e 20,quiet e 24,quiet e 28,
   quiet e 32,quiet e 36,quiet e 40,quiet e 44,quiet e 48,wr e 52 a.out,wr e 56 (a.out+8),quiet e 60,
   quiet e 64]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q




private theorem aluStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 68) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 29 ∨ rd = 10)
    (v : Addr) (exec : Retired e.canRead u s 4 ins)
    (cpu : cpuStep s ins = cpuPut (cpuAdvance s 4) rd v) (acc : accesses s ins = [])
    (log : List Event)
    (next : ∀ w t, Ready e m a (i+4) w t → t.mem = s.mem → t.reg rd = v →
      (∀ k, k ≠ rd → t.reg k = s.reg k) → Runs e m a w t log) :
    Runs e m a u s (quiet e i :: log) := by
  refine putStep ha h ins room align wide decode nr rd dst v [] ?_ log next
  obtain ⟨w,rt,bw,aw,sys⟩ := exec
  rw [cpu] at aw
  exact ⟨w,rt,bw,aw,sys,cpu,acc⟩

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.view := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by

    have out : e.cpu.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])

    let ident := addr (u64At m a.view)
    let status := addr (u64At m (a.view+8))
    let code := addr (u64At m (a.view+16))
    let bit := wake ident
    let work := (status &&& (0 - bit)) ||| (code &&& (bit + (-1)))
    have win (off : Nat) (bound : off+8 ≤ 24) : RAMWindow (addr (a.view+off)) 8 := by
      rw [show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset bound
    refine putStep ha H0 (readAt 5 10 0) (by decide) (by decide) (by decide)
      (decode0 _ H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 0 (a.view+0) (by rw [input];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 0 < 3)) he.viewAligned (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+0)) (by rw [mem0])) _ ?_
    intro m1 s1 H1 M1 R1_5 keep1
    have mem1 := M1.trans mem0
    have R1_10 : s1.reg 10 = (addr a.view) := (keep1 _ (by decide)).trans input
    refine putStep ha H1 (readAt 6 10 8) (by decide) (by decide) (by decide)
      (decode4 _ H1.board) rfl 6 (by decide) _ _
      (loadField ha H1 6 10 8 (a.view+8) (by rw [R1_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 1 < 3)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+8)) (by rw [mem1])) _ ?_
    intro m2 s2 H2 M2 R2_6 keep2
    have mem2 := M2.trans mem1
    have R2_10 : s2.reg 10 = (addr a.view) := (keep2 _ (by decide)).trans R1_10
    have R2_5 : s2.reg 5 = (ident) := (keep2 _ (by decide)).trans R1_5
    refine putStep ha H2 (readAt 7 10 16) (by decide) (by decide) (by decide)
      (decode8 _ H2.board) rfl 7 (by decide) _ _
      (loadField ha H2 7 10 16 (a.view+16) (by rw [R2_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 2 < 3)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+16)) (by rw [mem2])) _ ?_
    intro m3 s3 H3 M3 R3_7 keep3
    have mem3 := M3.trans mem2
    have R3_5 : s3.reg 5 = ident := (keep3 _ (by decide)).trans R2_5
    have R3_6 : s3.reg 6 = status := (keep3 _ (by decide)).trans R2_6
    refine aluStep ha H3 (addi 28 5 0xffa) (by decide) (by decide) (by decide)
      (decode12 _ H3.board) rfl 28 (by decide) (ident + (-6))
      (retireAddi _ s3 H3.agree H3.board 28 5 0xffa) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s3 4) 28 (s3.reg 5 + (-6)) = _
      rw [R3_5] <;> rfl
    intro m4 s4 H4 M4 R4_28 keep4
    have mem4 := M4.trans mem3
    have R4_5 : s4.reg 5 = (ident) := (keep4 _ (by decide)).trans R3_5
    have R4_6 : s4.reg 6 = (status) := (keep4 _ (by decide)).trans R3_6
    have R4_7 : s4.reg 7 = (code) := (keep4 _ (by decide)).trans R3_7
    refine aluStep ha H4 (immediate 28 28 1 .SLTIU) (by decide) (by decide) (by decide)
      (decode16 _ H4.board) rfl 28 (by decide) (bit)
      (retireSLTIU _ s4 H4.agree H4.board 28 28 1) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s4 4) 28 (if (s4.reg 28).toNat < 1 then 1 else 0) = _
      rw [R4_28] <;> rfl
    intro m5 s5 H5 M5 R5_28 keep5
    have mem5 := M5.trans mem4
    have R5_5 : s5.reg 5 = (ident) := (keep5 _ (by decide)).trans R4_5
    have R5_6 : s5.reg 6 = (status) := (keep5 _ (by decide)).trans R4_6
    have R5_7 : s5.reg 7 = (code) := (keep5 _ (by decide)).trans R4_7
    refine aluStep ha H5 (alu 29 0 28 .SUB) (by decide) (by decide) (by decide)
      (decode20 _ H5.board) rfl 29 (by decide) (0 - bit)
      (retireSUB _ s5 H5.agree H5.board 29 0 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s5 4) 29 (0 - s5.reg 28) = _
      rw [R5_28] <;> rfl
    intro m6 s6 H6 M6 R6_29 keep6
    have mem6 := M6.trans mem5
    have R6_5 : s6.reg 5 = (ident) := (keep6 _ (by decide)).trans R5_5
    have R6_6 : s6.reg 6 = (status) := (keep6 _ (by decide)).trans R5_6
    have R6_7 : s6.reg 7 = (code) := (keep6 _ (by decide)).trans R5_7
    have R6_28 : s6.reg 28 = (bit) := (keep6 _ (by decide)).trans R5_28
    refine aluStep ha H6 (addi 28 28 0xfff) (by decide) (by decide) (by decide)
      (decode24 _ H6.board) rfl 28 (by decide) (bit + (-1))
      (retireAddi _ s6 H6.agree H6.board 28 28 0xfff) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s6 4) 28 (s6.reg 28 + (-1)) = _
      rw [R6_28] <;> rfl
    intro m7 s7 H7 M7 R7_28 keep7
    have mem7 := M7.trans mem6
    have R7_5 : s7.reg 5 = (ident) := (keep7 _ (by decide)).trans R6_5
    have R7_6 : s7.reg 6 = (status) := (keep7 _ (by decide)).trans R6_6
    have R7_7 : s7.reg 7 = (code) := (keep7 _ (by decide)).trans R6_7
    have R7_29 : s7.reg 29 = (0 - bit) := (keep7 _ (by decide)).trans R6_29
    refine aluStep ha H7 (alu 6 6 29 .AND) (by decide) (by decide) (by decide)
      (decode28 _ H7.board) rfl 6 (by decide) (status &&& (0 - bit))
      (retireAND _ s7 H7.agree H7.board 6 6 29) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s7 4) 6 (s7.reg 6 &&& s7.reg 29) = _
      rw [R7_6,R7_29] <;> rfl
    intro m8 s8 H8 M8 R8_6 keep8
    have mem8 := M8.trans mem7
    have R8_5 : s8.reg 5 = (ident) := (keep8 _ (by decide)).trans R7_5
    have R8_7 : s8.reg 7 = (code) := (keep8 _ (by decide)).trans R7_7
    have R8_28 : s8.reg 28 = (bit + (-1)) := (keep8 _ (by decide)).trans R7_28
    refine aluStep ha H8 (alu 7 7 28 .AND) (by decide) (by decide) (by decide)
      (decode32 _ H8.board) rfl 7 (by decide) (code &&& (bit + (-1)))
      (retireAND _ s8 H8.agree H8.board 7 7 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s8 4) 7 (s8.reg 7 &&& s8.reg 28) = _
      rw [R8_7,R8_28] <;> rfl
    intro m9 s9 H9 M9 R9_7 keep9
    have mem9 := M9.trans mem8
    have R9_5 : s9.reg 5 = (ident) := (keep9 _ (by decide)).trans R8_5
    have R9_6 : s9.reg 6 = (status &&& (0 - bit)) := (keep9 _ (by decide)).trans R8_6
    have R9_28 : s9.reg 28 = (bit + (-1)) := (keep9 _ (by decide)).trans R8_28
    refine aluStep ha H9 (alu 6 6 7 .OR) (by decide) (by decide) (by decide)
      (decode36 _ H9.board) rfl 6 (by decide) (work)
      (retireOR _ s9 H9.agree H9.board 6 6 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s9 4) 6 (s9.reg 6 ||| s9.reg 7) = _
      rw [R9_6,R9_7] <;> rfl
    intro m10 s10 H10 M10 R10_6 keep10
    have mem10 := M10.trans mem9
    have R10_5 : s10.reg 5 = (ident) := (keep10 _ (by decide)).trans R9_5
    have R10_28 : s10.reg 28 = (bit + (-1)) := (keep10 _ (by decide)).trans R9_28
    refine aluStep ha H10 (immediate 28 5 7 .SLTIU) (by decide) (by decide) (by decide)
      (decode40 _ H10.board) rfl 28 (by decide) (below ident 7)
      (retireSLTIU _ s10 H10.agree H10.board 28 5 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s10 4) 28 (if (s10.reg 5).toNat < 7 then 1 else 0) = _
      rw [R10_5] <;> rfl
    intro m11 s11 H11 M11 R11_28 keep11
    have mem11 := M11.trans mem10
    have R11_5 : s11.reg 5 = (ident) := (keep11 _ (by decide)).trans R10_5
    have R11_6 : s11.reg 6 = (work) := (keep11 _ (by decide)).trans R10_6
    refine aluStep ha H11 (immediate 5 5 23 .SLTIU) (by decide) (by decide) (by decide)
      (decode44 _ H11.board) rfl 5 (by decide) (below ident 23)
      (retireSLTIU _ s11 H11.agree H11.board 5 5 23) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s11 4) 5 (if (s11.reg 5).toNat < 23 then 1 else 0) = _
      rw [R11_5] <;> rfl
    intro m12 s12 H12 M12 R12_5 keep12
    have mem12 := M12.trans mem11
    have R12_6 : s12.reg 6 = (work) := (keep12 _ (by decide)).trans R11_6
    have R12_28 : s12.reg 28 = (below ident 7) := (keep12 _ (by decide)).trans R11_28
    refine aluStep ha H12 (alu 5 5 28 .SUB) (by decide) (by decide) (by decide)
      (decode48 _ H12.board) rfl 5 (by decide) (below ident 23 - below ident 7)
      (retireSUB _ s12 H12.agree H12.board 5 5 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s12 4) 5 (s12.reg 5 - s12.reg 28) = _
      rw [R12_5,R12_28] <;> rfl
    intro m13 s13 H13 M13 R13_5 keep13
    have mem13 := M13.trans mem12
    have R13_6 : s13.reg 6 = (work) := (keep13 _ (by decide)).trans R12_6
    obtain ⟨stateEq,availableEq⟩ := decision m a
    have ptr : s13.reg 11 = addr a.out :=
      (H13.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    have dst (off : Nat) (bound : off+8 ≤ 16) : RAMWindow (addr (a.out+off)) 8 := by
      rw [show addr (a.out+off) = addr a.out + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.2.offset bound
    refine storeStep ha H13 5 11 0 (by decide) (by decide) (by decide) (decode52 _ H13.board)
      a.out (by rw [ptr];exact BitVec.add_zero _) (he.wordFit (by decide : 0 < 2)) he.outAligned
      (dst 0 (by decide)) (fun _ hp => offsetWrite (by decide : 0 < 2) hp) _ (R13_5.trans stateEq) _ ?_
    intro m14 s14 H14 M14 keep14
    have f14 := progress (show Filled m a 0 s13.mem by rw [mem13];exact empty ..) he (by decide) M14
    refine storeStep ha H14 6 11 8 (by decide) (by decide) (by decide) (decode56 _ H14.board)
      (a.out+8) (by rw [keep14,ptr];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 1 < 2)) (he.wordAligned 1) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 1 < 2) hp) _ ((keep14 6).trans (R13_6.trans availableEq)) _ ?_
    intro m15 s15 H15 M15 _
    exact finish0 ha H15 ((progress f14 he (by decide) M15).finish he)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_p2p_notices
