import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_pool_check_done.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_pool_check_done

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePoolCheckDone
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 44000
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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 := by decide

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  frame : ∀ p, ¬Writable a p → s.mem p = m p
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e m a i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 28 ∨ r = 10)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e m a (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.frame,?_,ag,bd⟩
  intro k x y z w t
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t)

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 80) (align : i%2 = 0)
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

private theorem storeStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 80) (align : i%2 = 0)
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

private def z (w : Addr) : Addr := if w.toNat < 1 then 1 else 0
private def nz (w : Addr) : Addr := if 0 < w.toNat then 1 else 0
private def matched (d k t n : Addr) : Addr :=
  (z (k-d) &&& nz t) &&& z (n + (4094#12).signExtend 64)
private theorem liveEq (d k t n : Addr) : matched d k t n = eligible d k t n := by
  have h1 : (k-d).toNat < 1 ↔ d = k := by bv_omega
  have h2 : 0 < t.toNat ↔ t ≠ 0 := by bv_omega
  have h3 : (n + (4094#12).signExtend 64).toNat < 1 ↔ n = 2 := by
    change (n + 18446744073709551614#64).toNat < 1 ↔ _
    bv_omega
  unfold matched z nz eligible
  simp only [h1,h2,h3]
  by_cases x : d = k <;> by_cases y : t = 0 <;> by_cases w : n = 2 <;> simp only [ne_eq,x,y,w,not_true_eq_false,not_false_eq_true,ite_true,ite_false,and_true,false_and,true_and,and_false] <;> rfl

private theorem acceptEq (d k t n c : Addr) :
    matched d k t n &&& z c = accepted (eligible d k t n) c := by
  have h : c.toNat < 1 ↔ c = 0 := by bv_omega
  rw [liveEq]
  unfold accepted z eligible
  simp only [h]
  split <;> split <;> rfl

private theorem progress {m mem mem' : Lantern.Reference.Memory} {a : Args} {n : Nat}
    (h : Filled m a n mem) (he : Entry m a) (hn : n < 2)
    (eq : mem' = store64Mem mem (addr (cell a n)) (output m a n)) :
    Filled m a (n+1) mem' := by
  subst mem'
  exact h.next he hn ⟨valueLt m a n,u64At_store64Mem mem _ _ (he.wordFit hn)⟩
    (store64Mem_outside mem _ _ (he.wordFit hn))

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 72 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 72,quiet e 76] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 4) 10 0
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 0
  have step1 := step32 ag1 bd1 updated 72 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode72 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 76 := advanceAt (s := s1) (i := 72) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 76 (by decide) (by decide) pc2
    wideRet (by decide) (decode76 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 72 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 76 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 76] := by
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
  [rd e 0 (a.event+48),rd e 4 (a.rows+16),quiet e 8,quiet e 12,
   rd e 16 a.rows,quiet e 20,quiet e 24,rd e 28 (a.rows+8),
   quiet e 32,quiet e 36,quiet e 40,rd e 44 (a.event+72),
   quiet e 48,quiet e 52,quiet e 56,quiet e 60,
   wr e 64 (a.rows+8),wr e 68 a.out,quiet e 72,quiet e 76]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q




private theorem aluStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 80) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 10)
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
  have input : s0.reg 10 = addr a.event := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by


    have out : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
    have rows : e.cpu.reg 11 = addr a.rows := h.argRegs 1 (by simp [argsList])
    have win (off : Nat) (bound : off+8 ≤ 24) : RAMWindow (addr (a.rows+off)) 8 := by
      rw [show addr (a.rows+off) = addr a.rows + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset bound
    have evt (off : Nat) (bound : off+8 ≤ 80) : RAMWindow (addr (a.event+off)) 8 := by
      rw [show addr (a.event+off) = addr a.event + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset bound
    let data := word m (a.event+48)
    let stored := word m (a.rows+16)
    let topic := word m a.rows
    let state := word m (a.rows+8)
    let code := word m (a.event+72)
    let live := matched data stored topic state
    let ok := live &&& z code
    refine putStep ha H0 (readAt 5 10 48) (by decide) (by decide) (by decide)
      (decode0 _ H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 48 (a.event+48) (by rw [input];exact (BitVec.ofNat_add ..).symm)
        (he.eventSub (off := 48) (by decide)) (he.eventAlign (off := 48) (by decide)) (evt 48 (by decide))
        (fun _ hp => allowEvent (by decide : 48+8 ≤ 80) hp) (u64At m (a.event+48)) (by rw [mem0])) _ ?_
    intro m1 s1 H1 M1 R1_5 keep1
    have mem1 := M1.trans mem0
    have R1_10 : s1.reg 10 = (addr a.event) := (keep1 _ (by decide)).trans input
    have ptr1 : s1.reg 11 = addr a.rows := (H1.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rows
    refine putStep ha H1 (readAt 6 11 16) (by decide) (by decide) (by decide)
      (decode4 _ H1.board) rfl 6 (by decide) _ _
      (loadField ha H1 6 11 16 (a.rows+16) (by rw [ptr1];exact (BitVec.ofNat_add ..).symm)
        (he.sub (off := 16) (by decide)) (he.align (off := 16) (by decide)) (win 16 (by decide))
        (fun _ hp => allowRead (by decide : 16+8 ≤ 24) hp) (u64At m (a.rows+16)) (by rw [mem1])) _ ?_
    intro m2 s2 H2 M2 R2_6 keep2
    have mem2 := M2.trans mem1
    have R2_10 : s2.reg 10 = (addr a.event) := (keep2 _ (by decide)).trans R1_10
    have R2_5 : s2.reg 5 = (data) := (keep2 _ (by decide)).trans R1_5
    refine aluStep ha H2 (alu 6 6 5 .SUB) (by decide) (by decide) (by decide)
      (decode8 _ H2.board) rfl 6 (by decide) (stored - data)
      (retireSUB _ s2 H2.agree H2.board 6 6 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s2 4) 6 (s2.reg 6 - s2.reg 5) = _
      rw [R2_6,R2_5] <;> rfl
    intro m3 s3 H3 M3 R3_6 keep3
    have mem3 := M3.trans mem2
    have R3_10 : s3.reg 10 = (addr a.event) := (keep3 _ (by decide)).trans R2_10
    have R3_5 : s3.reg 5 = (data) := (keep3 _ (by decide)).trans R2_5
    refine aluStep ha H3 (immediate 6 6 1 .SLTIU) (by decide) (by decide) (by decide)
      (decode12 _ H3.board) rfl 6 (by decide) (z (stored-data))
      (retireSLTIU _ s3 H3.agree H3.board 6 6 1) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s3 4) 6 (if (s3.reg 6).toNat < 1 then 1 else 0) = _
      rw [R3_6] <;> rfl
    intro m4 s4 H4 M4 R4_6 keep4
    have mem4 := M4.trans mem3
    have R4_10 : s4.reg 10 = (addr a.event) := (keep4 _ (by decide)).trans R3_10
    have ptr4 : s4.reg 11 = addr a.rows := (H4.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rows
    refine putStep ha H4 (readAt 5 11 0) (by decide) (by decide) (by decide)
      (decode16 _ H4.board) rfl 5 (by decide) _ _
      (loadField ha H4 5 11 0 a.rows (by rw [ptr4];exact (BitVec.ofNat_add ..).symm)
        (he.sub (off := 0) (by decide)) (he.align (off := 0) (by decide)) (win 0 (by decide))
        (fun _ hp => allowRead (by decide : 0+8 ≤ 24) hp) (u64At m a.rows) (by rw [mem4])) _ ?_
    intro m5 s5 H5 M5 R5_5 keep5
    have mem5 := M5.trans mem4
    have R5_10 : s5.reg 10 = (addr a.event) := (keep5 _ (by decide)).trans R4_10
    have R5_6 : s5.reg 6 = (z (stored-data)) := (keep5 _ (by decide)).trans R4_6
    refine aluStep ha H5 (alu 5 0 5 .SLTU) (by decide) (by decide) (by decide)
      (decode20 _ H5.board) rfl 5 (by decide) (nz topic)
      (retireSLTU _ s5 H5.agree H5.board 5 0 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s5 4) 5 (if 0 < (s5.reg 5).toNat then 1 else 0) = _
      rw [R5_5] <;> rfl
    intro m6 s6 H6 M6 R6_5 keep6
    have mem6 := M6.trans mem5
    have R6_10 : s6.reg 10 = (addr a.event) := (keep6 _ (by decide)).trans R5_10
    have R6_6 : s6.reg 6 = (z (stored-data)) := (keep6 _ (by decide)).trans R5_6
    refine aluStep ha H6 (alu 6 6 5 .AND) (by decide) (by decide) (by decide)
      (decode24 _ H6.board) rfl 6 (by decide) (z (stored-data) &&& nz topic)
      (retireAND _ s6 H6.agree H6.board 6 6 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s6 4) 6 (s6.reg 6 &&& s6.reg 5) = _
      rw [R6_6,R6_5] <;> rfl
    intro m7 s7 H7 M7 R7_6 keep7
    have mem7 := M7.trans mem6
    have R7_10 : s7.reg 10 = (addr a.event) := (keep7 _ (by decide)).trans R6_10
    have ptr7 : s7.reg 11 = addr a.rows := (H7.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rows
    refine putStep ha H7 (readAt 7 11 8) (by decide) (by decide) (by decide)
      (decode28 _ H7.board) rfl 7 (by decide) _ _
      (loadField ha H7 7 11 8 (a.rows+8) (by rw [ptr7];exact (BitVec.ofNat_add ..).symm)
        (he.sub (off := 8) (by decide)) (he.align (off := 8) (by decide)) (win 8 (by decide))
        (fun _ hp => allowRead (by decide : 8+8 ≤ 24) hp) (u64At m (a.rows+8)) (by rw [mem7])) _ ?_
    intro m8 s8 H8 M8 R8_7 keep8
    have mem8 := M8.trans mem7
    have R8_10 : s8.reg 10 = (addr a.event) := (keep8 _ (by decide)).trans R7_10
    have R8_6 : s8.reg 6 = (z (stored-data) &&& nz topic) := (keep8 _ (by decide)).trans R7_6
    refine aluStep ha H8 (addi 5 7 4094) (by decide) (by decide) (by decide)
      (decode32 _ H8.board) rfl 5 (by decide) (state + (4094#12).signExtend 64)
      (retireAddi _ s8 H8.agree H8.board 5 7 4094) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s8 4) 5 (s8.reg 7 + (4094#12).signExtend 64) = _
      rw [R8_7] <;> rfl
    intro m9 s9 H9 M9 R9_5 keep9
    have mem9 := M9.trans mem8
    have R9_10 : s9.reg 10 = (addr a.event) := (keep9 _ (by decide)).trans R8_10
    have R9_6 : s9.reg 6 = (z (stored-data) &&& nz topic) := (keep9 _ (by decide)).trans R8_6
    have R9_7 : s9.reg 7 = (state) := (keep9 _ (by decide)).trans R8_7
    refine aluStep ha H9 (immediate 5 5 1 .SLTIU) (by decide) (by decide) (by decide)
      (decode36 _ H9.board) rfl 5 (by decide) (z (state + (4094#12).signExtend 64))
      (retireSLTIU _ s9 H9.agree H9.board 5 5 1) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s9 4) 5 (if (s9.reg 5).toNat < 1 then 1 else 0) = _
      rw [R9_5] <;> rfl
    intro m10 s10 H10 M10 R10_5 keep10
    have mem10 := M10.trans mem9
    have R10_10 : s10.reg 10 = (addr a.event) := (keep10 _ (by decide)).trans R9_10
    have R10_6 : s10.reg 6 = (z (stored-data) &&& nz topic) := (keep10 _ (by decide)).trans R9_6
    have R10_7 : s10.reg 7 = (state) := (keep10 _ (by decide)).trans R9_7
    refine aluStep ha H10 (alu 6 6 5 .AND) (by decide) (by decide) (by decide)
      (decode40 _ H10.board) rfl 6 (by decide) (live)
      (retireAND _ s10 H10.agree H10.board 6 6 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s10 4) 6 (s10.reg 6 &&& s10.reg 5) = _
      rw [R10_6,R10_5] <;> rfl
    intro m11 s11 H11 M11 R11_6 keep11
    have mem11 := M11.trans mem10
    have R11_10 : s11.reg 10 = (addr a.event) := (keep11 _ (by decide)).trans R10_10
    have R11_7 : s11.reg 7 = (state) := (keep11 _ (by decide)).trans R10_7
    refine putStep ha H11 (readAt 5 10 72) (by decide) (by decide) (by decide)
      (decode44 _ H11.board) rfl 5 (by decide) _ _
      (loadField ha H11 5 10 72 (a.event+72) (by rw [R11_10];exact (BitVec.ofNat_add ..).symm)
        (he.eventSub (off := 72) (by decide)) (he.eventAlign (off := 72) (by decide)) (evt 72 (by decide))
        (fun _ hp => allowEvent (by decide : 72+8 ≤ 80) hp) (u64At m (a.event+72)) (by rw [mem11])) _ ?_
    intro m12 s12 H12 M12 R12_5 keep12
    have mem12 := M12.trans mem11
    have R12_6 : s12.reg 6 = (live) := (keep12 _ (by decide)).trans R11_6
    have R12_7 : s12.reg 7 = (state) := (keep12 _ (by decide)).trans R11_7
    refine aluStep ha H12 (immediate 5 5 1 .SLTIU) (by decide) (by decide) (by decide)
      (decode48 _ H12.board) rfl 5 (by decide) (z code)
      (retireSLTIU _ s12 H12.agree H12.board 5 5 1) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s12 4) 5 (if (s12.reg 5).toNat < 1 then 1 else 0) = _
      rw [R12_5] <;> rfl
    intro m13 s13 H13 M13 R13_5 keep13
    have mem13 := M13.trans mem12
    have R13_6 : s13.reg 6 = (live) := (keep13 _ (by decide)).trans R12_6
    have R13_7 : s13.reg 7 = (state) := (keep13 _ (by decide)).trans R12_7
    refine aluStep ha H13 (alu 5 6 5 .AND) (by decide) (by decide) (by decide)
      (decode52 _ H13.board) rfl 5 (by decide) (ok)
      (retireAND _ s13 H13.agree H13.board 5 6 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s13 4) 5 (s13.reg 6 &&& s13.reg 5) = _
      rw [R13_6,R13_5] <;> rfl
    intro m14 s14 H14 M14 R14_5 keep14
    have mem14 := M14.trans mem13
    have R14_6 : s14.reg 6 = (live) := (keep14 _ (by decide)).trans R13_6
    have R14_7 : s14.reg 7 = (state) := (keep14 _ (by decide)).trans R13_7
    refine aluStep ha H14 (alu 6 6 5 .SUB) (by decide) (by decide) (by decide)
      (decode56 _ H14.board) rfl 6 (by decide) (live - ok)
      (retireSUB _ s14 H14.agree H14.board 6 6 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s14 4) 6 (s14.reg 6 - s14.reg 5) = _
      rw [R14_6,R14_5] <;> rfl
    intro m15 s15 H15 M15 R15_6 keep15
    have mem15 := M15.trans mem14
    have R15_5 : s15.reg 5 = (ok) := (keep15 _ (by decide)).trans R14_5
    have R15_7 : s15.reg 7 = (state) := (keep15 _ (by decide)).trans R14_7
    refine aluStep ha H15 (alu 7 7 5 .SUB) (by decide) (by decide) (by decide)
      (decode60 _ H15.board) rfl 7 (by decide) (state - ok)
      (retireSUB _ s15 H15.agree H15.board 7 7 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s15 4) 7 (s15.reg 7 - s15.reg 5) = _
      rw [R15_7,R15_5] <;> rfl
    intro m16 s16 H16 M16 R16_7 keep16
    have mem16 := M16.trans mem15
    have R16_6 : s16.reg 6 = (live - ok) := (keep16 _ (by decide)).trans R15_6
    have v0 : s16.reg 7 = output m a 0 := by
      rw [R16_7,show ok = _ from acceptEq data stored topic state code];rfl
    have v1 : s16.reg 6 = output m a 1 := by
      rw [R16_6,show ok = _ from acceptEq data stored topic state code,show live = _ from liveEq data stored topic state];rfl
    have ptr : s16.reg 11 = addr a.rows := (H16.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rows
    refine storeStep ha H16 7 11 8 (by decide) (by decide) (by decide) (decode64 _ H16.board)
      (a.rows+8) (by rw [ptr];exact (BitVec.ofNat_add ..).symm)
      (he.sub (by decide)) (he.align (by decide)) (win _ (by decide))
      (fun _ hp => offsetWrite (by decide : 0 < 2) hp) _ v0 _ ?_
    intro m17 s17 H17 M17 keep17
    have f := progress (show Filled m a 0 s16.mem by rw [mem16];exact empty ..) he (by decide) M17
    have ptr' : s17.reg 12 = addr a.out :=
      (H17.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H17 6 12 0 (by decide) (by decide) (by decide) (decode68 _ H17.board)
      a.out (by rw [ptr'];exact BitVec.add_zero _) he.outFit he.outAligned ha.2.2.2.2
      (fun _ hp => .inl hp) _ ((keep17 6).trans v1) _ ?_
    intro m18 s18 H18 M18 _
    exact finish0 ha H18 ((progress f he (by decide) M18).finish he)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_pool_check_done
