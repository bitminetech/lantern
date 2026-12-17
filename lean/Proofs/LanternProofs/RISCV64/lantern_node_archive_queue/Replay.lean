import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_archive_queue.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_archive_queue

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeArchiveQueue
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSll retireSrl)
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
    (ins : instruction) (room : i+4 ≤ 124) (align : i%2 = 0)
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 124) (align : i%2 = 0)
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
    (h : Filled m a n mem) (he : Entry m a) (hn : n < 13)
    (eq : mem' = store64Mem mem (addr (cell a n)) (addr (value m a n))) :
    Filled m a (n+1) mem' := by
  subst mem'
  exact h.next he hn
    ⟨valueLt m a n,(u64At_store64Mem mem _ _ (he.wordFit hn)).trans (Nat.mod_eq_of_lt (valueLt m a n))⟩
    (store64Mem_outside mem _ _ (he.wordFit hn))

private def zeroBit (x : Addr) : Addr := if x.toNat < 1 then 1 else 0
private def nz (x : Addr) : Addr := if 0 < x.toNat then 1 else 0

private theorem mask (x y z : Addr) :
    z &&& (0 - zeroBit (y ^^^ x)) = (if x = y then z else 0) := by
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl,BitVec.xor_self,show (0 : Addr) - zeroBit 0#64 = BitVec.allOnes 64 by decide,BitVec.and_allOnes]
  have ne : ¬ (y ^^^ x).toNat < 1 := by
    intro bad
    have eq : y ^^^ x = 0#64 := BitVec.eq_of_toNat_eq (show (y ^^^ x).toNat = 0 by omega)
    exact h (BitVec.xor_eq_zero_iff.mp eq).symm
  rw [ite_eq_right h,zeroBit,ite_eq_right ne,show (0 : Addr) - 0 = 0#64 by decide,BitVec.and_zero] <;> rfl

private theorem kind (v : Addr) : nz v + 4 = if v = 0 then 4 else 5 := by
  by_cases h : v = 0
  · subst v;decide
  have pos := Nat.pos_of_ne_zero (show v.toNat ≠ 0 from fun e => h (BitVec.eq_of_toNat_eq e))
  rw [nz,ite_eq_left pos,ite_eq_right h]
  decide

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 116 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 116,quiet e 120] := by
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
  have step1 := step32 ag1 bd1 updated 116 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode116 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 120 := advanceAt (s := s1) (i := 116) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 120 (by decide) (by decide) pc2
    wideRet (by decide) (decode120 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 116 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 120 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 120] := by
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
  [rd e 0 (a.view+0),rd e 4 (a.view+8),rd e 8 (a.view+16),rd e 12 (a.view+24),
   wr e 16 (a.out+0),quiet e 20,quiet e 24,quiet e 28,
   quiet e 32,quiet e 36,wr e 40 (a.out+8),wr e 44 (a.out+16),
   quiet e 48,quiet e 52,wr e 56 (a.out+24),wr e 60 (a.out+32),
   quiet e 64,wr e 68 (a.out+40),rd e 72 (a.view+32),wr e 76 (a.out+48),
   rd e 80 (a.view+40),wr e 84 (a.out+56),rd e 88 (a.view+48),wr e 92 (a.out+64),
   rd e 96 (a.view+56),wr e 100 (a.out+72),wr e 104 (a.out+80),wr e 108 (a.out+88),
   wr e 112 (a.out+96),quiet e 116,quiet e 120]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q




private theorem aluStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 124) (align : i%2 = 0)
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
  have input : s0.reg 10 = addr a.view := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by

    have out : e.cpu.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])

    have win (off : Nat) (bound : off+8 ≤ 64) : RAMWindow (addr (a.view+off)) 8 := by
      rw [show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset bound
    have dst (i : Nat) (bound : i+8 ≤ 104) : RAMWindow (addr (a.out + i)) 8 := by
      rw [show addr (a.out + i) = addr a.out + addr i from BitVec.ofNat_add ..]
      exact ha.2.2.2.offset bound
    have f0 : Filled m a 0 s0.mem := by rw [mem0];exact empty ..
    have R0_10 := input
    refine putStep ha H0 (readAt 5 10 0) (by decide) (by decide) (by decide)
      (decode0 _ H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 0 (a.view+0) (by rw [R0_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 0 < 8)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+0)) (f0.input he (by decide : 0 < 8))) _ ?_
    intro m1 s1 H1 M1 R1_5 keep1
    have f1 : Filled m a 0 s1.mem := by rw [M1];exact f0
    have R1_10 : s1.reg 10 = (addr a.view) := (keep1 _ (by decide)).trans R0_10
    refine putStep ha H1 (readAt 6 10 8) (by decide) (by decide) (by decide)
      (decode4 _ H1.board) rfl 6 (by decide) _ _
      (loadField ha H1 6 10 8 (a.view+8) (by rw [R1_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 1 < 8)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+8)) (f1.input he (by decide : 1 < 8))) _ ?_
    intro m2 s2 H2 M2 R2_6 keep2
    have f2 : Filled m a 0 s2.mem := by rw [M2];exact f1
    have R2_10 : s2.reg 10 = (addr a.view) := (keep2 _ (by decide)).trans R1_10
    have R2_5 : s2.reg 5 = (word m a 0) := (keep2 _ (by decide)).trans R1_5
    refine putStep ha H2 (readAt 7 10 16) (by decide) (by decide) (by decide)
      (decode8 _ H2.board) rfl 7 (by decide) _ _
      (loadField ha H2 7 10 16 (a.view+16) (by rw [R2_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 2 < 8)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+16)) (f2.input he (by decide : 2 < 8))) _ ?_
    intro m3 s3 H3 M3 R3_7 keep3
    have f3 : Filled m a 0 s3.mem := by rw [M3];exact f2
    have R3_10 : s3.reg 10 = (addr a.view) := (keep3 _ (by decide)).trans R2_10
    have R3_5 : s3.reg 5 = (word m a 0) := (keep3 _ (by decide)).trans R2_5
    have R3_6 : s3.reg 6 = (word m a 1) := (keep3 _ (by decide)).trans R2_6
    refine putStep ha H3 (readAt 28 10 24) (by decide) (by decide) (by decide)
      (decode12 _ H3.board) rfl 28 (by decide) _ _
      (loadField ha H3 28 10 24 (a.view+24) (by rw [R3_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 3 < 8)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+24)) (f3.input he (by decide : 3 < 8))) _ ?_
    intro m4 s4 H4 M4 R4_28 keep4
    have f4 : Filled m a 0 s4.mem := by rw [M4];exact f3
    have R4_10 : s4.reg 10 = (addr a.view) := (keep4 _ (by decide)).trans R3_10
    have R4_5 : s4.reg 5 = (word m a 0) := (keep4 _ (by decide)).trans R3_5
    have R4_6 : s4.reg 6 = (word m a 1) := (keep4 _ (by decide)).trans R3_6
    have R4_7 : s4.reg 7 = (word m a 2) := (keep4 _ (by decide)).trans R3_7
    have V4 : s4.reg 6 = addr (value m a 0) := by
      rw [R4_6]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr4 : s4.reg 11 = addr a.out :=
      (H4.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H4 6 11 0 (by decide) (by decide) (by decide) (decode16 _ H4.board)
      (a.out+0) (by rw [ptr4];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 0 < 13)) (he.wordAligned 0) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 0 < 13) hp) _ V4 _ ?_
    intro m5 s5 H5 M5 keep5
    have f5 := progress f4 he (by decide) M5
    have R5_10 : s5.reg 10 = (addr a.view) := (keep5 _).trans R4_10
    have R5_5 : s5.reg 5 = (word m a 0) := (keep5 _).trans R4_5
    have R5_7 : s5.reg 7 = (word m a 2) := (keep5 _).trans R4_7
    have R5_28 : s5.reg 28 = (word m a 3) := (keep5 _).trans R4_28
    refine aluStep ha H5 (shift 6 5 13 .SRLI) (by decide) (by decide) (by decide)
      (decode20 _ H5.board) rfl 6 (by decide) (segment m a)
      (retireSrl _ s5 H5.agree H5.board 6 5 13) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s5 4) 6 (s5.reg 5 >>> 13) = _
      rw [R5_5] <;> rfl
    intro m6 s6 H6 M6 R6_6 keep6
    have f6 : Filled m a 1 s6.mem := by rw [M6];exact f5
    have R6_10 : s6.reg 10 = (addr a.view) := (keep6 _ (by decide)).trans R5_10
    have R6_5 : s6.reg 5 = (word m a 0) := (keep6 _ (by decide)).trans R5_5
    have R6_7 : s6.reg 7 = (word m a 2) := (keep6 _ (by decide)).trans R5_7
    have R6_28 : s6.reg 28 = (word m a 3) := (keep6 _ (by decide)).trans R5_28
    refine aluStep ha H6 (alu 7 7 6 .XOR) (by decide) (by decide) (by decide)
      (decode24 _ H6.board) rfl 7 (by decide) (word m a 2 ^^^ segment m a)
      (retireXOR _ s6 H6.agree H6.board 7 7 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s6 4) 7 (s6.reg 7 ^^^ s6.reg 6) = _
      rw [R6_7,R6_6] <;> rfl
    intro m7 s7 H7 M7 R7_7 keep7
    have f7 : Filled m a 1 s7.mem := by rw [M7];exact f6
    have R7_10 : s7.reg 10 = (addr a.view) := (keep7 _ (by decide)).trans R6_10
    have R7_5 : s7.reg 5 = (word m a 0) := (keep7 _ (by decide)).trans R6_5
    have R7_28 : s7.reg 28 = (word m a 3) := (keep7 _ (by decide)).trans R6_28
    have R7_6 : s7.reg 6 = (segment m a) := (keep7 _ (by decide)).trans R6_6
    refine aluStep ha H7 (immediate 7 7 1 .SLTIU) (by decide) (by decide) (by decide)
      (decode28 _ H7.board) rfl 7 (by decide) (zeroBit (word m a 2 ^^^ segment m a))
      (retireSLTIU _ s7 H7.agree H7.board 7 7 1) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s7 4) 7 (zeroBit (s7.reg 7)) = _
      rw [R7_7] <;> rfl
    intro m8 s8 H8 M8 R8_7 keep8
    have f8 : Filled m a 1 s8.mem := by rw [M8];exact f7
    have R8_10 : s8.reg 10 = (addr a.view) := (keep8 _ (by decide)).trans R7_10
    have R8_5 : s8.reg 5 = (word m a 0) := (keep8 _ (by decide)).trans R7_5
    have R8_28 : s8.reg 28 = (word m a 3) := (keep8 _ (by decide)).trans R7_28
    have R8_6 : s8.reg 6 = (segment m a) := (keep8 _ (by decide)).trans R7_6
    refine aluStep ha H8 (alu 7 0 7 .SUB) (by decide) (by decide) (by decide)
      (decode32 _ H8.board) rfl 7 (by decide) (0 - zeroBit (word m a 2 ^^^ segment m a))
      (retireSUB _ s8 H8.agree H8.board 7 0 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s8 4) 7 (0 - s8.reg 7) = _
      rw [R8_7] <;> rfl
    intro m9 s9 H9 M9 R9_7 keep9
    have f9 : Filled m a 1 s9.mem := by rw [M9];exact f8
    have R9_10 : s9.reg 10 = (addr a.view) := (keep9 _ (by decide)).trans R8_10
    have R9_5 : s9.reg 5 = (word m a 0) := (keep9 _ (by decide)).trans R8_5
    have R9_28 : s9.reg 28 = (word m a 3) := (keep9 _ (by decide)).trans R8_28
    have R9_6 : s9.reg 6 = (segment m a) := (keep9 _ (by decide)).trans R8_6
    refine aluStep ha H9 (alu 28 28 7 .AND) (by decide) (by decide) (by decide)
      (decode36 _ H9.board) rfl 28 (by decide) (offset m a)
      (retireAND _ s9 H9.agree H9.board 28 28 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s9 4) 28 (s9.reg 28 &&& s9.reg 7) = _
      rw [R9_28,R9_7,mask] <;> rfl
    intro m10 s10 H10 M10 R10_28 keep10
    have f10 : Filled m a 1 s10.mem := by rw [M10];exact f9
    have R10_10 : s10.reg 10 = (addr a.view) := (keep10 _ (by decide)).trans R9_10
    have R10_5 : s10.reg 5 = (word m a 0) := (keep10 _ (by decide)).trans R9_5
    have R10_7 : s10.reg 7 = (0 - zeroBit (word m a 2 ^^^ segment m a)) := (keep10 _ (by decide)).trans R9_7
    have R10_6 : s10.reg 6 = (segment m a) := (keep10 _ (by decide)).trans R9_6
    have V10 : s10.reg 6 = addr (value m a 1) := by
      rw [R10_6]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr10 : s10.reg 11 = addr a.out :=
      (H10.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H10 6 11 8 (by decide) (by decide) (by decide) (decode40 _ H10.board)
      (a.out+8) (by rw [ptr10];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 1 < 13)) (he.wordAligned 1) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 1 < 13) hp) _ V10 _ ?_
    intro m11 s11 H11 M11 keep11
    have f11 := progress f10 he (by decide) M11
    have R11_10 : s11.reg 10 = (addr a.view) := (keep11 _).trans R10_10
    have R11_5 : s11.reg 5 = (word m a 0) := (keep11 _).trans R10_5
    have R11_7 : s11.reg 7 = (0 - zeroBit (word m a 2 ^^^ segment m a)) := (keep11 _).trans R10_7
    have R11_28 : s11.reg 28 = (offset m a) := (keep11 _).trans R10_28
    have V11 : s11.reg 28 = addr (value m a 2) := by
      rw [R11_28]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr11 : s11.reg 11 = addr a.out :=
      (H11.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H11 28 11 16 (by decide) (by decide) (by decide) (decode44 _ H11.board)
      (a.out+16) (by rw [ptr11];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 2 < 13)) (he.wordAligned 2) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 2 < 13) hp) _ V11 _ ?_
    intro m12 s12 H12 M12 keep12
    have f12 := progress f11 he (by decide) M12
    have R12_10 : s12.reg 10 = (addr a.view) := (keep12 _).trans R11_10
    have R12_5 : s12.reg 5 = (word m a 0) := (keep12 _).trans R11_5
    have R12_7 : s12.reg 7 = (0 - zeroBit (word m a 2 ^^^ segment m a)) := (keep12 _).trans R11_7
    have R12_28 : s12.reg 28 = (offset m a) := (keep12 _).trans R11_28
    refine aluStep ha H12 (alu 7 0 28 .SLTU) (by decide) (by decide) (by decide)
      (decode48 _ H12.board) rfl 7 (by decide) (nz (offset m a))
      (retireSLTU _ s12 H12.agree H12.board 7 0 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s12 4) 7 (nz (s12.reg 28)) = _
      rw [R12_28] <;> rfl
    intro m13 s13 H13 M13 R13_7 keep13
    have f13 : Filled m a 3 s13.mem := by rw [M13];exact f12
    have R13_10 : s13.reg 10 = (addr a.view) := (keep13 _ (by decide)).trans R12_10
    have R13_5 : s13.reg 5 = (word m a 0) := (keep13 _ (by decide)).trans R12_5
    have R13_28 : s13.reg 28 = (offset m a) := (keep13 _ (by decide)).trans R12_28
    refine aluStep ha H13 (addi 7 7 4) (by decide) (by decide) (by decide)
      (decode52 _ H13.board) rfl 7 (by decide) (transition m a 3)
      (retireAddi _ s13 H13.agree H13.board 7 7 4) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s13 4) 7 (s13.reg 7 + 4) = _
      rw [R13_7,kind] <;> rfl
    intro m14 s14 H14 M14 R14_7 keep14
    have f14 : Filled m a 3 s14.mem := by rw [M14];exact f13
    have R14_10 : s14.reg 10 = (addr a.view) := (keep14 _ (by decide)).trans R13_10
    have R14_5 : s14.reg 5 = (word m a 0) := (keep14 _ (by decide)).trans R13_5
    have V14 : s14.reg 7 = addr (value m a 3) := by
      rw [R14_7]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr14 : s14.reg 11 = addr a.out :=
      (H14.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H14 7 11 24 (by decide) (by decide) (by decide) (decode56 _ H14.board)
      (a.out+24) (by rw [ptr14];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 3 < 13)) (he.wordAligned 3) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 3 < 13) hp) _ V14 _ ?_
    intro m15 s15 H15 M15 keep15
    have f15 := progress f14 he (by decide) M15
    have R15_10 : s15.reg 10 = (addr a.view) := (keep15 _).trans R14_10
    have R15_5 : s15.reg 5 = (word m a 0) := (keep15 _).trans R14_5
    have V15 : s15.reg 5 = addr (value m a 4) := by
      rw [R15_5]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr15 : s15.reg 11 = addr a.out :=
      (H15.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H15 5 11 32 (by decide) (by decide) (by decide) (decode60 _ H15.board)
      (a.out+32) (by rw [ptr15];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 4 < 13)) (he.wordAligned 4) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 4 < 13) hp) _ V15 _ ?_
    intro m16 s16 H16 M16 keep16
    have f16 := progress f15 he (by decide) M16
    have R16_10 : s16.reg 10 = (addr a.view) := (keep16 _).trans R15_10
    refine aluStep ha H16 (addi 6 0 0) (by decide) (by decide) (by decide)
      (decode64 _ H16.board) rfl 6 (by decide) (0)
      (retireAddi _ s16 H16.agree H16.board 6 0 0) ?_ rfl _ ?_
    · rfl
    intro m17 s17 H17 M17 R17_6 keep17
    have f17 : Filled m a 5 s17.mem := by rw [M17];exact f16
    have R17_10 : s17.reg 10 = (addr a.view) := (keep17 _ (by decide)).trans R16_10
    have V17 : s17.reg 6 = addr (value m a 5) := by
      rw [R17_6]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr17 : s17.reg 11 = addr a.out :=
      (H17.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H17 6 11 40 (by decide) (by decide) (by decide) (decode68 _ H17.board)
      (a.out+40) (by rw [ptr17];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 5 < 13)) (he.wordAligned 5) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 5 < 13) hp) _ V17 _ ?_
    intro m18 s18 H18 M18 keep18
    have f18 := progress f17 he (by decide) M18
    have R18_10 : s18.reg 10 = (addr a.view) := (keep18 _).trans R17_10
    have R18_6 : s18.reg 6 = (0) := (keep18 _).trans R17_6
    refine putStep ha H18 (readAt 5 10 32) (by decide) (by decide) (by decide)
      (decode72 _ H18.board) rfl 5 (by decide) _ _
      (loadField ha H18 5 10 32 (a.view+32) (by rw [R18_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 4 < 8)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+32)) (f18.input he (by decide : 4 < 8))) _ ?_
    intro m19 s19 H19 M19 R19_5 keep19
    have f19 : Filled m a 6 s19.mem := by rw [M19];exact f18
    have R19_10 : s19.reg 10 = (addr a.view) := (keep19 _ (by decide)).trans R18_10
    have R19_6 : s19.reg 6 = (0) := (keep19 _ (by decide)).trans R18_6
    have V19 : s19.reg 5 = addr (value m a 6) := by
      rw [R19_5]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr19 : s19.reg 11 = addr a.out :=
      (H19.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H19 5 11 48 (by decide) (by decide) (by decide) (decode76 _ H19.board)
      (a.out+48) (by rw [ptr19];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 6 < 13)) (he.wordAligned 6) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 6 < 13) hp) _ V19 _ ?_
    intro m20 s20 H20 M20 keep20
    have f20 := progress f19 he (by decide) M20
    have R20_10 : s20.reg 10 = (addr a.view) := (keep20 _).trans R19_10
    have R20_6 : s20.reg 6 = (0) := (keep20 _).trans R19_6
    refine putStep ha H20 (readAt 5 10 40) (by decide) (by decide) (by decide)
      (decode80 _ H20.board) rfl 5 (by decide) _ _
      (loadField ha H20 5 10 40 (a.view+40) (by rw [R20_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 5 < 8)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+40)) (f20.input he (by decide : 5 < 8))) _ ?_
    intro m21 s21 H21 M21 R21_5 keep21
    have f21 : Filled m a 7 s21.mem := by rw [M21];exact f20
    have R21_10 : s21.reg 10 = (addr a.view) := (keep21 _ (by decide)).trans R20_10
    have R21_6 : s21.reg 6 = (0) := (keep21 _ (by decide)).trans R20_6
    have V21 : s21.reg 5 = addr (value m a 7) := by
      rw [R21_5]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr21 : s21.reg 11 = addr a.out :=
      (H21.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H21 5 11 56 (by decide) (by decide) (by decide) (decode84 _ H21.board)
      (a.out+56) (by rw [ptr21];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 7 < 13)) (he.wordAligned 7) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 7 < 13) hp) _ V21 _ ?_
    intro m22 s22 H22 M22 keep22
    have f22 := progress f21 he (by decide) M22
    have R22_10 : s22.reg 10 = (addr a.view) := (keep22 _).trans R21_10
    have R22_6 : s22.reg 6 = (0) := (keep22 _).trans R21_6
    refine putStep ha H22 (readAt 5 10 48) (by decide) (by decide) (by decide)
      (decode88 _ H22.board) rfl 5 (by decide) _ _
      (loadField ha H22 5 10 48 (a.view+48) (by rw [R22_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 6 < 8)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+48)) (f22.input he (by decide : 6 < 8))) _ ?_
    intro m23 s23 H23 M23 R23_5 keep23
    have f23 : Filled m a 8 s23.mem := by rw [M23];exact f22
    have R23_10 : s23.reg 10 = (addr a.view) := (keep23 _ (by decide)).trans R22_10
    have R23_6 : s23.reg 6 = (0) := (keep23 _ (by decide)).trans R22_6
    have V23 : s23.reg 5 = addr (value m a 8) := by
      rw [R23_5]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr23 : s23.reg 11 = addr a.out :=
      (H23.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H23 5 11 64 (by decide) (by decide) (by decide) (decode92 _ H23.board)
      (a.out+64) (by rw [ptr23];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 8 < 13)) (he.wordAligned 8) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 8 < 13) hp) _ V23 _ ?_
    intro m24 s24 H24 M24 keep24
    have f24 := progress f23 he (by decide) M24
    have R24_10 : s24.reg 10 = (addr a.view) := (keep24 _).trans R23_10
    have R24_6 : s24.reg 6 = (0) := (keep24 _).trans R23_6
    refine putStep ha H24 (readAt 5 10 56) (by decide) (by decide) (by decide)
      (decode96 _ H24.board) rfl 5 (by decide) _ _
      (loadField ha H24 5 10 56 (a.view+56) (by rw [R24_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 7 < 8)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+56)) (f24.input he (by decide : 7 < 8))) _ ?_
    intro m25 s25 H25 M25 R25_5 keep25
    have f25 : Filled m a 9 s25.mem := by rw [M25];exact f24
    have R25_10 : s25.reg 10 = (addr a.view) := (keep25 _ (by decide)).trans R24_10
    have R25_6 : s25.reg 6 = (0) := (keep25 _ (by decide)).trans R24_6
    have V25 : s25.reg 5 = addr (value m a 9) := by
      rw [R25_5]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr25 : s25.reg 11 = addr a.out :=
      (H25.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H25 5 11 72 (by decide) (by decide) (by decide) (decode100 _ H25.board)
      (a.out+72) (by rw [ptr25];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 9 < 13)) (he.wordAligned 9) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 9 < 13) hp) _ V25 _ ?_
    intro m26 s26 H26 M26 keep26
    have f26 := progress f25 he (by decide) M26
    have R26_10 : s26.reg 10 = (addr a.view) := (keep26 _).trans R25_10
    have R26_6 : s26.reg 6 = (0) := (keep26 _).trans R25_6
    have V26 : s26.reg 6 = addr (value m a 10) := by
      rw [R26_6]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr26 : s26.reg 11 = addr a.out :=
      (H26.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H26 6 11 80 (by decide) (by decide) (by decide) (decode104 _ H26.board)
      (a.out+80) (by rw [ptr26];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 10 < 13)) (he.wordAligned 10) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 10 < 13) hp) _ V26 _ ?_
    intro m27 s27 H27 M27 keep27
    have f27 := progress f26 he (by decide) M27
    have R27_10 : s27.reg 10 = (addr a.view) := (keep27 _).trans R26_10
    have R27_6 : s27.reg 6 = (0) := (keep27 _).trans R26_6
    have V27 : s27.reg 6 = addr (value m a 11) := by
      rw [R27_6]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr27 : s27.reg 11 = addr a.out :=
      (H27.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H27 6 11 88 (by decide) (by decide) (by decide) (decode108 _ H27.board)
      (a.out+88) (by rw [ptr27];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 11 < 13)) (he.wordAligned 11) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 11 < 13) hp) _ V27 _ ?_
    intro m28 s28 H28 M28 keep28
    have f28 := progress f27 he (by decide) M28
    have R28_10 : s28.reg 10 = (addr a.view) := (keep28 _).trans R27_10
    have R28_6 : s28.reg 6 = (0) := (keep28 _).trans R27_6
    have V28 : s28.reg 6 = addr (value m a 12) := by
      rw [R28_6]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
    have ptr28 : s28.reg 11 = addr a.out :=
      (H28.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H28 6 11 96 (by decide) (by decide) (by decide) (decode112 _ H28.board)
      (a.out+96) (by rw [ptr28];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 12 < 13)) (he.wordAligned 12) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 12 < 13) hp) _ V28 _ ?_
    intro m29 s29 H29 M29 keep29
    have f29 := progress f28 he (by decide) M29
    have R29_10 : s29.reg 10 = (addr a.view) := (keep29 _).trans R28_10
    have R29_6 : s29.reg 6 = (0) := (keep29 _).trans R28_6
    exact finish0 ha H29 (f29.finish he)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_archive_queue
