import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_archive_done.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_archive_done

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeArchiveDone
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
    (ins : instruction) (room : i+4 ≤ 88) (align : i%2 = 0)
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 88) (align : i%2 = 0)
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
    (h : Filled m a n mem) (he : Entry m a) (hn : n < 5)
    (eq : mem' = store64Mem mem (addr (cell a n)) (addr (value m a n))) :
    Filled m a (n+1) mem' := by
  subst mem'
  exact h.next he hn
    ⟨valueLt m a n,(u64At_store64Mem mem _ _ (he.wordFit hn)).trans (Nat.mod_eq_of_lt (valueLt m a n))⟩
    (store64Mem_outside mem _ _ (he.wordFit hn))

private theorem earliest (x y : Addr) :
    x + ((y - x) &&& (0 - (if y.toNat < x.toNat then 1 else 0))) =
      (if x < y then x else y) := by
  by_cases h : y.toNat < x.toNat
  · rw [ite_eq_left h,ite_eq_right (show ¬x < y by rw [BitVec.lt_def];omega),
      show (0 : Addr) - 1 = BitVec.allOnes 64 by decide,BitVec.and_allOnes]
    bv_omega
  · rw [ite_eq_right h,show (0 : Addr) - 0 = 0#64 by decide,BitVec.and_zero]
    split <;> bv_omega

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 80 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 80,quiet e 84] := by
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
  have step1 := step32 ag1 bd1 updated 80 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode80 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 84 := advanceAt (s := s1) (i := 80) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 84 (by decide) (by decide) pc2
    wideRet (by decide) (decode84 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 80 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 84 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 84] := by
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
  [rd e 0 a.view,rd e 4 (a.view+8),rd e 8 (a.view+16),rd e 12 (a.view+24),
   quiet e 16,quiet e 20,quiet e 24,quiet e 28,quiet e 32,quiet e 36,quiet e 40,
   quiet e 44,quiet e 48,quiet e 52,quiet e 56,wr e 60 a.out,wr e 64 (a.out+8),
   wr e 68 (a.out+16),wr e 72 (a.out+24),wr e 76 (a.out+32),quiet e 80,quiet e 84]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q




private theorem aluStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 88) (align : i%2 = 0)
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

    let slot := addr (u64At m a.view)
    let first := addr (u64At m (a.view+8))
    let off := addr (u64At m (a.view+16))
    let len := addr (u64At m (a.view+24))
    let bit : Addr := if first.toNat < slot.toNat then 1 else 0
    have win (off : Nat) (bound : off+8 ≤ 32) : RAMWindow (addr (a.view+off)) 8 := by
      rw [show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset bound
    refine putStep ha H0 (readAt 5 10 0) (by decide) (by decide) (by decide)
      (decode0 _ H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 0 (a.view+0) (by rw [input];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 0 < 4)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+0)) (by rw [mem0])) _ ?_
    intro m1 s1 H1 M1 R1_5 keep1
    have mem1 := M1.trans mem0
    have R1_10 : s1.reg 10 = addr a.view := (keep1 _ (by decide)).trans input
    refine putStep ha H1 (readAt 6 10 8) (by decide) (by decide) (by decide)
      (decode4 _ H1.board) rfl 6 (by decide) _ _
      (loadField ha H1 6 10 8 (a.view+8) (by rw [R1_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 1 < 4)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+8)) (by rw [mem1])) _ ?_
    intro m2 s2 H2 M2 R2_6 keep2
    have mem2 := M2.trans mem1
    have R2_10 : s2.reg 10 = addr a.view := (keep2 _ (by decide)).trans R1_10
    have R2_5 : s2.reg 5 = slot := (keep2 _ (by decide)).trans R1_5
    refine putStep ha H2 (readAt 7 10 16) (by decide) (by decide) (by decide)
      (decode8 _ H2.board) rfl 7 (by decide) _ _
      (loadField ha H2 7 10 16 (a.view+16) (by rw [R2_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 2 < 4)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+16)) (by rw [mem2])) _ ?_
    intro m3 s3 H3 M3 R3_7 keep3
    have mem3 := M3.trans mem2
    have R3_10 : s3.reg 10 = addr a.view := (keep3 _ (by decide)).trans R2_10
    have R3_5 : s3.reg 5 = slot := (keep3 _ (by decide)).trans R2_5
    have R3_6 : s3.reg 6 = first := (keep3 _ (by decide)).trans R2_6
    refine putStep ha H3 (readAt 28 10 24) (by decide) (by decide) (by decide)
      (decode12 _ H3.board) rfl 28 (by decide) _ _
      (loadField ha H3 28 10 24 (a.view+24) (by rw [R3_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 3 < 4)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+24)) (by rw [mem3])) _ ?_
    intro m4 s4 H4 M4 R4_28 keep4
    have mem4 := M4.trans mem3
    have R4_5 : s4.reg 5 = slot := (keep4 _ (by decide)).trans R3_5
    have R4_6 : s4.reg 6 = first := (keep4 _ (by decide)).trans R3_6
    have R4_7 : s4.reg 7 = off := (keep4 _ (by decide)).trans R3_7
    refine aluStep ha H4 (alu 10 6 5 .SLTU) (by decide) (by decide) (by decide)
      (decode16 _ H4.board) rfl 10 (by decide) (bit)
      (retireSLTU _ s4 H4.agree H4.board 10 6 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s4 4) 10 (if (s4.reg 6).toNat < (s4.reg 5).toNat then 1 else 0) = _
      rw [R4_6,R4_5] <;> rfl
    intro m5 s5 H5 M5 R5_10 keep5
    have mem5 := M5.trans mem4
    have R5_5 : s5.reg 5 = (slot) := (keep5 _ (by decide)).trans R4_5
    have R5_6 : s5.reg 6 = (first) := (keep5 _ (by decide)).trans R4_6
    have R5_7 : s5.reg 7 = (off) := (keep5 _ (by decide)).trans R4_7
    have R5_28 : s5.reg 28 = (len) := (keep5 _ (by decide)).trans R4_28
    refine aluStep ha H5 (alu 10 0 10 .SUB) (by decide) (by decide) (by decide)
      (decode20 _ H5.board) rfl 10 (by decide) (0 - bit)
      (retireSUB _ s5 H5.agree H5.board 10 0 10) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s5 4) 10 (0 - s5.reg 10) = _
      rw [R5_10] <;> rfl
    intro m6 s6 H6 M6 R6_10 keep6
    have mem6 := M6.trans mem5
    have R6_5 : s6.reg 5 = (slot) := (keep6 _ (by decide)).trans R5_5
    have R6_6 : s6.reg 6 = (first) := (keep6 _ (by decide)).trans R5_6
    have R6_7 : s6.reg 7 = (off) := (keep6 _ (by decide)).trans R5_7
    have R6_28 : s6.reg 28 = (len) := (keep6 _ (by decide)).trans R5_28
    refine aluStep ha H6 (alu 6 6 5 .SUB) (by decide) (by decide) (by decide)
      (decode24 _ H6.board) rfl 6 (by decide) (first - slot)
      (retireSUB _ s6 H6.agree H6.board 6 6 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s6 4) 6 (s6.reg 6 - s6.reg 5) = _
      rw [R6_6,R6_5] <;> rfl
    intro m7 s7 H7 M7 R7_6 keep7
    have mem7 := M7.trans mem6
    have R7_5 : s7.reg 5 = (slot) := (keep7 _ (by decide)).trans R6_5
    have R7_7 : s7.reg 7 = (off) := (keep7 _ (by decide)).trans R6_7
    have R7_28 : s7.reg 28 = (len) := (keep7 _ (by decide)).trans R6_28
    have R7_10 : s7.reg 10 = (0 - bit) := (keep7 _ (by decide)).trans R6_10
    refine aluStep ha H7 (alu 6 6 10 .AND) (by decide) (by decide) (by decide)
      (decode28 _ H7.board) rfl 6 (by decide) ((first - slot) &&& (0 - bit))
      (retireAND _ s7 H7.agree H7.board 6 6 10) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s7 4) 6 (s7.reg 6 &&& s7.reg 10) = _
      rw [R7_6,R7_10] <;> rfl
    intro m8 s8 H8 M8 R8_6 keep8
    have mem8 := M8.trans mem7
    have R8_5 : s8.reg 5 = (slot) := (keep8 _ (by decide)).trans R7_5
    have R8_7 : s8.reg 7 = (off) := (keep8 _ (by decide)).trans R7_7
    have R8_28 : s8.reg 28 = (len) := (keep8 _ (by decide)).trans R7_28
    have R8_10 : s8.reg 10 = (0 - bit) := (keep8 _ (by decide)).trans R7_10
    refine aluStep ha H8 (alu 6 5 6 .ADD) (by decide) (by decide) (by decide)
      (decode32 _ H8.board) rfl 6 (by decide) (slot + ((first - slot) &&& (0 - bit)))
      (retireAdd _ s8 H8.agree H8.board 6 5 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s8 4) 6 (s8.reg 5 + s8.reg 6) = _
      rw [R8_5,R8_6] <;> rfl
    intro m9 s9 H9 M9 R9_6 keep9
    have mem9 := M9.trans mem8
    have R9_5 : s9.reg 5 = (slot) := (keep9 _ (by decide)).trans R8_5
    have R9_7 : s9.reg 7 = (off) := (keep9 _ (by decide)).trans R8_7
    have R9_28 : s9.reg 28 = (len) := (keep9 _ (by decide)).trans R8_28
    have R9_10 : s9.reg 10 = (0 - bit) := (keep9 _ (by decide)).trans R8_10
    refine aluStep ha H9 (shift 10 5 13 .SRLI) (by decide) (by decide) (by decide)
      (decode36 _ H9.board) rfl 10 (by decide) (slot >>> 13)
      (retireSrl _ s9 H9.agree H9.board 10 5 13) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s9 4) 10 (s9.reg 5 >>> 13) = _
      rw [R9_5] <;> rfl
    intro m10 s10 H10 M10 R10_10 keep10
    have mem10 := M10.trans mem9
    have R10_5 : s10.reg 5 = (slot) := (keep10 _ (by decide)).trans R9_5
    have R10_6 : s10.reg 6 = (slot + ((first - slot) &&& (0 - bit))) := (keep10 _ (by decide)).trans R9_6
    have R10_7 : s10.reg 7 = (off) := (keep10 _ (by decide)).trans R9_7
    have R10_28 : s10.reg 28 = (len) := (keep10 _ (by decide)).trans R9_28
    refine aluStep ha H10 (addi 28 28 87) (by decide) (by decide) (by decide)
      (decode40 _ H10.board) rfl 28 (by decide) (len + 87)
      (retireAddi _ s10 H10.agree H10.board 28 28 87) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s10 4) 28 (s10.reg 28 + 87) = _
      rw [R10_28] <;> rfl
    intro m11 s11 H11 M11 R11_28 keep11
    have mem11 := M11.trans mem10
    have R11_5 : s11.reg 5 = (slot) := (keep11 _ (by decide)).trans R10_5
    have R11_6 : s11.reg 6 = (slot + ((first - slot) &&& (0 - bit))) := (keep11 _ (by decide)).trans R10_6
    have R11_7 : s11.reg 7 = (off) := (keep11 _ (by decide)).trans R10_7
    have R11_10 : s11.reg 10 = (slot >>> 13) := (keep11 _ (by decide)).trans R10_10
    refine aluStep ha H11 (shift 28 28 3 .SRLI) (by decide) (by decide) (by decide)
      (decode44 _ H11.board) rfl 28 (by decide) ((len + 87) >>> 3)
      (retireSrl _ s11 H11.agree H11.board 28 28 3) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s11 4) 28 (s11.reg 28 >>> 3) = _
      rw [R11_28] <;> rfl
    intro m12 s12 H12 M12 R12_28 keep12
    have mem12 := M12.trans mem11
    have R12_5 : s12.reg 5 = (slot) := (keep12 _ (by decide)).trans R11_5
    have R12_6 : s12.reg 6 = (slot + ((first - slot) &&& (0 - bit))) := (keep12 _ (by decide)).trans R11_6
    have R12_7 : s12.reg 7 = (off) := (keep12 _ (by decide)).trans R11_7
    have R12_10 : s12.reg 10 = (slot >>> 13) := (keep12 _ (by decide)).trans R11_10
    refine aluStep ha H12 (shift 28 28 3 .SLLI) (by decide) (by decide) (by decide)
      (decode48 _ H12.board) rfl 28 (by decide) (((len + 87) >>> 3) <<< 3)
      (retireSll _ s12 H12.agree H12.board 28 28 3) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s12 4) 28 (s12.reg 28 <<< 3) = _
      rw [R12_28] <;> rfl
    intro m13 s13 H13 M13 R13_28 keep13
    have mem13 := M13.trans mem12
    have R13_5 : s13.reg 5 = (slot) := (keep13 _ (by decide)).trans R12_5
    have R13_6 : s13.reg 6 = (slot + ((first - slot) &&& (0 - bit))) := (keep13 _ (by decide)).trans R12_6
    have R13_7 : s13.reg 7 = (off) := (keep13 _ (by decide)).trans R12_7
    have R13_10 : s13.reg 10 = (slot >>> 13) := (keep13 _ (by decide)).trans R12_10
    refine aluStep ha H13 (alu 7 7 28 .ADD) (by decide) (by decide) (by decide)
      (decode52 _ H13.board) rfl 7 (by decide) (off + (((len + 87) >>> 3) <<< 3))
      (retireAdd _ s13 H13.agree H13.board 7 7 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s13 4) 7 (s13.reg 7 + s13.reg 28) = _
      rw [R13_7,R13_28] <;> rfl
    intro m14 s14 H14 M14 R14_7 keep14
    have mem14 := M14.trans mem13
    have R14_5 : s14.reg 5 = (slot) := (keep14 _ (by decide)).trans R13_5
    have R14_6 : s14.reg 6 = (slot + ((first - slot) &&& (0 - bit))) := (keep14 _ (by decide)).trans R13_6
    have R14_28 : s14.reg 28 = (((len + 87) >>> 3) <<< 3) := (keep14 _ (by decide)).trans R13_28
    have R14_10 : s14.reg 10 = (slot >>> 13) := (keep14 _ (by decide)).trans R13_10
    refine aluStep ha H14 (addi 28 0 0) (by decide) (by decide) (by decide)
      (decode56 _ H14.board) rfl 28 (by decide) (0)
      (retireAddi _ s14 H14.agree H14.board 28 0 0) ?_ rfl _ ?_
    · rfl
    intro m15 s15 H15 M15 R15_28 keep15
    have mem15 := M15.trans mem14
    have R15_5 : s15.reg 5 = (slot) := (keep15 _ (by decide)).trans R14_5
    have R15_6 : s15.reg 6 = (slot + ((first - slot) &&& (0 - bit))) := (keep15 _ (by decide)).trans R14_6
    have R15_7 : s15.reg 7 = (off + (((len + 87) >>> 3) <<< 3)) := (keep15 _ (by decide)).trans R14_7
    have R15_10 : s15.reg 10 = (slot >>> 13) := (keep15 _ (by decide)).trans R14_10
    have ptr : s15.reg 11 = addr a.out :=
      (H15.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    have dst (i : Nat) (bound : i+8 ≤ 40) : RAMWindow (addr (a.out + i)) 8 := by
      rw [show addr (a.out + i) = addr a.out + addr i from BitVec.ofNat_add ..]
      exact ha.2.2.2.offset bound
    have f15 : Filled m a 0 s15.mem := by rw [mem15];exact empty ..
    have V15 : s15.reg 5 = addr (value m a 0) := by
      rw [R15_5]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition,bit,slot,first,off,len]
    refine storeStep ha H15 5 11 0 (by decide) (by decide) (by decide) (decode60 _ H15.board)
      (a.out+0) (by rw [ptr];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 0 < 5)) (he.wordAligned 0) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 0 < 5) hp) _ V15 _ ?_
    intro m16 s16 H16 M16 keep16
    have f16 := progress f15 he (by decide) M16
    have V16 : s16.reg 6 = addr (value m a 1) := by
      rw [keep16,R15_6]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition,bit,slot,first,off,len]
      exact earliest _ _
    refine storeStep ha H16 6 11 8 (by decide) (by decide) (by decide) (decode64 _ H16.board)
      (a.out+8) (by rw [keep16,ptr];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 1 < 5)) (he.wordAligned 1) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 1 < 5) hp) _ V16 _ ?_
    intro m17 s17 H17 M17 keep17
    have f17 := progress f16 he (by decide) M17
    have V17 : s17.reg 10 = addr (value m a 2) := by
      rw [keep17,keep16,R15_10]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition,bit,slot,first,off,len]
    refine storeStep ha H17 10 11 16 (by decide) (by decide) (by decide) (decode68 _ H17.board)
      (a.out+16) (by rw [keep17,keep16,ptr];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 2 < 5)) (he.wordAligned 2) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 2 < 5) hp) _ V17 _ ?_
    intro m18 s18 H18 M18 keep18
    have f18 := progress f17 he (by decide) M18
    have V18 : s18.reg 7 = addr (value m a 3) := by
      rw [keep18,keep17,keep16,R15_7]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition,bit,slot,first,off,len]
      exact congrArg (fun v => off + v) (BitVec.shiftLeft_ushiftRight (n := 3) (x := len+87))
    refine storeStep ha H18 7 11 24 (by decide) (by decide) (by decide) (decode72 _ H18.board)
      (a.out+24) (by rw [keep18,keep17,keep16,ptr];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 3 < 5)) (he.wordAligned 3) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 3 < 5) hp) _ V18 _ ?_
    intro m19 s19 H19 M19 keep19
    have f19 := progress f18 he (by decide) M19
    have V19 : s19.reg 28 = addr (value m a 4) := by
      rw [keep19,keep18,keep17,keep16,R15_28]
      simp only [addr,value,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition,bit,slot,first,off,len]
    refine storeStep ha H19 28 11 32 (by decide) (by decide) (by decide) (decode76 _ H19.board)
      (a.out+32) (by rw [keep19,keep18,keep17,keep16,ptr];exact (BitVec.ofNat_add ..).symm)
      (he.wordFit (by decide : 4 < 5)) (he.wordAligned 4) (dst _ (by decide))
      (fun _ hp => offsetWrite (by decide : 4 < 5) hp) _ V19 _ ?_
    intro m20 s20 H20 M20 keep20
    have f20 := progress f19 he (by decide) M20
    exact finish0 ha H20 (f20.finish he)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_archive_done
