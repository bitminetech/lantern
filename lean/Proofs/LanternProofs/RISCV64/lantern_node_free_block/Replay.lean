import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_free_block.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_free_block

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeFreeBlock
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 80000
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
    (ins : instruction) (room : i+4 ≤ 76) (align : i%2 = 0)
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 76) (align : i%2 = 0)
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

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 68 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 68,quiet e 72] := by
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
  have step1 := step32 ag1 bd1 updated 68 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode68 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 72 := advanceAt (s := s1) (i := 68) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 72 (by decide) (by decide) pc2
    wideRet (by decide) (decode72 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 68 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 72 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 72] := by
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
  [rd e 0 (a.view+72),
   wr e 4 a.out,
   quiet e 8,
   wr e 12 (a.view+0),
   wr e 16 (a.view+8),
   wr e 20 (a.view+16),
   wr e 24 (a.view+24),
   wr e 28 (a.view+32),
   wr e 32 (a.view+40),
   wr e 36 (a.view+48),
   wr e 40 (a.view+56),
   wr e 44 (a.view+64),
   quiet e 48,
   wr e 52 (a.view+72),
   wr e 56 (a.view+80),
   quiet e 60,
   wr e 64 (a.view+88),
   quiet e 68,
   quiet e 72]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q



private theorem part48 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m48 : SailMachine} {s48 : CPU}
    (H48 : Ready e m a 48 m48 s48) (ptr48 : s48.reg 10 = addr a.view)
    (f48 : Filled m a 10 s48.mem) :
    Runs e m a m48 s48 ((footprint e m a).drop 12) := by
    refine putStep ha H48 (addi 5 0 0) (by decide) (by decide) (by decide)
      (decode48 m48 H48.board) rfl 5 (by decide) 0 [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m48 s48 H48.agree H48.board 5 0 0
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m52 s52 H52 mem52 val52 keep52
    have ptr52 : s52.reg 10 = addr a.view := (keep52 _ (by decide)).trans ptr48
    have f52 : Filled m a 10 s52.mem := by rw [mem52];exact f48
    have win52 : RAMWindow (addr (a.view+72)) 8 := by
      rw [show addr (a.view+72) = addr a.view + addr 72 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H52 5 10 72 (by decide) (by decide) (by decide) (decode52 m52 H52.board)
      (a.view+72) (by rw [ptr52];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 10 < 13))
      (he.wordAligned 10) win52 (fun _ h => offsetWrite (by decide : 10 < 13) h) _ val52 _ ?_
    intro m56 s56 H56 mem56 keep56
    have f56 : Filled m a 11 s56.mem := progress f52 he (by decide) mem56
    have ptr56 : s56.reg 10 = addr a.view := (keep56 _).trans ptr52

    have val56 : s56.reg 5 = 0 := (keep56 _).trans val52
    have win56 : RAMWindow (addr (a.view+80)) 8 := by
      rw [show addr (a.view+80) = addr a.view + addr 80 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H56 5 10 80 (by decide) (by decide) (by decide) (decode56 m56 H56.board)
      (a.view+80) (by rw [ptr56];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 11 < 13))
      (he.wordAligned 11) win56 (fun _ h => offsetWrite (by decide : 11 < 13) h) _ val56 _ ?_
    intro m60 s60 H60 mem60 keep60
    have f60 : Filled m a 12 s60.mem := progress f56 he (by decide) mem60
    have ptr60 : s60.reg 10 = addr a.view := (keep60 _).trans ptr56

    refine putStep ha H60 (addi 5 0 9) (by decide) (by decide) (by decide)
      (decode60 m60 H60.board) rfl 5 (by decide) 9 [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m60 s60 H60.agree H60.board 5 0 9
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m64 s64 H64 mem64 val64 keep64
    have ptr64 : s64.reg 10 = addr a.view := (keep64 _ (by decide)).trans ptr60
    have f64 : Filled m a 12 s64.mem := by rw [mem64];exact f60
    have win64 : RAMWindow (addr (a.view+88)) 8 := by
      rw [show addr (a.view+88) = addr a.view + addr 88 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H64 5 10 88 (by decide) (by decide) (by decide) (decode64 m64 H64.board)
      (a.view+88) (by rw [ptr64];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 12 < 13))
      (he.wordAligned 12) win64 (fun _ h => offsetWrite (by decide : 12 < 13) h) _ val64 _ ?_
    intro m68 s68 H68 mem68 keep68
    have f68 : Filled m a 13 s68.mem := progress f64 he (by decide) mem68
    exact finish0 ha H68 (f68.finish he)

private theorem part28 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m28 : SailMachine} {s28 : CPU}
    (H28 : Ready e m a 28 m28 s28) (ptr28 : s28.reg 10 = addr a.view)
    (f28 : Filled m a 5 s28.mem) (val28 : s28.reg 5 = 0xffffffffffffffff) :
    Runs e m a m28 s28 ((footprint e m a).drop 7) := by
    have win28 : RAMWindow (addr (a.view+32)) 8 := by
      rw [show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H28 5 10 32 (by decide) (by decide) (by decide) (decode28 m28 H28.board)
      (a.view+32) (by rw [ptr28];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 5 < 13))
      (he.wordAligned 5) win28 (fun _ h => offsetWrite (by decide : 5 < 13) h) _ val28 _ ?_
    intro m32 s32 H32 mem32 keep32
    have f32 : Filled m a 6 s32.mem := progress f28 he (by decide) mem32
    have ptr32 : s32.reg 10 = addr a.view := (keep32 _).trans ptr28

    have val32 : s32.reg 5 = 0xffffffffffffffff := (keep32 _).trans val28
    have win32 : RAMWindow (addr (a.view+40)) 8 := by
      rw [show addr (a.view+40) = addr a.view + addr 40 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H32 5 10 40 (by decide) (by decide) (by decide) (decode32 m32 H32.board)
      (a.view+40) (by rw [ptr32];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 6 < 13))
      (he.wordAligned 6) win32 (fun _ h => offsetWrite (by decide : 6 < 13) h) _ val32 _ ?_
    intro m36 s36 H36 mem36 keep36
    have f36 : Filled m a 7 s36.mem := progress f32 he (by decide) mem36
    have ptr36 : s36.reg 10 = addr a.view := (keep36 _).trans ptr32

    have val36 : s36.reg 5 = 0xffffffffffffffff := (keep36 _).trans val32
    have win36 : RAMWindow (addr (a.view+48)) 8 := by
      rw [show addr (a.view+48) = addr a.view + addr 48 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H36 5 10 48 (by decide) (by decide) (by decide) (decode36 m36 H36.board)
      (a.view+48) (by rw [ptr36];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 7 < 13))
      (he.wordAligned 7) win36 (fun _ h => offsetWrite (by decide : 7 < 13) h) _ val36 _ ?_
    intro m40 s40 H40 mem40 keep40
    have f40 : Filled m a 8 s40.mem := progress f36 he (by decide) mem40
    have ptr40 : s40.reg 10 = addr a.view := (keep40 _).trans ptr36

    have val40 : s40.reg 5 = 0xffffffffffffffff := (keep40 _).trans val36
    have win40 : RAMWindow (addr (a.view+56)) 8 := by
      rw [show addr (a.view+56) = addr a.view + addr 56 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H40 5 10 56 (by decide) (by decide) (by decide) (decode40 m40 H40.board)
      (a.view+56) (by rw [ptr40];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 8 < 13))
      (he.wordAligned 8) win40 (fun _ h => offsetWrite (by decide : 8 < 13) h) _ val40 _ ?_
    intro m44 s44 H44 mem44 keep44
    have f44 : Filled m a 9 s44.mem := progress f40 he (by decide) mem44
    have ptr44 : s44.reg 10 = addr a.view := (keep44 _).trans ptr40

    have val44 : s44.reg 5 = 0xffffffffffffffff := (keep44 _).trans val40
    have win44 : RAMWindow (addr (a.view+64)) 8 := by
      rw [show addr (a.view+64) = addr a.view + addr 64 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H44 5 10 64 (by decide) (by decide) (by decide) (decode44 m44 H44.board)
      (a.view+64) (by rw [ptr44];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 9 < 13))
      (he.wordAligned 9) win44 (fun _ h => offsetWrite (by decide : 9 < 13) h) _ val44 _ ?_
    intro m48 s48 H48 mem48 keep48
    have f48 : Filled m a 10 s48.mem := progress f44 he (by decide) mem48
    have ptr48 : s48.reg 10 = addr a.view := (keep48 _).trans ptr44

    exact part48 ha he H48 ptr48 f48

private theorem part8 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m8 : SailMachine} {s8 : CPU}
    (H8 : Ready e m a 8 m8 s8) (ptr8 : s8.reg 10 = addr a.view)
    (f8 : Filled m a 1 s8.mem) :
    Runs e m a m8 s8 ((footprint e m a).drop 2) := by
    refine putStep ha H8 (addi 5 0 4095) (by decide) (by decide) (by decide)
      (decode8 m8 H8.board) rfl 5 (by decide) 0xffffffffffffffff [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m8 s8 H8.agree H8.board 5 0 4095
      have cpu : cpuStep s8 (addi 5 0 4095) =
          cpuPut (cpuAdvance s8 4) 5 0xffffffffffffffff := by
        change cpuPut _ 5 (s8.reg 0 + (4095#12).signExtend 64) = _
        rw [show s8.reg 0 = 0#64 from rfl, BitVec.zero_add,
          show (4095#12).signExtend 64 = 0xffffffffffffffff from by decide]
      change StateAgrees e.canRead w (cpuStep s8 (addi 5 0 4095)) at ag
      rw [cpu] at ag
      exact ⟨w,rt,bd,ag,sys,cpu,rfl⟩
    intro m12 s12 H12 mem12 val12 keep12
    have ptr12 : s12.reg 10 = addr a.view := (keep12 _ (by decide)).trans ptr8
    have f12 : Filled m a 1 s12.mem := by rw [mem12];exact f8
    have win12 : RAMWindow (addr (a.view+0)) 8 := by
      rw [show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H12 5 10 0 (by decide) (by decide) (by decide) (decode12 m12 H12.board)
      (a.view+0) (by rw [ptr12];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 1 < 13))
      (he.wordAligned 1) win12 (fun _ h => offsetWrite (by decide : 1 < 13) h) _ val12 _ ?_
    intro m16 s16 H16 mem16 keep16
    have f16 : Filled m a 2 s16.mem := progress f12 he (by decide) mem16
    have ptr16 : s16.reg 10 = addr a.view := (keep16 _).trans ptr12

    have val16 : s16.reg 5 = 0xffffffffffffffff := (keep16 _).trans val12
    have win16 : RAMWindow (addr (a.view+8)) 8 := by
      rw [show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H16 5 10 8 (by decide) (by decide) (by decide) (decode16 m16 H16.board)
      (a.view+8) (by rw [ptr16];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 2 < 13))
      (he.wordAligned 2) win16 (fun _ h => offsetWrite (by decide : 2 < 13) h) _ val16 _ ?_
    intro m20 s20 H20 mem20 keep20
    have f20 : Filled m a 3 s20.mem := progress f16 he (by decide) mem20
    have ptr20 : s20.reg 10 = addr a.view := (keep20 _).trans ptr16

    have val20 : s20.reg 5 = 0xffffffffffffffff := (keep20 _).trans val16
    have win20 : RAMWindow (addr (a.view+16)) 8 := by
      rw [show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H20 5 10 16 (by decide) (by decide) (by decide) (decode20 m20 H20.board)
      (a.view+16) (by rw [ptr20];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 3 < 13))
      (he.wordAligned 3) win20 (fun _ h => offsetWrite (by decide : 3 < 13) h) _ val20 _ ?_
    intro m24 s24 H24 mem24 keep24
    have f24 : Filled m a 4 s24.mem := progress f20 he (by decide) mem24
    have ptr24 : s24.reg 10 = addr a.view := (keep24 _).trans ptr20

    have val24 : s24.reg 5 = 0xffffffffffffffff := (keep24 _).trans val20
    have win24 : RAMWindow (addr (a.view+24)) 8 := by
      rw [show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine storeStep ha H24 5 10 24 (by decide) (by decide) (by decide) (decode24 m24 H24.board)
      (a.view+24) (by rw [ptr24];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 4 < 13))
      (he.wordAligned 4) win24 (fun _ h => offsetWrite (by decide : 4 < 13) h) _ val24 _ ?_
    intro m28 s28 H28 mem28 keep28
    have f28 : Filled m a 5 s28.mem := progress f24 he (by decide) mem28
    have ptr28 : s28.reg 10 = addr a.view := (keep28 _).trans ptr24

    have val28 : s28.reg 5 = 0xffffffffffffffff := (keep28 _).trans val24
    exact part28 ha he H28 ptr28 f28 val28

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
    refine putStep ha H0 (readAt 5 10 72) (by decide) (by decide) (by decide)
      (decode0 m0 H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 72 (a.view+72) (by rw [input];exact (BitVec.ofNat_add ..).symm)
        he.input (by simp [Nat.add_mod,he.viewAligned]) (by rw [show addr (a.view+72) = addr a.view + addr 72 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide))
        (fun _ hp => hp) (u64At m (a.view+72)) (by rw [mem0])) _ ?_
    intro m4 s4 H4 mem4 val4 keep4
    have ptr4 : s4.reg 11 = addr a.out := (keep4 _ (by decide)).trans out
    have f4 : Filled m a 0 s4.mem := by rw [mem4,mem0];exact empty ..
    refine storeStep ha H4 5 11 0 (by decide) (by decide) (by decide) (decode4 m4 H4.board)
      a.out (by rw [ptr4];exact BitVec.add_zero _) he.outFit he.outAligned ha.2.2.2
      (fun _ h => Or.inl h) _ val4 _ ?_
    intro m8 s8 H8 mem8 keep8
    have f8 : Filled m a 1 s8.mem := progress f4 he (by decide) mem8
    have ptr8 : s8.reg 10 = addr a.view := by rw [keep8,keep4 _ (by decide),input]
    exact part8 ha he H8 ptr8 f8
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_free_block
