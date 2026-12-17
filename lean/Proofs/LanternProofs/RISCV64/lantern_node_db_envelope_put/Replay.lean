import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_db_envelope_put.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_db_envelope_put

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeDbEnvelopePut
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

private theorem outputWindow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (n : Nat) (hn : n < 4) :
    RAMWindow (addr (a.out+n*8)) 8 := by
  rw [show addr (a.out+n*8) = addr (a.out)+addr (n*8) from BitVec.ofNat_add ..]
  exact ha.2.2.2.2.offset (by omega)

private theorem progress {m mem mem' : Lantern.Reference.Memory} {a : Args} {n : Nat}
    (h : Filled m a n mem) (he : Entry m a) (hn : n < 4)
    (eq : mem' = store64Mem mem (addr (cell a n)) (addr (value m a n))) :
    Filled m a (n+1) mem' := by
  subst mem'
  exact h.next he hn
    ⟨valueLt m a n,(u64At_store64Mem mem _ _ (he.wordFit hn)).trans (Nat.mod_eq_of_lt (valueLt m a n))⟩
    (store64Mem_outside mem _ _ (he.wordFit hn))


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
  [rd e 0 (a.view+224),quiet e 4,quiet e 8,rd e 12 (a.view+176),
   rd e 16 (a.child+144),quiet e 20,quiet e 24,rd e 28 (a.view+184),
   rd e 32 (a.child+152),quiet e 36,quiet e 40,rd e 44 (a.view+192),
   rd e 48 (a.child+160),quiet e 52,quiet e 56,rd e 60 (a.view+200),
   rd e 64 (a.child+168),quiet e 68,quiet e 72,quiet e 76,
   quiet e 80,quiet e 84,rd e 88 (a.view+216),rd e 92 (a.view+232),
   rd e 96 (a.view+64),wr e 100 (a.out+0),wr e 104 (a.out+8),wr e 108 (a.out+16),
   wr e 112 (a.out+24),quiet e 116,quiet e 120]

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


private def bit (v : Addr) : Addr := if v.toNat < ((1#12).signExtend 64).toNat then 1 else 0

private theorem kind (v : Addr) :
    (0 - bit v) &&& (6#12).signExtend 64 = if v = 0 then 6 else 0 := by
  by_cases h : v = 0
  · subst v;decide
  have ne : ¬v.toNat < ((1#12).signExtend 64).toNat := by
    change ¬v.toNat < 1
    intro lt
    exact h (BitVec.eq_of_toNat_eq (show v.toNat = 0 by omega))
  rw [bit,ite_eq_right ne,ite_eq_right h]
  decide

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


    have out : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])

    have child : e.cpu.reg 11 = addr a.child := h.argRegs 1 (by simp [argsList])
    have ptr0 : s0.reg 10 = addr a.view :=
      input
    have win0 : RAMWindow (addr (a.view+224)) 8 := by
      rw [show addr (a.view+224) = addr a.view + addr 224 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine putStep ha H0 (readAt 5 10 224) (by decide) (by decide) (by decide)
      (decode0 _ H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 224 (a.view+224) (by rw [ptr0];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.viewFit (by decide)) (fieldAligned he.viewAligned (by decide)) win0
        (fun _ hp => Or.inl (fieldRead (by decide : 224+8 ≤ 248) hp))
        (u64At m (a.view+224)) (by rw [mem0])) _ ?_
    intro m1 s1 H1 M1 R1_5 keep1
    have mem1 := M1.trans mem0
    have p1 : s1.reg 10 = addr a.view := (keep1 _ (by decide)).trans input
    refine aluStep ha H1 (addi 6 0 6) (by decide) (by decide) (by decide)
      (decode4 _ H1.board) rfl 6 (by decide) (6)
      (retireAddi _ s1 H1.agree H1.board 6 0 6) ?_ rfl _ ?_
    · rfl
    intro m2 s2 H2 M2 R2_6 keep2
    have mem2 := M2.trans mem1
    have p2 : s2.reg 10 = addr a.view := (keep2 _ (by decide)).trans p1
    have R2_5 : s2.reg 5 = word m (a.view+224) := (keep2 _ (by decide)).trans R1_5
    let d2 : Addr := word m (a.view+224) ^^^ 6
    refine aluStep ha H2 (alu 5 5 6 .XOR) (by decide) (by decide) (by decide)
      (decode8 _ H2.board) rfl 5 (by decide) (d2)
      (retireXOR _ s2 H2.agree H2.board 5 5 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s2 4) 5 (s2.reg 5 ^^^ s2.reg 6) = _
      rw [R2_5,R2_6] <;> rfl
    intro m3 s3 H3 M3 R3_5 keep3
    have mem3 := M3.trans mem2
    have p3 : s3.reg 10 = addr a.view := (keep3 _ (by decide)).trans p2
    have ptr3 : s3.reg 10 = addr a.view :=
      p3
    have win3 : RAMWindow (addr (a.view+176)) 8 := by
      rw [show addr (a.view+176) = addr a.view + addr 176 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine putStep ha H3 (readAt 6 10 176) (by decide) (by decide) (by decide)
      (decode12 _ H3.board) rfl 6 (by decide) _ _
      (loadField ha H3 6 10 176 (a.view+176) (by rw [ptr3];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.viewFit (by decide)) (fieldAligned he.viewAligned (by decide)) win3
        (fun _ hp => Or.inl (fieldRead (by decide : 176+8 ≤ 248) hp))
        (u64At m (a.view+176)) (by rw [mem3])) _ ?_
    intro m4 s4 H4 M4 R4_6 keep4
    have mem4 := M4.trans mem3
    have p4 : s4.reg 10 = addr a.view := (keep4 _ (by decide)).trans p3
    have R4_5 : s4.reg 5 = d2 := (keep4 _ (by decide)).trans R3_5
    have ptr4 : s4.reg 11 = addr a.child :=
      (H4.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans child
    have win4 : RAMWindow (addr (a.child+144)) 8 := by
      rw [show addr (a.child+144) = addr a.child + addr 144 from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset (by decide)
    refine putStep ha H4 (readAt 7 11 144) (by decide) (by decide) (by decide)
      (decode16 _ H4.board) rfl 7 (by decide) _ _
      (loadField ha H4 7 11 144 (a.child+144) (by rw [ptr4];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.childFit (by decide)) (fieldAligned he.childAligned (by decide)) win4
        (fun _ hp => Or.inr (fieldRead (by decide : 144+8 ≤ 248) hp))
        (u64At m (a.child+144)) (by rw [mem4])) _ ?_
    intro m5 s5 H5 M5 R5_7 keep5
    have mem5 := M5.trans mem4
    have p5 : s5.reg 10 = addr a.view := (keep5 _ (by decide)).trans p4
    have R5_5 : s5.reg 5 = d2 := (keep5 _ (by decide)).trans R4_5
    have R5_6 : s5.reg 6 = word m (a.view+176) := (keep5 _ (by decide)).trans R4_6
    let d5 : Addr := word m (a.view+176) ^^^ word m (a.child+144)
    refine aluStep ha H5 (alu 6 6 7 .XOR) (by decide) (by decide) (by decide)
      (decode20 _ H5.board) rfl 6 (by decide) (d5)
      (retireXOR _ s5 H5.agree H5.board 6 6 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s5 4) 6 (s5.reg 6 ^^^ s5.reg 7) = _
      rw [R5_6,R5_7] <;> rfl
    intro m6 s6 H6 M6 R6_6 keep6
    have mem6 := M6.trans mem5
    have p6 : s6.reg 10 = addr a.view := (keep6 _ (by decide)).trans p5
    have R6_5 : s6.reg 5 = d2 := (keep6 _ (by decide)).trans R5_5
    let d6 : Addr := d2 ||| d5
    refine aluStep ha H6 (alu 5 5 6 .OR) (by decide) (by decide) (by decide)
      (decode24 _ H6.board) rfl 5 (by decide) (d6)
      (retireOR _ s6 H6.agree H6.board 5 5 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s6 4) 5 (s6.reg 5 ||| s6.reg 6) = _
      rw [R6_5,R6_6] <;> rfl
    intro m7 s7 H7 M7 R7_5 keep7
    have mem7 := M7.trans mem6
    have p7 : s7.reg 10 = addr a.view := (keep7 _ (by decide)).trans p6
    have ptr7 : s7.reg 10 = addr a.view :=
      p7
    have win7 : RAMWindow (addr (a.view+184)) 8 := by
      rw [show addr (a.view+184) = addr a.view + addr 184 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine putStep ha H7 (readAt 6 10 184) (by decide) (by decide) (by decide)
      (decode28 _ H7.board) rfl 6 (by decide) _ _
      (loadField ha H7 6 10 184 (a.view+184) (by rw [ptr7];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.viewFit (by decide)) (fieldAligned he.viewAligned (by decide)) win7
        (fun _ hp => Or.inl (fieldRead (by decide : 184+8 ≤ 248) hp))
        (u64At m (a.view+184)) (by rw [mem7])) _ ?_
    intro m8 s8 H8 M8 R8_6 keep8
    have mem8 := M8.trans mem7
    have p8 : s8.reg 10 = addr a.view := (keep8 _ (by decide)).trans p7
    have R8_5 : s8.reg 5 = d6 := (keep8 _ (by decide)).trans R7_5
    have ptr8 : s8.reg 11 = addr a.child :=
      (H8.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans child
    have win8 : RAMWindow (addr (a.child+152)) 8 := by
      rw [show addr (a.child+152) = addr a.child + addr 152 from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset (by decide)
    refine putStep ha H8 (readAt 7 11 152) (by decide) (by decide) (by decide)
      (decode32 _ H8.board) rfl 7 (by decide) _ _
      (loadField ha H8 7 11 152 (a.child+152) (by rw [ptr8];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.childFit (by decide)) (fieldAligned he.childAligned (by decide)) win8
        (fun _ hp => Or.inr (fieldRead (by decide : 152+8 ≤ 248) hp))
        (u64At m (a.child+152)) (by rw [mem8])) _ ?_
    intro m9 s9 H9 M9 R9_7 keep9
    have mem9 := M9.trans mem8
    have p9 : s9.reg 10 = addr a.view := (keep9 _ (by decide)).trans p8
    have R9_5 : s9.reg 5 = d6 := (keep9 _ (by decide)).trans R8_5
    have R9_6 : s9.reg 6 = word m (a.view+184) := (keep9 _ (by decide)).trans R8_6
    let d9 : Addr := word m (a.view+184) ^^^ word m (a.child+152)
    refine aluStep ha H9 (alu 6 6 7 .XOR) (by decide) (by decide) (by decide)
      (decode36 _ H9.board) rfl 6 (by decide) (d9)
      (retireXOR _ s9 H9.agree H9.board 6 6 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s9 4) 6 (s9.reg 6 ^^^ s9.reg 7) = _
      rw [R9_6,R9_7] <;> rfl
    intro m10 s10 H10 M10 R10_6 keep10
    have mem10 := M10.trans mem9
    have p10 : s10.reg 10 = addr a.view := (keep10 _ (by decide)).trans p9
    have R10_5 : s10.reg 5 = d6 := (keep10 _ (by decide)).trans R9_5
    let d10 : Addr := d6 ||| d9
    refine aluStep ha H10 (alu 5 5 6 .OR) (by decide) (by decide) (by decide)
      (decode40 _ H10.board) rfl 5 (by decide) (d10)
      (retireOR _ s10 H10.agree H10.board 5 5 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s10 4) 5 (s10.reg 5 ||| s10.reg 6) = _
      rw [R10_5,R10_6] <;> rfl
    intro m11 s11 H11 M11 R11_5 keep11
    have mem11 := M11.trans mem10
    have p11 : s11.reg 10 = addr a.view := (keep11 _ (by decide)).trans p10
    have ptr11 : s11.reg 10 = addr a.view :=
      p11
    have win11 : RAMWindow (addr (a.view+192)) 8 := by
      rw [show addr (a.view+192) = addr a.view + addr 192 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine putStep ha H11 (readAt 6 10 192) (by decide) (by decide) (by decide)
      (decode44 _ H11.board) rfl 6 (by decide) _ _
      (loadField ha H11 6 10 192 (a.view+192) (by rw [ptr11];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.viewFit (by decide)) (fieldAligned he.viewAligned (by decide)) win11
        (fun _ hp => Or.inl (fieldRead (by decide : 192+8 ≤ 248) hp))
        (u64At m (a.view+192)) (by rw [mem11])) _ ?_
    intro m12 s12 H12 M12 R12_6 keep12
    have mem12 := M12.trans mem11
    have p12 : s12.reg 10 = addr a.view := (keep12 _ (by decide)).trans p11
    have R12_5 : s12.reg 5 = d10 := (keep12 _ (by decide)).trans R11_5
    have ptr12 : s12.reg 11 = addr a.child :=
      (H12.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans child
    have win12 : RAMWindow (addr (a.child+160)) 8 := by
      rw [show addr (a.child+160) = addr a.child + addr 160 from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset (by decide)
    refine putStep ha H12 (readAt 7 11 160) (by decide) (by decide) (by decide)
      (decode48 _ H12.board) rfl 7 (by decide) _ _
      (loadField ha H12 7 11 160 (a.child+160) (by rw [ptr12];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.childFit (by decide)) (fieldAligned he.childAligned (by decide)) win12
        (fun _ hp => Or.inr (fieldRead (by decide : 160+8 ≤ 248) hp))
        (u64At m (a.child+160)) (by rw [mem12])) _ ?_
    intro m13 s13 H13 M13 R13_7 keep13
    have mem13 := M13.trans mem12
    have p13 : s13.reg 10 = addr a.view := (keep13 _ (by decide)).trans p12
    have R13_5 : s13.reg 5 = d10 := (keep13 _ (by decide)).trans R12_5
    have R13_6 : s13.reg 6 = word m (a.view+192) := (keep13 _ (by decide)).trans R12_6
    let d13 : Addr := word m (a.view+192) ^^^ word m (a.child+160)
    refine aluStep ha H13 (alu 6 6 7 .XOR) (by decide) (by decide) (by decide)
      (decode52 _ H13.board) rfl 6 (by decide) (d13)
      (retireXOR _ s13 H13.agree H13.board 6 6 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s13 4) 6 (s13.reg 6 ^^^ s13.reg 7) = _
      rw [R13_6,R13_7] <;> rfl
    intro m14 s14 H14 M14 R14_6 keep14
    have mem14 := M14.trans mem13
    have p14 : s14.reg 10 = addr a.view := (keep14 _ (by decide)).trans p13
    have R14_5 : s14.reg 5 = d10 := (keep14 _ (by decide)).trans R13_5
    let d14 : Addr := d10 ||| d13
    refine aluStep ha H14 (alu 5 5 6 .OR) (by decide) (by decide) (by decide)
      (decode56 _ H14.board) rfl 5 (by decide) (d14)
      (retireOR _ s14 H14.agree H14.board 5 5 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s14 4) 5 (s14.reg 5 ||| s14.reg 6) = _
      rw [R14_5,R14_6] <;> rfl
    intro m15 s15 H15 M15 R15_5 keep15
    have mem15 := M15.trans mem14
    have p15 : s15.reg 10 = addr a.view := (keep15 _ (by decide)).trans p14
    have ptr15 : s15.reg 10 = addr a.view :=
      p15
    have win15 : RAMWindow (addr (a.view+200)) 8 := by
      rw [show addr (a.view+200) = addr a.view + addr 200 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine putStep ha H15 (readAt 6 10 200) (by decide) (by decide) (by decide)
      (decode60 _ H15.board) rfl 6 (by decide) _ _
      (loadField ha H15 6 10 200 (a.view+200) (by rw [ptr15];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.viewFit (by decide)) (fieldAligned he.viewAligned (by decide)) win15
        (fun _ hp => Or.inl (fieldRead (by decide : 200+8 ≤ 248) hp))
        (u64At m (a.view+200)) (by rw [mem15])) _ ?_
    intro m16 s16 H16 M16 R16_6 keep16
    have mem16 := M16.trans mem15
    have p16 : s16.reg 10 = addr a.view := (keep16 _ (by decide)).trans p15
    have R16_5 : s16.reg 5 = d14 := (keep16 _ (by decide)).trans R15_5
    have ptr16 : s16.reg 11 = addr a.child :=
      (H16.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans child
    have win16 : RAMWindow (addr (a.child+168)) 8 := by
      rw [show addr (a.child+168) = addr a.child + addr 168 from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset (by decide)
    refine putStep ha H16 (readAt 7 11 168) (by decide) (by decide) (by decide)
      (decode64 _ H16.board) rfl 7 (by decide) _ _
      (loadField ha H16 7 11 168 (a.child+168) (by rw [ptr16];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.childFit (by decide)) (fieldAligned he.childAligned (by decide)) win16
        (fun _ hp => Or.inr (fieldRead (by decide : 168+8 ≤ 248) hp))
        (u64At m (a.child+168)) (by rw [mem16])) _ ?_
    intro m17 s17 H17 M17 R17_7 keep17
    have mem17 := M17.trans mem16
    have p17 : s17.reg 10 = addr a.view := (keep17 _ (by decide)).trans p16
    have R17_5 : s17.reg 5 = d14 := (keep17 _ (by decide)).trans R16_5
    have R17_6 : s17.reg 6 = word m (a.view+200) := (keep17 _ (by decide)).trans R16_6
    let d17 : Addr := word m (a.view+200) ^^^ word m (a.child+168)
    refine aluStep ha H17 (alu 6 6 7 .XOR) (by decide) (by decide) (by decide)
      (decode68 _ H17.board) rfl 6 (by decide) (d17)
      (retireXOR _ s17 H17.agree H17.board 6 6 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s17 4) 6 (s17.reg 6 ^^^ s17.reg 7) = _
      rw [R17_6,R17_7] <;> rfl
    intro m18 s18 H18 M18 R18_6 keep18
    have mem18 := M18.trans mem17
    have p18 : s18.reg 10 = addr a.view := (keep18 _ (by decide)).trans p17
    have R18_5 : s18.reg 5 = d14 := (keep18 _ (by decide)).trans R17_5
    let d18 : Addr := d14 ||| d17
    refine aluStep ha H18 (alu 5 5 6 .OR) (by decide) (by decide) (by decide)
      (decode72 _ H18.board) rfl 5 (by decide) (d18)
      (retireOR _ s18 H18.agree H18.board 5 5 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s18 4) 5 (s18.reg 5 ||| s18.reg 6) = _
      rw [R18_5,R18_6] <;> rfl
    intro m19 s19 H19 M19 R19_5 keep19
    have mem19 := M19.trans mem18
    have p19 : s19.reg 10 = addr a.view := (keep19 _ (by decide)).trans p18
    refine aluStep ha H19 (immediate 5 5 1 .SLTIU) (by decide) (by decide) (by decide)
      (decode76 _ H19.board) rfl 5 (by decide) (bit (mismatch m a))
      (retireSLTIU _ s19 H19.agree H19.board 5 5 1) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s19 4) 5 (bit (s19.reg 5)) = _
      rw [R19_5] <;> rfl
    intro m20 s20 H20 M20 R20_5 keep20
    have mem20 := M20.trans mem19
    have p20 : s20.reg 10 = addr a.view := (keep20 _ (by decide)).trans p19
    refine aluStep ha H20 (alu 5 0 5 .SUB) (by decide) (by decide) (by decide)
      (decode80 _ H20.board) rfl 5 (by decide) (0 - bit (mismatch m a))
      (retireSUB _ s20 H20.agree H20.board 5 0 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s20 4) 5 (0 - s20.reg 5) = _
      rw [R20_5] <;> rfl
    intro m21 s21 H21 M21 R21_5 keep21
    have mem21 := M21.trans mem20
    have p21 : s21.reg 10 = addr a.view := (keep21 _ (by decide)).trans p20
    refine aluStep ha H21 (immediate 5 5 6 .ANDI) (by decide) (by decide) (by decide)
      (decode84 _ H21.board) rfl 5 (by decide) (output m a 0)
      (retireANDI _ s21 H21.agree H21.board 5 5 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s21 4) 5 (s21.reg 5 &&& (6#12).signExtend 64) = _
      rw [R21_5,kind] <;> rfl
    intro m22 s22 H22 M22 R22_5 keep22
    have mem22 := M22.trans mem21
    have p22 : s22.reg 10 = addr a.view := (keep22 _ (by decide)).trans p21
    have ptr22 : s22.reg 10 = addr a.view :=
      p22
    have win22 : RAMWindow (addr (a.view+216)) 8 := by
      rw [show addr (a.view+216) = addr a.view + addr 216 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine putStep ha H22 (readAt 6 10 216) (by decide) (by decide) (by decide)
      (decode88 _ H22.board) rfl 6 (by decide) _ _
      (loadField ha H22 6 10 216 (a.view+216) (by rw [ptr22];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.viewFit (by decide)) (fieldAligned he.viewAligned (by decide)) win22
        (fun _ hp => Or.inl (fieldRead (by decide : 216+8 ≤ 248) hp))
        (u64At m (a.view+216)) (by rw [mem22])) _ ?_
    intro m23 s23 H23 M23 R23_6 keep23
    have mem23 := M23.trans mem22
    have p23 : s23.reg 10 = addr a.view := (keep23 _ (by decide)).trans p22
    have R23_5 : s23.reg 5 = output m a 0 := (keep23 _ (by decide)).trans R22_5
    have ptr23 : s23.reg 10 = addr a.view :=
      p23
    have win23 : RAMWindow (addr (a.view+232)) 8 := by
      rw [show addr (a.view+232) = addr a.view + addr 232 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine putStep ha H23 (readAt 7 10 232) (by decide) (by decide) (by decide)
      (decode92 _ H23.board) rfl 7 (by decide) _ _
      (loadField ha H23 7 10 232 (a.view+232) (by rw [ptr23];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.viewFit (by decide)) (fieldAligned he.viewAligned (by decide)) win23
        (fun _ hp => Or.inl (fieldRead (by decide : 232+8 ≤ 248) hp))
        (u64At m (a.view+232)) (by rw [mem23])) _ ?_
    intro m24 s24 H24 M24 R24_7 keep24
    have mem24 := M24.trans mem23
    have p24 : s24.reg 10 = addr a.view := (keep24 _ (by decide)).trans p23
    have R24_5 : s24.reg 5 = output m a 0 := (keep24 _ (by decide)).trans R23_5
    have R24_6 : s24.reg 6 = word m (a.view+216) := (keep24 _ (by decide)).trans R23_6
    have ptr24 : s24.reg 10 = addr a.view :=
      p24
    have win24 : RAMWindow (addr (a.view+64)) 8 := by
      rw [show addr (a.view+64) = addr a.view + addr 64 from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by decide)
    refine putStep ha H24 (readAt 28 10 64) (by decide) (by decide) (by decide)
      (decode96 _ H24.board) rfl 28 (by decide) _ _
      (loadField ha H24 28 10 64 (a.view+64) (by rw [ptr24];exact (BitVec.ofNat_add ..).symm)
        (fieldFit he.viewFit (by decide)) (fieldAligned he.viewAligned (by decide)) win24
        (fun _ hp => Or.inl (fieldRead (by decide : 64+8 ≤ 248) hp))
        (u64At m (a.view+64)) (by rw [mem24])) _ ?_
    intro m25 s25 H25 M25 R25_28 keep25
    have mem25 := M25.trans mem24
    have p25 : s25.reg 10 = addr a.view := (keep25 _ (by decide)).trans p24
    have R25_5 : s25.reg 5 = output m a 0 := (keep25 _ (by decide)).trans R24_5
    have R25_6 : s25.reg 6 = word m (a.view+216) := (keep25 _ (by decide)).trans R24_6
    have R25_7 : s25.reg 7 = word m (a.view+232) := (keep25 _ (by decide)).trans R24_7
    have f25 : Filled m a 0 s25.mem := by rw [mem25];exact empty ..
    have ptr25 : s25.reg 12 = addr a.out :=
      (H25.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    have data25 : s25.reg 5 = addr (value m a 0) := by
      rw [show s25.reg 5 = output m a 0 from R25_5,value]
      exact (show output m a 0 = addr (output m a 0).toNat by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (output m a 0).isLt])
    refine storeStep ha H25 5 12 0 (by decide) (by decide) (by decide) (decode100 m25 H25.board)
      (cell a 0) (by rw [ptr25];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 0 < 4))
      (he.wordAligned 0) (outputWindow ha 0 (by decide))
      (fun _ h => offsetWrite (by decide : 0 < 4) h) _ data25 _ ?_
    intro m26 s26 H26 mem26 keep26
    have f26 : Filled m a 1 s26.mem := progress f25 he (by decide) mem26
    have ptr26 : s26.reg 12 = addr a.out :=
      (H26.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    have data26 : s26.reg 6 = addr (value m a 1) := by
      rw [show s26.reg 6 = word m (a.view+216) from ((keep26 6).trans R25_6),value]
      exact (show output m a 1 = addr (output m a 1).toNat by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (output m a 1).isLt])
    refine storeStep ha H26 6 12 8 (by decide) (by decide) (by decide) (decode104 m26 H26.board)
      (cell a 1) (by rw [ptr26];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 1 < 4))
      (he.wordAligned 1) (outputWindow ha 1 (by decide))
      (fun _ h => offsetWrite (by decide : 1 < 4) h) _ data26 _ ?_
    intro m27 s27 H27 mem27 keep27
    have f27 : Filled m a 2 s27.mem := progress f26 he (by decide) mem27
    have ptr27 : s27.reg 12 = addr a.out :=
      (H27.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    have data27 : s27.reg 7 = addr (value m a 2) := by
      rw [show s27.reg 7 = word m (a.view+232) from ((keep27 7).trans ((keep26 7).trans R25_7)),value]
      exact (show output m a 2 = addr (output m a 2).toNat by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (output m a 2).isLt])
    refine storeStep ha H27 7 12 16 (by decide) (by decide) (by decide) (decode108 m27 H27.board)
      (cell a 2) (by rw [ptr27];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 2 < 4))
      (he.wordAligned 2) (outputWindow ha 2 (by decide))
      (fun _ h => offsetWrite (by decide : 2 < 4) h) _ data27 _ ?_
    intro m28 s28 H28 mem28 keep28
    have f28 : Filled m a 3 s28.mem := progress f27 he (by decide) mem28
    have ptr28 : s28.reg 12 = addr a.out :=
      (H28.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    have data28 : s28.reg 28 = addr (value m a 3) := by
      rw [show s28.reg 28 = word m (a.view+64) from ((keep28 28).trans ((keep27 28).trans ((keep26 28).trans R25_28))),value]
      exact (show output m a 3 = addr (output m a 3).toNat by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (output m a 3).isLt])
    refine storeStep ha H28 28 12 24 (by decide) (by decide) (by decide) (decode112 m28 H28.board)
      (cell a 3) (by rw [ptr28];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 3 < 4))
      (he.wordAligned 3) (outputWindow ha 3 (by decide))
      (fun _ h => offsetWrite (by decide : 3 < 4) h) _ data28 _ ?_
    intro m29 s29 H29 mem29 keep29
    have f29 : Filled m a 4 s29.mem := progress f28 he (by decide) mem29
    exact finish0 ha H29 (f29.finish he)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_db_envelope_put
