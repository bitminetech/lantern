import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_app_base64url.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_app_base64url

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppBase64url
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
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
    (ins : instruction) (room : i+4 ≤ 120) (align : i%2 = 0)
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 120) (align : i%2 = 0)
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
    (ha : admitted e m a) (n : Nat) (hn : n < 1) :
    RAMWindow (addr (a.out+n*8)) 8 := by
  rw [show addr (a.out+n*8) = addr (a.out)+addr (n*8) from BitVec.ofNat_add ..]
  exact ha.2.2.2.2.offset (by omega)

private theorem progress {m mem mem' : Lantern.Reference.Memory} {a : Args} {n : Nat}
    (h : Filled m a n mem) (he : Entry m a) (hn : n < 1)
    (eq : mem' = store64Mem mem (addr (cell a n)) (addr (value m a n))) :
    Filled m a (n+1) mem' := by
  subst mem'
  exact h.next he hn
    ⟨valueLt m a n,(u64At_store64Mem mem _ _ (he.wordFit hn)).trans (Nat.mod_eq_of_lt (valueLt m a n))⟩
    (store64Mem_outside mem _ _ (he.wordFit hn))


private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 112 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 112,quiet e 116] := by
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
  have step1 := step32 ag1 bd1 updated 112 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode112 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 116 := advanceAt (s := s1) (i := 112) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 116 (by decide) (by decide) pc2
    wideRet (by decide) (decode116 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 112 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 116 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 116] := by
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
  [rd e 0 a.view,quiet e 4,quiet e 8,quiet e 12,
   quiet e 16,rd e 20 (loc a 24),quiet e 24,quiet e 28,
   quiet e 32,quiet e 36,rd e 40 (loc a 16),quiet e 44,
   quiet e 48,quiet e 52,quiet e 56,quiet e 60,
   quiet e 64,rd e 68 (loc a 8),quiet e 72,quiet e 76,
   quiet e 80,quiet e 84,quiet e 88,quiet e 92,
   rd e 96 (loc a 0),quiet e 100,quiet e 104,wr e 108 a.out,
   quiet e 112,quiet e 116]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q




private theorem aluStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 120) (align : i%2 = 0)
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


    have out : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])

    have table : e.cpu.reg 11 = addr a.table := h.argRegs 1 (by simp [argsList])
    have ptr0 : s0.reg 10 = addr a.view :=
      input
    refine putStep ha H0 (readAt 5 10 0) (by decide) (by decide) (by decide)
      (decode0 _ H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 0 a.view (by rw [ptr0];exact BitVec.add_zero _)
        he.viewFit he.viewAligned ha.2.2.1 (fun _ hp => Or.inl hp)
        a.bits (by rw [mem0,he.group])) _ ?_
    intro m1 s1 H1 M1 R1_5 keep1
    have mem1 := M1.trans mem0
    have R1_11 : s1.reg 11 = addr a.table := (keep1 _ (by decide)).trans table
    refine aluStep ha H1 (shift 6 5 24 .SRLI) (by decide) (by decide) (by decide)
      (decode4 _ H1.board) rfl 6 (by decide) (addr a.bits >>> 24)
      (retireSrl _ s1 H1.agree H1.board 6 5 24) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s1 4) 6 (s1.reg 5 >>> 24) = _
      rw [R1_5] <;> rfl
    intro m2 s2 H2 M2 R2_6 keep2
    have mem2 := M2.trans mem1
    have R2_5 : s2.reg 5 = (addr a.bits) := (keep2 _ (by decide)).trans R1_5
    have R2_11 : s2.reg 11 = (addr a.table) := (keep2 _ (by decide)).trans R1_11
    refine aluStep ha H2 (immediate 6 6 255 .ANDI) (by decide) (by decide) (by decide)
      (decode8 _ H2.board) rfl 6 (by decide) ((addr a.bits >>> 24) &&& 255)
      (retireANDI _ s2 H2.agree H2.board 6 6 255) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s2 4) 6 (s2.reg 6 &&& 255) = _
      rw [R2_6] <;> rfl
    intro m3 s3 H3 M3 R3_6 keep3
    have mem3 := M3.trans mem2
    have R3_5 : s3.reg 5 = (addr a.bits) := (keep3 _ (by decide)).trans R2_5
    have R3_11 : s3.reg 11 = (addr a.table) := (keep3 _ (by decide)).trans R2_11
    refine aluStep ha H3 (shift 6 6 3 .SLLI) (by decide) (by decide) (by decide)
      (decode12 _ H3.board) rfl 6 (by decide) (((addr a.bits >>> 24) &&& 255) <<< 3)
      (retireSll _ s3 H3.agree H3.board 6 6 3) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s3 4) 6 (s3.reg 6 <<< 3) = _
      rw [R3_6] <;> rfl
    intro m4 s4 H4 M4 R4_6 keep4
    have mem4 := M4.trans mem3
    have R4_5 : s4.reg 5 = (addr a.bits) := (keep4 _ (by decide)).trans R3_5
    have R4_11 : s4.reg 11 = (addr a.table) := (keep4 _ (by decide)).trans R3_11
    refine aluStep ha H4 (alu 6 11 6 .ADD) (by decide) (by decide) (by decide)
      (decode16 _ H4.board) rfl 6 (by decide) (addr (loc a 24))
      (retireADD _ s4 H4.agree H4.board 6 11 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s4 4) 6 (s4.reg 11 + s4.reg 6) = _
      rw [R4_11,R4_6,tableAddr he 24] <;> rfl
    intro m5 s5 H5 M5 R5_6 keep5
    have mem5 := M5.trans mem4
    have R5_5 : s5.reg 5 = (addr a.bits) := (keep5 _ (by decide)).trans R4_5
    have R5_11 : s5.reg 11 = (addr a.table) := (keep5 _ (by decide)).trans R4_11
    have win5 : RAMWindow (addr (loc a 24)) 8 := by
      rw [show addr (loc a 24) = addr a.table + addr (digit a.bits 24 * 8) from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset (locBound a 24)
    refine putStep ha H5 (readAt 7 6 0) (by decide) (by decide) (by decide)
      (decode20 _ H5.board) rfl 7 (by decide) _ _
      (loadField ha H5 7 6 0 (loc a 24) (by rw [R5_6];exact BitVec.add_zero _)
        (he.locFit 24) (he.locAligned 24) win5 (fun _ hp => tableRead hp)
        (u64At m (loc a 24)) (by rw [mem5])) _ ?_
    intro m6 s6 H6 M6 R6_7 keep6
    have mem6 := M6.trans mem5
    have R6_5 : s6.reg 5 = (addr a.bits) := (keep6 _ (by decide)).trans R5_5
    have R6_11 : s6.reg 11 = (addr a.table) := (keep6 _ (by decide)).trans R5_11
    have R6_6 : s6.reg 6 = (addr (loc a 24)) := (keep6 _ (by decide)).trans R5_6
    refine aluStep ha H6 (shift 6 5 16 .SRLI) (by decide) (by decide) (by decide)
      (decode24 _ H6.board) rfl 6 (by decide) (addr a.bits >>> 16)
      (retireSrl _ s6 H6.agree H6.board 6 5 16) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s6 4) 6 (s6.reg 5 >>> 16) = _
      rw [R6_5] <;> rfl
    intro m7 s7 H7 M7 R7_6 keep7
    have mem7 := M7.trans mem6
    have R7_5 : s7.reg 5 = (addr a.bits) := (keep7 _ (by decide)).trans R6_5
    have R7_11 : s7.reg 11 = (addr a.table) := (keep7 _ (by decide)).trans R6_11
    have R7_7 : s7.reg 7 = (word m (loc a 24)) := (keep7 _ (by decide)).trans R6_7
    refine aluStep ha H7 (immediate 6 6 255 .ANDI) (by decide) (by decide) (by decide)
      (decode28 _ H7.board) rfl 6 (by decide) ((addr a.bits >>> 16) &&& 255)
      (retireANDI _ s7 H7.agree H7.board 6 6 255) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s7 4) 6 (s7.reg 6 &&& 255) = _
      rw [R7_6] <;> rfl
    intro m8 s8 H8 M8 R8_6 keep8
    have mem8 := M8.trans mem7
    have R8_5 : s8.reg 5 = (addr a.bits) := (keep8 _ (by decide)).trans R7_5
    have R8_11 : s8.reg 11 = (addr a.table) := (keep8 _ (by decide)).trans R7_11
    have R8_7 : s8.reg 7 = (word m (loc a 24)) := (keep8 _ (by decide)).trans R7_7
    refine aluStep ha H8 (shift 6 6 3 .SLLI) (by decide) (by decide) (by decide)
      (decode32 _ H8.board) rfl 6 (by decide) (((addr a.bits >>> 16) &&& 255) <<< 3)
      (retireSll _ s8 H8.agree H8.board 6 6 3) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s8 4) 6 (s8.reg 6 <<< 3) = _
      rw [R8_6] <;> rfl
    intro m9 s9 H9 M9 R9_6 keep9
    have mem9 := M9.trans mem8
    have R9_5 : s9.reg 5 = (addr a.bits) := (keep9 _ (by decide)).trans R8_5
    have R9_11 : s9.reg 11 = (addr a.table) := (keep9 _ (by decide)).trans R8_11
    have R9_7 : s9.reg 7 = (word m (loc a 24)) := (keep9 _ (by decide)).trans R8_7
    refine aluStep ha H9 (alu 6 11 6 .ADD) (by decide) (by decide) (by decide)
      (decode36 _ H9.board) rfl 6 (by decide) (addr (loc a 16))
      (retireADD _ s9 H9.agree H9.board 6 11 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s9 4) 6 (s9.reg 11 + s9.reg 6) = _
      rw [R9_11,R9_6,tableAddr he 16] <;> rfl
    intro m10 s10 H10 M10 R10_6 keep10
    have mem10 := M10.trans mem9
    have R10_5 : s10.reg 5 = (addr a.bits) := (keep10 _ (by decide)).trans R9_5
    have R10_11 : s10.reg 11 = (addr a.table) := (keep10 _ (by decide)).trans R9_11
    have R10_7 : s10.reg 7 = (word m (loc a 24)) := (keep10 _ (by decide)).trans R9_7
    have win10 : RAMWindow (addr (loc a 16)) 8 := by
      rw [show addr (loc a 16) = addr a.table + addr (digit a.bits 16 * 8) from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset (locBound a 16)
    refine putStep ha H10 (readAt 6 6 0) (by decide) (by decide) (by decide)
      (decode40 _ H10.board) rfl 6 (by decide) _ _
      (loadField ha H10 6 6 0 (loc a 16) (by rw [R10_6];exact BitVec.add_zero _)
        (he.locFit 16) (he.locAligned 16) win10 (fun _ hp => tableRead hp)
        (u64At m (loc a 16)) (by rw [mem10])) _ ?_
    intro m11 s11 H11 M11 R11_6 keep11
    have mem11 := M11.trans mem10
    have R11_5 : s11.reg 5 = (addr a.bits) := (keep11 _ (by decide)).trans R10_5
    have R11_11 : s11.reg 11 = (addr a.table) := (keep11 _ (by decide)).trans R10_11
    have R11_7 : s11.reg 7 = (word m (loc a 24)) := (keep11 _ (by decide)).trans R10_7
    refine aluStep ha H11 (shift 6 6 6 .SLLI) (by decide) (by decide) (by decide)
      (decode44 _ H11.board) rfl 6 (by decide) (word m (loc a 16) <<< 6)
      (retireSll _ s11 H11.agree H11.board 6 6 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s11 4) 6 (s11.reg 6 <<< 6) = _
      rw [R11_6] <;> rfl
    intro m12 s12 H12 M12 R12_6 keep12
    have mem12 := M12.trans mem11
    have R12_5 : s12.reg 5 = (addr a.bits) := (keep12 _ (by decide)).trans R11_5
    have R12_11 : s12.reg 11 = (addr a.table) := (keep12 _ (by decide)).trans R11_11
    have R12_7 : s12.reg 7 = (word m (loc a 24)) := (keep12 _ (by decide)).trans R11_7
    refine aluStep ha H12 (alu 7 7 6 .OR) (by decide) (by decide) (by decide)
      (decode48 _ H12.board) rfl 7 (by decide) (word m (loc a 24) ||| (word m (loc a 16) <<< 6))
      (retireOR _ s12 H12.agree H12.board 7 7 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s12 4) 7 (s12.reg 7 ||| s12.reg 6) = _
      rw [R12_7,R12_6] <;> rfl
    intro m13 s13 H13 M13 R13_7 keep13
    have mem13 := M13.trans mem12
    have R13_5 : s13.reg 5 = (addr a.bits) := (keep13 _ (by decide)).trans R12_5
    have R13_11 : s13.reg 11 = (addr a.table) := (keep13 _ (by decide)).trans R12_11
    have R13_6 : s13.reg 6 = (word m (loc a 16) <<< 6) := (keep13 _ (by decide)).trans R12_6
    refine aluStep ha H13 (shift 6 5 8 .SRLI) (by decide) (by decide) (by decide)
      (decode52 _ H13.board) rfl 6 (by decide) (addr a.bits >>> 8)
      (retireSrl _ s13 H13.agree H13.board 6 5 8) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s13 4) 6 (s13.reg 5 >>> 8) = _
      rw [R13_5] <;> rfl
    intro m14 s14 H14 M14 R14_6 keep14
    have mem14 := M14.trans mem13
    have R14_5 : s14.reg 5 = (addr a.bits) := (keep14 _ (by decide)).trans R13_5
    have R14_11 : s14.reg 11 = (addr a.table) := (keep14 _ (by decide)).trans R13_11
    have R14_7 : s14.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6)) := (keep14 _ (by decide)).trans R13_7
    refine aluStep ha H14 (immediate 6 6 255 .ANDI) (by decide) (by decide) (by decide)
      (decode56 _ H14.board) rfl 6 (by decide) ((addr a.bits >>> 8) &&& 255)
      (retireANDI _ s14 H14.agree H14.board 6 6 255) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s14 4) 6 (s14.reg 6 &&& 255) = _
      rw [R14_6] <;> rfl
    intro m15 s15 H15 M15 R15_6 keep15
    have mem15 := M15.trans mem14
    have R15_5 : s15.reg 5 = (addr a.bits) := (keep15 _ (by decide)).trans R14_5
    have R15_11 : s15.reg 11 = (addr a.table) := (keep15 _ (by decide)).trans R14_11
    have R15_7 : s15.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6)) := (keep15 _ (by decide)).trans R14_7
    refine aluStep ha H15 (shift 6 6 3 .SLLI) (by decide) (by decide) (by decide)
      (decode60 _ H15.board) rfl 6 (by decide) (((addr a.bits >>> 8) &&& 255) <<< 3)
      (retireSll _ s15 H15.agree H15.board 6 6 3) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s15 4) 6 (s15.reg 6 <<< 3) = _
      rw [R15_6] <;> rfl
    intro m16 s16 H16 M16 R16_6 keep16
    have mem16 := M16.trans mem15
    have R16_5 : s16.reg 5 = (addr a.bits) := (keep16 _ (by decide)).trans R15_5
    have R16_11 : s16.reg 11 = (addr a.table) := (keep16 _ (by decide)).trans R15_11
    have R16_7 : s16.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6)) := (keep16 _ (by decide)).trans R15_7
    refine aluStep ha H16 (alu 6 11 6 .ADD) (by decide) (by decide) (by decide)
      (decode64 _ H16.board) rfl 6 (by decide) (addr (loc a 8))
      (retireADD _ s16 H16.agree H16.board 6 11 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s16 4) 6 (s16.reg 11 + s16.reg 6) = _
      rw [R16_11,R16_6,tableAddr he 8] <;> rfl
    intro m17 s17 H17 M17 R17_6 keep17
    have mem17 := M17.trans mem16
    have R17_5 : s17.reg 5 = (addr a.bits) := (keep17 _ (by decide)).trans R16_5
    have R17_11 : s17.reg 11 = (addr a.table) := (keep17 _ (by decide)).trans R16_11
    have R17_7 : s17.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6)) := (keep17 _ (by decide)).trans R16_7
    have win17 : RAMWindow (addr (loc a 8)) 8 := by
      rw [show addr (loc a 8) = addr a.table + addr (digit a.bits 8 * 8) from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset (locBound a 8)
    refine putStep ha H17 (readAt 6 6 0) (by decide) (by decide) (by decide)
      (decode68 _ H17.board) rfl 6 (by decide) _ _
      (loadField ha H17 6 6 0 (loc a 8) (by rw [R17_6];exact BitVec.add_zero _)
        (he.locFit 8) (he.locAligned 8) win17 (fun _ hp => tableRead hp)
        (u64At m (loc a 8)) (by rw [mem17])) _ ?_
    intro m18 s18 H18 M18 R18_6 keep18
    have mem18 := M18.trans mem17
    have R18_5 : s18.reg 5 = (addr a.bits) := (keep18 _ (by decide)).trans R17_5
    have R18_11 : s18.reg 11 = (addr a.table) := (keep18 _ (by decide)).trans R17_11
    have R18_7 : s18.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6)) := (keep18 _ (by decide)).trans R17_7
    refine aluStep ha H18 (shift 6 6 12 .SLLI) (by decide) (by decide) (by decide)
      (decode72 _ H18.board) rfl 6 (by decide) (word m (loc a 8) <<< 12)
      (retireSll _ s18 H18.agree H18.board 6 6 12) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s18 4) 6 (s18.reg 6 <<< 12) = _
      rw [R18_6] <;> rfl
    intro m19 s19 H19 M19 R19_6 keep19
    have mem19 := M19.trans mem18
    have R19_5 : s19.reg 5 = (addr a.bits) := (keep19 _ (by decide)).trans R18_5
    have R19_11 : s19.reg 11 = (addr a.table) := (keep19 _ (by decide)).trans R18_11
    have R19_7 : s19.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6)) := (keep19 _ (by decide)).trans R18_7
    refine aluStep ha H19 (alu 7 7 6 .OR) (by decide) (by decide) (by decide)
      (decode76 _ H19.board) rfl 7 (by decide) (word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12))
      (retireOR _ s19 H19.agree H19.board 7 7 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s19 4) 7 (s19.reg 7 ||| s19.reg 6) = _
      rw [R19_7,R19_6] <;> rfl
    intro m20 s20 H20 M20 R20_7 keep20
    have mem20 := M20.trans mem19
    have R20_5 : s20.reg 5 = (addr a.bits) := (keep20 _ (by decide)).trans R19_5
    have R20_11 : s20.reg 11 = (addr a.table) := (keep20 _ (by decide)).trans R19_11
    have R20_6 : s20.reg 6 = (word m (loc a 8) <<< 12) := (keep20 _ (by decide)).trans R19_6
    refine aluStep ha H20 (addi 6 5 0) (by decide) (by decide) (by decide)
      (decode80 _ H20.board) rfl 6 (by decide) (addr a.bits)
      (retireAddi _ s20 H20.agree H20.board 6 5 0) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s20 4) 6 (s20.reg 5 + 0) = _
      rw [R20_5,show addr a.bits + 0 = addr a.bits from BitVec.add_zero _] <;> rfl
    intro m21 s21 H21 M21 R21_6 keep21
    have mem21 := M21.trans mem20
    have R21_11 : s21.reg 11 = (addr a.table) := (keep21 _ (by decide)).trans R20_11
    have R21_7 : s21.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12)) := (keep21 _ (by decide)).trans R20_7
    refine aluStep ha H21 (immediate 6 6 255 .ANDI) (by decide) (by decide) (by decide)
      (decode84 _ H21.board) rfl 6 (by decide) ((addr a.bits) &&& 255)
      (retireANDI _ s21 H21.agree H21.board 6 6 255) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s21 4) 6 (s21.reg 6 &&& 255) = _
      rw [R21_6] <;> rfl
    intro m22 s22 H22 M22 R22_6 keep22
    have mem22 := M22.trans mem21
    have R22_11 : s22.reg 11 = (addr a.table) := (keep22 _ (by decide)).trans R21_11
    have R22_7 : s22.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12)) := (keep22 _ (by decide)).trans R21_7
    refine aluStep ha H22 (shift 6 6 3 .SLLI) (by decide) (by decide) (by decide)
      (decode88 _ H22.board) rfl 6 (by decide) (((addr a.bits) &&& 255) <<< 3)
      (retireSll _ s22 H22.agree H22.board 6 6 3) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s22 4) 6 (s22.reg 6 <<< 3) = _
      rw [R22_6] <;> rfl
    intro m23 s23 H23 M23 R23_6 keep23
    have mem23 := M23.trans mem22
    have R23_11 : s23.reg 11 = (addr a.table) := (keep23 _ (by decide)).trans R22_11
    have R23_7 : s23.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12)) := (keep23 _ (by decide)).trans R22_7
    refine aluStep ha H23 (alu 6 11 6 .ADD) (by decide) (by decide) (by decide)
      (decode92 _ H23.board) rfl 6 (by decide) (addr (loc a 0))
      (retireADD _ s23 H23.agree H23.board 6 11 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s23 4) 6 (s23.reg 11 + s23.reg 6) = _
      rw [R23_11,R23_6,show addr a.table + (((addr a.bits) &&& (255 : W)) <<< 3) = addr (loc a 0) from tableAddr he 0] <;> rfl
    intro m24 s24 H24 M24 R24_6 keep24
    have mem24 := M24.trans mem23
    have R24_7 : s24.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12)) := (keep24 _ (by decide)).trans R23_7
    have win24 : RAMWindow (addr (loc a 0)) 8 := by
      rw [show addr (loc a 0) = addr a.table + addr (digit a.bits 0 * 8) from BitVec.ofNat_add ..]
      exact ha.2.2.2.1.offset (locBound a 0)
    refine putStep ha H24 (readAt 6 6 0) (by decide) (by decide) (by decide)
      (decode96 _ H24.board) rfl 6 (by decide) _ _
      (loadField ha H24 6 6 0 (loc a 0) (by rw [R24_6];exact BitVec.add_zero _)
        (he.locFit 0) (he.locAligned 0) win24 (fun _ hp => tableRead hp)
        (u64At m (loc a 0)) (by rw [mem24])) _ ?_
    intro m25 s25 H25 M25 R25_6 keep25
    have mem25 := M25.trans mem24
    have R25_7 : s25.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12)) := (keep25 _ (by decide)).trans R24_7
    refine aluStep ha H25 (shift 6 6 18 .SLLI) (by decide) (by decide) (by decide)
      (decode100 _ H25.board) rfl 6 (by decide) (word m (loc a 0) <<< 18)
      (retireSll _ s25 H25.agree H25.board 6 6 18) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s25 4) 6 (s25.reg 6 <<< 18) = _
      rw [R25_6] <;> rfl
    intro m26 s26 H26 M26 R26_6 keep26
    have mem26 := M26.trans mem25
    have R26_7 : s26.reg 7 = (word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12)) := (keep26 _ (by decide)).trans R25_7
    refine aluStep ha H26 (alu 7 7 6 .OR) (by decide) (by decide) (by decide)
      (decode104 _ H26.board) rfl 7 (by decide) (word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12) ||| (word m (loc a 0) <<< 18))
      (retireOR _ s26 H26.agree H26.board 7 7 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s26 4) 7 (s26.reg 7 ||| s26.reg 6) = _
      rw [R26_7,R26_6] <;> rfl
    intro m27 s27 H27 M27 R27_7 keep27
    have mem27 := M27.trans mem26
    have f27 : Filled m a 0 s27.mem := by rw [mem27];exact empty ..
    have ptr27 : s27.reg 12 = addr a.out :=
      (H27.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    have data27 : s27.reg 7 = addr (value m a 0) := by
      simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      exact R27_7
    refine storeStep ha H27 7 12 0 (by decide) (by decide) (by decide) (decode108 m27 H27.board)
      (cell a 0) (by rw [ptr27];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 0 < 1))
      (he.wordAligned 0) (outputWindow ha 0 (by decide))
      (fun _ h => offsetWrite (by decide : 0 < 1) h) _ data27 _ ?_
    intro m28 s28 H28 mem28 keep28
    have f28 : Filled m a 1 s28.mem := progress f27 he (by decide) mem28
    exact finish0 ha H28 (f28.finish he)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_app_base64url
