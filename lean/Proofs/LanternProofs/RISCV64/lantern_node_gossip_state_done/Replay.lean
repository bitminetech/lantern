import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_gossip_state_done.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_gossip_state_done

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeGossipStateDone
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
    (ins : instruction) (room : i+4 ≤ 112) (align : i%2 = 0)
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 112) (align : i%2 = 0)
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

private def mask (key id : Addr) : Addr := 0 - (if (key - id).toNat < 1 then 1 else 0)
private def captured (key id : Addr) : Addr := mask key id &&& id
private def nz (w : Addr) : Addr := if 0 < w.toNat then 1 else 0

private theorem arithmetic (id key n : Addr) :
    id - captured key id = rest id key ∧
    n - (nz (captured key id) &&& nz n) = decrease id key n := by
  have cap : captured key id = (if id = key then id else 0) := by
    have eq : (key - id).toNat < 1 ↔ id = key := by bv_omega
    unfold captured mask
    simp only [eq]
    split
    · exact BitVec.allOnes_and
    · exact BitVec.zero_and
  rw [cap]
  have nz_eq (x : Addr) : nz x = if x = 0 then 0 else 1 := by
    unfold nz
    split <;> split <;> first | rfl | bv_omega
  have subz (x : Addr) : x - 0 = x := BitVec.sub_zero _
  have andz (x : Addr) : x &&& 0 = 0 := BitVec.and_zero
  have zand (x : Addr) : 0 &&& x = 0 := BitVec.zero_and
  have z : nz 0 = 0 := rfl
  unfold rest decrease
  by_cases eq : id = key
  · rw [ite_eq_left eq,ite_eq_left eq,BitVec.sub_self]
    refine ⟨rfl,?_⟩
    by_cases zero : id = 0
    · rw [ite_eq_right (show ¬(id = key ∧ id ≠ 0 ∧ n ≠ 0) from fun h => h.2.1 zero),zero,z,zand,subz]
    by_cases w : n = 0
    · rw [ite_eq_right (show ¬(id = key ∧ id ≠ 0 ∧ n ≠ 0) from fun h => h.2.2 w),w,z,andz,subz]
    · rw [ite_eq_left ⟨eq,zero,w⟩,nz_eq id,ite_eq_right zero,nz_eq n,ite_eq_right w]
      rfl
  · rw [ite_eq_right eq,ite_eq_right eq,ite_eq_right (fun k => eq k.1),z,zand,subz,subz]
    exact ⟨rfl,rfl⟩

private theorem progress {m mem mem' : Lantern.Reference.Memory} {a : Args} {n : Nat}
    (h : Filled m a n mem) (he : Entry m a) (hn : n < 3)
    (eq : mem' = store64Mem mem (addr (cell a n)) (output m a n)) :
    Filled m a (n+1) mem' := by
  subst mem'
  exact h.next he hn ⟨valueLt m a n,u64At_store64Mem mem _ _ (he.wordFit hn)⟩
    (store64Mem_outside mem _ _ (he.wordFit hn))

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 104 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 104,quiet e 108] := by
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
  have step1 := step32 ag1 bd1 updated 104 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode104 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 108 := advanceAt (s := s1) (i := 104) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 108 (by decide) (by decide) pc2
    wideRet (by decide) (decode108 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 104 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 108 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 108] := by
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
  [rd e 0 a.id,rd e 4 a.rows,rd e 8 (a.rows+48),
   quiet e 12,quiet e 16,quiet e 20,quiet e 24,quiet e 28,quiet e 32,quiet e 36,quiet e 40,quiet e 44,
   wr e 48 (a.rows+48),rd e 52 (a.rows+56),rd e 56 (a.rows+104),
   quiet e 60,quiet e 64,quiet e 68,quiet e 72,quiet e 76,quiet e 80,quiet e 84,quiet e 88,quiet e 92,
   wr e 96 (a.rows+104),wr e 100 a.out,quiet e 104,quiet e 108]


structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q




private theorem aluStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 112) (align : i%2 = 0)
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

private theorem row0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {u : SailMachine} {s : CPU}
    (h : Ready e m a 4 u s) (filled : Filled m a 0 s.mem)
    (val : s.reg 5 = word m a.id)
    (key : u64At s.mem (a.rows+0) = u64At m (a.rows+0))
    (count : u64At s.mem (a.rows+48) = u64At m (a.rows+48))
    (log : List Event)
    (next : ∀ w t, Ready e m a 52 w t → Filled m a 1 t.mem →
      t.reg 5 = leftId m a → (∀ p, ¬Within (a.rows+48) 8 p → t.mem p = s.mem p) → Runs e m a w t log) :
    Runs e m a u s (rd e 4 (a.rows+0) :: rd e 8 (a.rows+48) ::
      quiet e 12 :: quiet e 16 :: quiet e 20 :: quiet e 24 :: quiet e 28 :: quiet e 32 :: quiet e 36 :: quiet e 40 :: quiet e 44 ::
      wr e 48 (a.rows+48) :: log) := by
  let id := word m a.id
  let k := word m (a.rows+0)
  let n := word m (a.rows+48)
  have rows : e.cpu.reg 11 = addr a.rows := ha.2.1.argRegs 1 (by simp [argsList])
  have ptr : s.reg 11 = addr a.rows :=
    (h.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rows
  have win (off : Nat) (bound : off+8 ≤ 112) : RAMWindow (addr (a.rows+off)) 8 := by
    rw [show addr (a.rows+off) = addr a.rows + addr off from BitVec.ofNat_add ..]
    exact ha.2.2.2.1.offset bound
  refine putStep ha h (readAt 6 11 0) (by decide) (by decide) (by decide)
    (decode4 _ h.board) rfl 6 (by decide) _ _
    (loadField ha h 6 11 0 (a.rows+0) (by rw [ptr];exact (BitVec.ofNat_add ..).symm)
      (he.sub (by decide)) (he.align (by decide)) (win _ (by decide))
      (fun _ hp => allowRead (by decide : 0+8 ≤ 112) hp) _ key) _ ?_
  intro u1 s1 h1 mem1 val1 keep1
  refine putStep ha h1 (readAt 7 11 48) (by decide) (by decide) (by decide)
    (decode8 _ h1.board) rfl 7 (by decide) _ _
    (loadField ha h1 7 11 48 (a.rows+48) (by rw [keep1 _ (by decide),ptr];exact (BitVec.ofNat_add ..).symm)
      (he.sub (by decide)) (he.align (by decide)) (win _ (by decide))
      (fun _ hp => allowRead (by decide : 48+8 ≤ 112) hp) (u64At m (a.rows+48)) (by rw [mem1,count])) _ ?_
  intro u2 s2 h2 mem2 val2 keep2
  have R2_5 : s2.reg 5 = id := (keep2 _ (by decide)).trans ((keep1 _ (by decide)).trans val)
  have R2_6 : s2.reg 6 = k := (keep2 _ (by decide)).trans val1
  have R2_7 : s2.reg 7 = n := val2
  refine aluStep ha h2 (alu 6 6 5 .SUB) (by decide) (by decide) (by decide)
    (decode12 _ h2.board) rfl 6 (by decide) (k - id)
    (retireSUB _ s2 h2.agree h2.board 6 6 5) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s2 4) 6 (s2.reg 6 - s2.reg 5) = _
    rw [R2_6,R2_5] <;> rfl
  intro u3 s3 h3 mem3 R3_6 keep3
  have R3_5 : s3.reg 5 = (id) := (keep3 _ (by decide)).trans R2_5
  have R3_7 : s3.reg 7 = (n) := (keep3 _ (by decide)).trans R2_7
  refine aluStep ha h3 (immediate 6 6 1 .SLTIU) (by decide) (by decide) (by decide)
    (decode16 _ h3.board) rfl 6 (by decide) (if (k - id).toNat < 1 then 1 else 0)
    (retireSLTIU _ s3 h3.agree h3.board 6 6 1) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s3 4) 6 (if (s3.reg 6).toNat < 1 then 1 else 0) = _
    rw [R3_6] <;> rfl
  intro u4 s4 h4 mem4 R4_6 keep4
  have R4_5 : s4.reg 5 = (id) := (keep4 _ (by decide)).trans R3_5
  have R4_7 : s4.reg 7 = (n) := (keep4 _ (by decide)).trans R3_7
  refine aluStep ha h4 (alu 6 0 6 .SUB) (by decide) (by decide) (by decide)
    (decode20 _ h4.board) rfl 6 (by decide) (mask k id)
    (retireSUB _ s4 h4.agree h4.board 6 0 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s4 4) 6 (s4.reg 0 - s4.reg 6) = _
    rw [R4_6] <;> rfl
  intro u5 s5 h5 mem5 R5_6 keep5
  have R5_5 : s5.reg 5 = (id) := (keep5 _ (by decide)).trans R4_5
  have R5_7 : s5.reg 7 = (n) := (keep5 _ (by decide)).trans R4_7
  refine aluStep ha h5 (alu 6 6 5 .AND) (by decide) (by decide) (by decide)
    (decode24 _ h5.board) rfl 6 (by decide) (captured k id)
    (retireAND _ s5 h5.agree h5.board 6 6 5) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s5 4) 6 (s5.reg 6 &&& s5.reg 5) = _
    rw [R5_6,R5_5] <;> rfl
  intro u6 s6 h6 mem6 R6_6 keep6
  have R6_5 : s6.reg 5 = (id) := (keep6 _ (by decide)).trans R5_5
  have R6_7 : s6.reg 7 = (n) := (keep6 _ (by decide)).trans R5_7
  refine aluStep ha h6 (alu 5 5 6 .SUB) (by decide) (by decide) (by decide)
    (decode28 _ h6.board) rfl 5 (by decide) (id - captured k id)
    (retireSUB _ s6 h6.agree h6.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s6 4) 5 (s6.reg 5 - s6.reg 6) = _
    rw [R6_5,R6_6] <;> rfl
  intro u7 s7 h7 mem7 R7_5 keep7
  have R7_6 : s7.reg 6 = (captured k id) := (keep7 _ (by decide)).trans R6_6
  have R7_7 : s7.reg 7 = (n) := (keep7 _ (by decide)).trans R6_7
  refine aluStep ha h7 (alu 6 0 6 .SLTU) (by decide) (by decide) (by decide)
    (decode32 _ h7.board) rfl 6 (by decide) (nz (captured k id))
    (retireSLTU _ s7 h7.agree h7.board 6 0 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s7 4) 6 (if 0 < (s7.reg 6).toNat then 1 else 0) = _
    rw [R7_6] <;> rfl
  intro u8 s8 h8 mem8 R8_6 keep8
  have R8_5 : s8.reg 5 = (id - captured k id) := (keep8 _ (by decide)).trans R7_5
  have R8_7 : s8.reg 7 = (n) := (keep8 _ (by decide)).trans R7_7
  refine aluStep ha h8 (alu 28 0 7 .SLTU) (by decide) (by decide) (by decide)
    (decode36 _ h8.board) rfl 28 (by decide) (nz n)
    (retireSLTU _ s8 h8.agree h8.board 28 0 7) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s8 4) 28 (if 0 < (s8.reg 7).toNat then 1 else 0) = _
    rw [R8_7] <;> rfl
  intro u9 s9 h9 mem9 R9_28 keep9
  have R9_5 : s9.reg 5 = (id - captured k id) := (keep9 _ (by decide)).trans R8_5
  have R9_6 : s9.reg 6 = (nz (captured k id)) := (keep9 _ (by decide)).trans R8_6
  have R9_7 : s9.reg 7 = (n) := (keep9 _ (by decide)).trans R8_7
  refine aluStep ha h9 (alu 6 6 28 .AND) (by decide) (by decide) (by decide)
    (decode40 _ h9.board) rfl 6 (by decide) (nz (captured k id) &&& nz n)
    (retireAND _ s9 h9.agree h9.board 6 6 28) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s9 4) 6 (s9.reg 6 &&& s9.reg 28) = _
    rw [R9_6,R9_28] <;> rfl
  intro u10 s10 h10 mem10 R10_6 keep10
  have R10_5 : s10.reg 5 = (id - captured k id) := (keep10 _ (by decide)).trans R9_5
  have R10_7 : s10.reg 7 = (n) := (keep10 _ (by decide)).trans R9_7
  refine aluStep ha h10 (alu 7 7 6 .SUB) (by decide) (by decide) (by decide)
    (decode44 _ h10.board) rfl 7 (by decide) (n - (nz (captured k id) &&& nz n))
    (retireSUB _ s10 h10.agree h10.board 7 7 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s10 4) 7 (s10.reg 7 - s10.reg 6) = _
    rw [R10_7,R10_6] <;> rfl
  intro u11 s11 h11 mem11 R11_7 keep11
  have R11_5 : s11.reg 5 = (id - captured k id) := (keep11 _ (by decide)).trans R10_5
  have p11 : s11.reg 11 = addr a.rows :=
    (h11.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rows
  have M : s11.mem = s.mem := by rw [mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]
  have result11 : s11.reg 7 = output m a 0 := R11_7.trans (arithmetic id k n).2
  refine storeStep ha h11 7 11 48 (by decide) (by decide) (by decide) (decode48 _ h11.board)
    (a.rows+48) (by rw [p11];exact (BitVec.ofNat_add ..).symm)
    (he.sub (by decide)) (he.align (by decide)) (win _ (by decide))
    (fun _ hp => offsetWrite (by decide : 0 < 3) hp) _ result11 _ ?_
  intro u12 s12 h12 mem12 keep12
  rw [M] at mem12
  refine next _ _ h12 (progress filled he (by decide) mem12)
    ((keep12 5).trans (R11_5.trans (arithmetic id k n).1)) ?_
  rw [mem12];exact store64Mem_outside _ _ _ (he.sub (by decide))

private theorem row1 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {u : SailMachine} {s : CPU}
    (h : Ready e m a 52 u s) (filled : Filled m a 1 s.mem)
    (val : s.reg 5 = leftId m a)
    (key : u64At s.mem (a.rows+56) = u64At m (a.rows+56))
    (count : u64At s.mem (a.rows+104) = u64At m (a.rows+104))
    (log : List Event)
    (next : ∀ w t, Ready e m a 100 w t → Filled m a 2 t.mem →
      t.reg 5 = output m a 2 → (∀ p, ¬Within (a.rows+104) 8 p → t.mem p = s.mem p) → Runs e m a w t log) :
    Runs e m a u s (rd e 52 (a.rows+56) :: rd e 56 (a.rows+104) ::
      quiet e 60 :: quiet e 64 :: quiet e 68 :: quiet e 72 :: quiet e 76 :: quiet e 80 :: quiet e 84 :: quiet e 88 :: quiet e 92 ::
      wr e 96 (a.rows+104) :: log) := by
  let id := leftId m a
  let k := word m (a.rows+56)
  let n := word m (a.rows+104)
  have rows : e.cpu.reg 11 = addr a.rows := ha.2.1.argRegs 1 (by simp [argsList])
  have ptr : s.reg 11 = addr a.rows :=
    (h.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rows
  have win (off : Nat) (bound : off+8 ≤ 112) : RAMWindow (addr (a.rows+off)) 8 := by
    rw [show addr (a.rows+off) = addr a.rows + addr off from BitVec.ofNat_add ..]
    exact ha.2.2.2.1.offset bound
  refine putStep ha h (readAt 6 11 56) (by decide) (by decide) (by decide)
    (decode52 _ h.board) rfl 6 (by decide) _ _
    (loadField ha h 6 11 56 (a.rows+56) (by rw [ptr];exact (BitVec.ofNat_add ..).symm)
      (he.sub (by decide)) (he.align (by decide)) (win _ (by decide))
      (fun _ hp => allowRead (by decide : 56+8 ≤ 112) hp) _ key) _ ?_
  intro u1 s1 h1 mem1 val1 keep1
  refine putStep ha h1 (readAt 7 11 104) (by decide) (by decide) (by decide)
    (decode56 _ h1.board) rfl 7 (by decide) _ _
    (loadField ha h1 7 11 104 (a.rows+104) (by rw [keep1 _ (by decide),ptr];exact (BitVec.ofNat_add ..).symm)
      (he.sub (by decide)) (he.align (by decide)) (win _ (by decide))
      (fun _ hp => allowRead (by decide : 104+8 ≤ 112) hp) (u64At m (a.rows+104)) (by rw [mem1,count])) _ ?_
  intro u2 s2 h2 mem2 val2 keep2
  have R2_5 : s2.reg 5 = id := (keep2 _ (by decide)).trans ((keep1 _ (by decide)).trans val)
  have R2_6 : s2.reg 6 = k := (keep2 _ (by decide)).trans val1
  have R2_7 : s2.reg 7 = n := val2
  refine aluStep ha h2 (alu 6 6 5 .SUB) (by decide) (by decide) (by decide)
    (decode60 _ h2.board) rfl 6 (by decide) (k - id)
    (retireSUB _ s2 h2.agree h2.board 6 6 5) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s2 4) 6 (s2.reg 6 - s2.reg 5) = _
    rw [R2_6,R2_5] <;> rfl
  intro u3 s3 h3 mem3 R3_6 keep3
  have R3_5 : s3.reg 5 = (id) := (keep3 _ (by decide)).trans R2_5
  have R3_7 : s3.reg 7 = (n) := (keep3 _ (by decide)).trans R2_7
  refine aluStep ha h3 (immediate 6 6 1 .SLTIU) (by decide) (by decide) (by decide)
    (decode64 _ h3.board) rfl 6 (by decide) (if (k - id).toNat < 1 then 1 else 0)
    (retireSLTIU _ s3 h3.agree h3.board 6 6 1) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s3 4) 6 (if (s3.reg 6).toNat < 1 then 1 else 0) = _
    rw [R3_6] <;> rfl
  intro u4 s4 h4 mem4 R4_6 keep4
  have R4_5 : s4.reg 5 = (id) := (keep4 _ (by decide)).trans R3_5
  have R4_7 : s4.reg 7 = (n) := (keep4 _ (by decide)).trans R3_7
  refine aluStep ha h4 (alu 6 0 6 .SUB) (by decide) (by decide) (by decide)
    (decode68 _ h4.board) rfl 6 (by decide) (mask k id)
    (retireSUB _ s4 h4.agree h4.board 6 0 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s4 4) 6 (s4.reg 0 - s4.reg 6) = _
    rw [R4_6] <;> rfl
  intro u5 s5 h5 mem5 R5_6 keep5
  have R5_5 : s5.reg 5 = (id) := (keep5 _ (by decide)).trans R4_5
  have R5_7 : s5.reg 7 = (n) := (keep5 _ (by decide)).trans R4_7
  refine aluStep ha h5 (alu 6 6 5 .AND) (by decide) (by decide) (by decide)
    (decode72 _ h5.board) rfl 6 (by decide) (captured k id)
    (retireAND _ s5 h5.agree h5.board 6 6 5) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s5 4) 6 (s5.reg 6 &&& s5.reg 5) = _
    rw [R5_6,R5_5] <;> rfl
  intro u6 s6 h6 mem6 R6_6 keep6
  have R6_5 : s6.reg 5 = (id) := (keep6 _ (by decide)).trans R5_5
  have R6_7 : s6.reg 7 = (n) := (keep6 _ (by decide)).trans R5_7
  refine aluStep ha h6 (alu 5 5 6 .SUB) (by decide) (by decide) (by decide)
    (decode76 _ h6.board) rfl 5 (by decide) (id - captured k id)
    (retireSUB _ s6 h6.agree h6.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s6 4) 5 (s6.reg 5 - s6.reg 6) = _
    rw [R6_5,R6_6] <;> rfl
  intro u7 s7 h7 mem7 R7_5 keep7
  have R7_6 : s7.reg 6 = (captured k id) := (keep7 _ (by decide)).trans R6_6
  have R7_7 : s7.reg 7 = (n) := (keep7 _ (by decide)).trans R6_7
  refine aluStep ha h7 (alu 6 0 6 .SLTU) (by decide) (by decide) (by decide)
    (decode80 _ h7.board) rfl 6 (by decide) (nz (captured k id))
    (retireSLTU _ s7 h7.agree h7.board 6 0 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s7 4) 6 (if 0 < (s7.reg 6).toNat then 1 else 0) = _
    rw [R7_6] <;> rfl
  intro u8 s8 h8 mem8 R8_6 keep8
  have R8_5 : s8.reg 5 = (id - captured k id) := (keep8 _ (by decide)).trans R7_5
  have R8_7 : s8.reg 7 = (n) := (keep8 _ (by decide)).trans R7_7
  refine aluStep ha h8 (alu 28 0 7 .SLTU) (by decide) (by decide) (by decide)
    (decode84 _ h8.board) rfl 28 (by decide) (nz n)
    (retireSLTU _ s8 h8.agree h8.board 28 0 7) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s8 4) 28 (if 0 < (s8.reg 7).toNat then 1 else 0) = _
    rw [R8_7] <;> rfl
  intro u9 s9 h9 mem9 R9_28 keep9
  have R9_5 : s9.reg 5 = (id - captured k id) := (keep9 _ (by decide)).trans R8_5
  have R9_6 : s9.reg 6 = (nz (captured k id)) := (keep9 _ (by decide)).trans R8_6
  have R9_7 : s9.reg 7 = (n) := (keep9 _ (by decide)).trans R8_7
  refine aluStep ha h9 (alu 6 6 28 .AND) (by decide) (by decide) (by decide)
    (decode88 _ h9.board) rfl 6 (by decide) (nz (captured k id) &&& nz n)
    (retireAND _ s9 h9.agree h9.board 6 6 28) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s9 4) 6 (s9.reg 6 &&& s9.reg 28) = _
    rw [R9_6,R9_28] <;> rfl
  intro u10 s10 h10 mem10 R10_6 keep10
  have R10_5 : s10.reg 5 = (id - captured k id) := (keep10 _ (by decide)).trans R9_5
  have R10_7 : s10.reg 7 = (n) := (keep10 _ (by decide)).trans R9_7
  refine aluStep ha h10 (alu 7 7 6 .SUB) (by decide) (by decide) (by decide)
    (decode92 _ h10.board) rfl 7 (by decide) (n - (nz (captured k id) &&& nz n))
    (retireSUB _ s10 h10.agree h10.board 7 7 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s10 4) 7 (s10.reg 7 - s10.reg 6) = _
    rw [R10_7,R10_6] <;> rfl
  intro u11 s11 h11 mem11 R11_7 keep11
  have R11_5 : s11.reg 5 = (id - captured k id) := (keep11 _ (by decide)).trans R10_5
  have p11 : s11.reg 11 = addr a.rows :=
    (h11.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rows
  have M : s11.mem = s.mem := by rw [mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]
  have result11 : s11.reg 7 = output m a 1 := R11_7.trans (arithmetic id k n).2
  refine storeStep ha h11 7 11 104 (by decide) (by decide) (by decide) (decode96 _ h11.board)
    (a.rows+104) (by rw [p11];exact (BitVec.ofNat_add ..).symm)
    (he.sub (by decide)) (he.align (by decide)) (win _ (by decide))
    (fun _ hp => offsetWrite (by decide : 1 < 3) hp) _ result11 _ ?_
  intro u12 s12 h12 mem12 keep12
  rw [M] at mem12
  refine next _ _ h12 (progress filled he (by decide) mem12)
    ((keep12 5).trans (R11_5.trans (arithmetic id k n).1)) ?_
  rw [mem12];exact store64Mem_outside _ _ _ (he.sub (by decide))

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.id := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by


    have out : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
    refine putStep ha H0 (readAt 5 10 0) (by decide) (by decide) (by decide)
      (decode0 m0 H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 0 a.id (by rw [input];exact BitVec.add_zero _)
        he.idFit he.idAligned ha.2.2.1 (fun _ hp => .inl hp) (u64At m a.id) (by rw [mem0])) _ ?_
    intro m4 s4 H4 mem4 val4 keep4
    have M4 := mem4.trans mem0
    refine row0 ha he H4 (by rw [M4];exact empty ..) val4 (by rw [M4]) (by rw [M4]) _ ?_
    intro m52 s52 H52 f52 v52 first
    rw [M4] at first
    refine row1 ha he H52 f52 v52 (nextRow he first (by decide) (by decide))
      (nextRow he first (by decide) (by decide)) _ ?_
    intro m100 s100 H100 f100 v100 _
    have ptr : s100.reg 12 = addr a.out :=
      (H100.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
    refine storeStep ha H100 5 12 0 (by decide) (by decide) (by decide) (decode100 _ H100.board)
      a.out (by rw [ptr];exact BitVec.add_zero _) he.outFit he.outAligned ha.2.2.2.2
      (fun _ hp => .inl hp) _ v100 _ ?_
    intro m104 s104 H104 mem104 _
    exact finish0 ha H104 ((progress f100 he (by decide) mem104).finish he)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_gossip_state_done
