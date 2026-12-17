import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_pool_drop.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_pool_drop

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePoolDrop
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
  intro k x y z w t u29
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t u29)

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 72) (align : i%2 = 0)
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 72) (align : i%2 = 0)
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

private theorem branch {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (x y : Reg) (imm : BitVec 13) (room : i+4 ≤ 72) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (br x y imm .BNE))
    (even : (imm.signExtend 64).toNat % 2 = 0)
    (dest : Nat) (dst : addr i + imm.signExtend 64 = addr dest)
    (log : List Event) (next : ∀ w t, Ready e m a (if s.reg x ≠ s.reg y then dest else i+4) w t →
      t.mem = s.mem → (∀ j, t.reg j = s.reg j) → Runs e m a w t log) :
    Runs e m a u s (quiet e i :: log) := by
  have code := h.code ha
  have pcEven : s.pc.toNat % 2 = 0 := by
    have hb := code.aligned
    rw [h.pc,pcAt,pcNat code (by omega)]; omega
  obtain ⟨w,rt,bw,aw,sys⟩ := lantern_store_size.retireBne u s h.agree h.board x y imm even pcEven
  have st := step32 h.agree h.board code i align room h.pc _ wide decode rt
  let k := if s.reg x ≠ s.reg y then dest else i+4
  let t := { s with pc := pcAt e k }
  have cpu : cpuStep s (br x y imm .BNE) = t := by
    change (if decide (s.reg x ≠ s.reg y) then {s with pc := s.pc + imm.signExtend 64} else cpuAdvance s 4) = _
    unfold t k
    by_cases eq : s.reg x ≠ s.reg y
    · rw [decide_eq_true eq,ite_eq_left rfl,ite_eq_left eq,h.pc,pcAt,BitVec.add_assoc,dst];rfl
    · rw [decide_eq_false eq,ite_eq_right Bool.false_ne_true,ite_eq_right eq]
      exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) h.pc 4)
  change StateAgrees e.canRead w (cpuStep s (br x y imm .BNE)) at aw
  rw [cpu] at aw
  have obs : (⟨s.pc,s.reg 2,accesses s (br x y imm .BNE),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  obtain ⟨f,wk,abi,sy,rest⟩ := next w t ⟨rfl,h.frame,h.saved,aw,bw⟩ rfl (fun _ => rfl)
  exact ⟨f,toNext (e := e) st aw cpu rfl obs wk,abi,sys.trans sy,rest⟩


private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 64 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 64,quiet e 68] := by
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
  have step1 := step32 ag1 bd1 updated 64 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode64 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 68 := advanceAt (s := s1) (i := 64) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 68 (by decide) (by decide) pc2
    wideRet (by decide) (decode68 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 64 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 68 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 68] := by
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





def probe (e : Env) (a : Args) (j : Nat) : List Event :=
  [quiet e 28,quiet e 32,quiet e 36,rd e 40 (row a j),quiet e 44]
def again (e : Env) : List Event := [quiet e 48,quiet e 52]
def stop (e : Env) (a : Args) : List Event :=
  [wr e 56 a.count,wr e 60 a.out,quiet e 64,quiet e 68]
def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  scan m a (probe e a) (again e) (stop e a)
def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  rd e 0 a.index :: quiet e 4 :: quiet e 8 :: quiet e 12 :: rd e 16 (row a a.pos+16) ::
  wr e 20 (row a a.pos) :: rd e 24 a.count :: loopLog e m a a.len

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q




private theorem aluStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 72) (align : i%2 = 0)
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


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i : Nat}

private theorem Ready.arg (ha : admitted e m a) (h : Ready e m a i u s) :
    s.reg 11 = addr a.count ∧ s.reg 12 = addr a.rows ∧ s.reg 13 = addr a.out := by
  refine ⟨?_,?_,?_⟩
  · exact (h.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  · exact (h.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 2 (by simp [argsList]))
  · exact (h.saved 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 3 (by simp [argsList]))

private theorem win (ha : admitted e m a) {j : Nat} (hj : j < a.len) :
    RAMWindow (addr (row a j)) 8 := by
  unfold row addr
  rw [BitVec.ofNat_add]
  exact ha.2.2.2.2.1.offset (by omega : j*96+8 ≤ a.len*96)

private theorem progress {f f' : Lantern.Reference.Memory} {n : Nat}
    (h : Filled m a n f) (he : Entry m a) (hn : n < 3)
    (eq : f' = store64Mem f (addr (cell a n)) (addr (value m a n))) :
    Filled m a (n+1) f' := by
  subst f'
  exact h.next he hn
    ⟨valueLt he n,(u64At_store64Mem f _ _ (he.wordFit hn)).trans (Nat.mod_eq_of_lt (valueLt he n))⟩
    (store64Mem_outside f _ _ (he.wordFit hn))

private theorem finish (ha : admitted e m a) (he : Entry m a) (h : Ready e m a 56 u s)
    (hc : Cleared m a s.mem) (id : s.reg 28 = addr (data m a))
    (count : s.reg 29 = addr (kept m a a.len)) : Runs e m a u s (stop e a) := by
  refine storeStep ha h 29 11 0 (by decide) (by decide) (by decide) (decode56 _ h.board)
    a.count (by rw [(h.arg ha).1];exact BitVec.add_zero _) he.countFit he.countAligned ha.2.2.2.1
    (fun _ hp => .inr (.inl hp)) _ count _ ?_
  intro u1 s1 h1 mem1 keep1
  have f := progress hc.first he (by decide) mem1
  refine storeStep ha h1 28 13 0 (by decide) (by decide) (by decide) (decode60 _ h1.board)
    a.out (by rw [(h1.arg ha).2.2];exact BitVec.add_zero _) he.outFit he.outAligned ha.2.2.2.2.2
    (fun _ hp => .inr (.inr hp)) _ ((keep1 28).trans id) _ ?_
  intro u2 s2 h2 mem2 _
  exact finish0 ha h2 ((progress f he (by decide) mem2).finish he)

private theorem strideMul {j : Nat} (hj : j < 2^64) :
    mult_to_bits_half (l := 64) .Signed .Signed (addr j) (addr 96) .Low = addr (j*96) := by
  rw [mult_signed_low,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj,show (addr 96).toNat = 96 by rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat]

open lantern_store_size (multiply mulOp retireMultiply)

private theorem walk (ha : admitted e m a) (he : Entry m a) (j : Nat) (hj : j < a.len)
    (h : Ready e m a 28 u s) (hc : Cleared m a s.mem)
    (id : s.reg 28 = addr (data m a)) (stride : s.reg 6 = addr 96) (count : s.reg 29 = addr (j+1))
    (answer : kept m a a.len = kept m a (j+1)) :
    Runs e m a u s (loopLog e m a (j+1)) := by
  induction j using Nat.strongRecOn generalizing s u with
  | ind j ih =>
  rw [loopLog,scan]
  have lt := Nat.lt_trans hj he.bound
  refine aluStep ha h (addi 5 29 4095) (by decide) (by decide) (by decide)
    (decode28 _ h.board) rfl 5 (by decide) (addr j)
    (retireAddi _ s h.agree h.board 5 29 4095) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s 4) 5 (s.reg 29 + 18446744073709551615#64) = _
    rw [count]
    unfold addr
    rw [BitVec.ofNat_add,BitVec.add_assoc,show (BitVec.ofNat 64 1 + 18446744073709551615#64) = 0#64 by decide,BitVec.add_zero]
  intro u1 s1 h1 m1 val1 k1
  refine aluStep ha h1 (multiply 7 mulOp) (by decide) (by decide) (by decide)
    (decode32 _ h1.board) rfl 7 (by decide) (addr (j*96))
    (retireMultiply _ s1 h1.agree h1.board 7 mulOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s1 4) 7 (mult_to_bits_half (l := 64) .Signed .Signed (s1.reg 5) (s1.reg 6) .Low) = _
    rw [val1,k1 6 (by decide),stride,strideMul lt]
  intro u2 s2 h2 m2 val2 k2
  refine aluStep ha h2 (alu 7 12 7 .ADD) (by decide) (by decide) (by decide)
    (decode36 _ h2.board) rfl 7 (by decide) (addr (row a j))
    (retireAdd _ s2 h2.agree h2.board 7 12 7) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s2 4) 7 (s2.reg 12 + s2.reg 7) = _
    rw [(h2.arg ha).2.1,val2,← BitVec.ofNat_add];rfl
  intro u3 s3 h3 m3 val3 k3
  refine putStep ha h3 (readAt 7 7 0) (by decide) (by decide) (by decide) (decode40 _ h3.board)
    rfl 7 (by decide) _ _ (loadField ha h3 7 7 0 (row a j) (by rw [val3];exact BitVec.add_zero _)
      (he.fit hj) (align he j) (win ha hj) (fun _ hp => allowRead hj hp)
      (topic m a j) (by rw [m3,m2,m1,hc.read he hj])) _ ?_
  intro u4 s4 h4 m4 val4 k4
  refine branch ha h4 7 0 12 (by decide) (by decide) (by decide) (decode44 _ h4.board) (by decide)
    56 (by decide) _ ?_
  intro u5 s5 h5 m5 k5
  have hc5 : Cleared m a s5.mem := by rw [m5,m4,m3,m2,m1];exact hc
  have id5 : s5.reg 28 = addr (data m a) := by
    rw [k5,k4 _ (by decide),k3 _ (by decide),k2 _ (by decide),k1 _ (by decide),id]
  have status : s4.reg 7 = s4.reg 0 ↔ topic m a j = 0 := by
    have bound : topic m a j < 2^64 := by rw [← hc.read he hj];exact SeenSize.u64At_lt _ _
    rw [val4,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound];rfl
  have result : kept m a a.len = if topic m a j = 0 then kept m a j else j+1 := by
    rw [answer];exact trim.eq_2 _ _
  by_cases z : topic m a j = 0
  · rw [ite_eq_left z] at result ⊢
    rw [ite_eq_right (fun ne => ne (status.mpr z))] at h5
    have value5 : s5.reg 5 = addr j := by
      rw [k5,k4 _ (by decide),k3 _ (by decide),k2 _ (by decide),val1]
    refine aluStep ha h5 (addi 29 5 0) (by decide) (by decide) (by decide)
      (decode48 _ h5.board) rfl 29 (by decide) (addr j)
      (retireAddi _ s5 h5.agree h5.board 29 5 0) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s5 4) 29 (s5.reg 5 + 0#64) = _
      rw [value5,BitVec.add_zero]
    intro u6 s6 h6 m6 val6 k6
    refine branch ha h6 29 0 8168 (by decide) (by decide) (by decide) (decode52 _ h6.board) (by decide)
      28 (by decide) _ ?_
    intro u7 s7 h7 m7 k7
    have hc7 : Cleared m a s7.mem := by rw [m7,m6];exact hc5
    have id7 : s7.reg 28 = addr (data m a) := by rw [k7,k6 _ (by decide),id5]
    have stride7 : s7.reg 6 = addr 96 := by
      rw [k7,k6 _ (by decide),k5,k4 _ (by decide),k3 _ (by decide),k2 _ (by decide),k1 _ (by decide),stride]
    have flag : s6.reg 29 = s6.reg 0 ↔ j = 0 := by
      rw [val6,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt];rfl
    cases j with
    | zero =>
      rw [ite_eq_right (fun ne => ne (flag.mpr rfl))] at h7
      exact finish ha he h7 hc7 id7 (by rw [result,k7];exact val6)
    | succ k =>
      rw [ite_eq_left (mt flag.mp (Nat.succ_ne_zero k))] at h7
      exact ih k (by omega) (by omega) h7 hc7 id7 stride7 ((k7 29).trans val6) result
  · rw [ite_eq_right z] at result ⊢
    rw [ite_eq_left (mt status.mp z)] at h5
    refine finish ha he h5 hc5 id5 ?_
    rw [k5,k4 _ (by decide),k3 _ (by decide),k2 _ (by decide),k1 _ (by decide),count,result]

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.index := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by



    refine putStep ha H0 (readAt 5 10 0) (by decide) (by decide) (by decide)
      (decode0 _ H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 0 a.index (by rw [input];exact BitVec.add_zero _) he.indexFit he.indexAligned
        ha.2.2.1 (fun _ hp => .inl hp) a.pos (by rw [mem0,he.selected])) _ ?_
    intro u1 s1 h1 m1 val1 k1
    refine aluStep ha h1 (addi 6 0 96) (by decide) (by decide) (by decide)
      (decode4 _ h1.board) rfl 6 (by decide) (addr 96)
      (retireAddi _ s1 h1.agree h1.board 6 0 96) rfl rfl _ ?_
    intro u2 s2 h2 m2 val2 k2
    refine aluStep ha h2 (multiply 7 mulOp) (by decide) (by decide) (by decide)
      (decode8 _ h2.board) rfl 7 (by decide) (addr (a.pos*96))
      (retireMultiply _ s2 h2.agree h2.board 7 mulOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s2 4) 7 (mult_to_bits_half (l := 64) .Signed .Signed (s2.reg 5) (s2.reg 6) .Low) = _
      rw [k2 5 (by decide),val1,val2,strideMul (Nat.lt_trans he.valid he.bound)]
    intro u3 s3 h3 m3 val3 k3
    refine aluStep ha h3 (alu 7 12 7 .ADD) (by decide) (by decide) (by decide)
      (decode12 _ h3.board) rfl 7 (by decide) (addr (row a a.pos))
      (retireAdd _ s3 h3.agree h3.board 7 12 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s3 4) 7 (s3.reg 12 + s3.reg 7) = _
      rw [(h3.arg ha).2.1,val3,← BitVec.ofNat_add];rfl
    intro u4 s4 h4 m4 val4 k4
    have fit := he.valid
    have region : RAMWindow (addr (row a a.pos+16)) 8 := by
      unfold row addr
      rw [Nat.add_assoc,BitVec.ofNat_add]
      exact ha.2.2.2.2.1.offset (by omega : a.pos*96+16+8 ≤ a.len*96)
    refine putStep ha h4 (readAt 28 7 16) (by decide) (by decide) (by decide) (decode16 _ h4.board)
      rfl 28 (by decide) _ _ (loadField ha h4 28 7 16 (row a a.pos+16)
        (by rw [val4];exact (BitVec.ofNat_add ..).symm)
        he.dataFit (by have := align he a.pos;omega) region (fun _ hp => allowData he hp)
        (data m a) (by rw [m4,m3,m2,m1,mem0];rfl)) _ ?_
    intro u5 s5 h5 m5 val5 k5
    have mem : s5.mem = m := by rw [m5,m4,m3,m2,m1,mem0]
    refine storeStep ha h5 0 7 0 (by decide) (by decide) (by decide) (decode20 _ h5.board)
      (row a a.pos) (by rw [k5 _ (by decide),val4];exact BitVec.add_zero _)
      (he.fit he.valid) (align he _) (win ha he.valid) (fun _ hp => .inl hp) 0 rfl _ ?_
    intro u6 s6 h6 m6 k6
    rw [mem] at m6
    have hc : Cleared m a s6.mem :=
      ⟨progress (empty ..) he (by decide) m6,by rw [m6];exact store64Mem_outside _ _ _ (he.fit he.valid)⟩
    refine putStep ha h6 (readAt 29 11 0) (by decide) (by decide) (by decide) (decode24 _ h6.board)
      rfl 29 (by decide) _ _ (loadField ha h6 29 11 0 a.count
        (by rw [(h6.arg ha).1];exact BitVec.add_zero _)
        he.countFit he.countAligned ha.2.2.2.1 (fun _ hp => .inr (.inl hp))
        a.len (hc.length he)) _ ?_
    intro u7 s7 h7 m7 val7 k7
    obtain ⟨j,ej⟩ : ∃ j, a.len = j+1 := ⟨a.len-1,by omega⟩
    rw [ej] at val7 ⊢
    refine walk ha he j (by omega) h7 (by rw [m7];exact hc) ?_ ?_ val7 (by rw [ej])
    · rw [k7 _ (by decide),k6,val5]
    · rw [k7 _ (by decide),k6,k5 _ (by decide),k4 _ (by decide),k3 _ (by decide),val2]

  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_pool_drop
