import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_attnets_set.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_attnets_set

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeAttnetsSet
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
    SystemRegistersAgree u f.sail ∧ Post m a (f.cpu.reg 10).toNat f.cpu.mem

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
    (ins : instruction) (room : i+4 ≤ 48) (align : i%2 = 0)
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 48) (align : i%2 = 0)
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
    (x y : Reg) (imm : BitVec 13) (room : i+4 ≤ 48) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (br x y imm .BEQ))
    (even : (imm.signExtend 64).toNat % 2 = 0)
    (dest : Nat) (dst : addr i + imm.signExtend 64 = addr dest)
    (log : List Event) (next : ∀ w t, Ready e m a (if s.reg x = s.reg y then dest else i+4) w t →
      t.mem = s.mem → (∀ j, t.reg j = s.reg j) → Runs e m a w t log) :
    Runs e m a u s (quiet e i :: log) := by
  have code := h.code ha
  have pcEven : s.pc.toNat % 2 = 0 := by
    have hb := code.aligned
    rw [h.pc,pcAt,pcNat code (by omega)]; omega
  obtain ⟨w,rt,bw,aw,sys⟩ := retireBeq u s h.agree h.board x y imm even pcEven
  have st := step32 h.agree h.board code i align room h.pc _ wide decode rt
  let k := if s.reg x = s.reg y then dest else i+4
  let t := { s with pc := pcAt e k }
  have cpu : cpuStep s (br x y imm .BEQ) = t := by
    change (if decide (s.reg x = s.reg y) then {s with pc := s.pc + imm.signExtend 64} else cpuAdvance s 4) = _
    unfold t k
    by_cases eq : s.reg x = s.reg y
    · rw [decide_eq_true eq,ite_eq_left rfl,ite_eq_left eq,h.pc,pcAt,BitVec.add_assoc,dst];rfl
    · rw [decide_eq_false eq,ite_eq_right Bool.false_ne_true,ite_eq_right eq]
      exact congrArg (fun pc => {s with pc := pc}) (advanceAt (s := s) h.pc 4)
  rw [cpu] at aw
  have obs : (⟨s.pc,s.reg 2,accesses s (br x y imm .BEQ),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  obtain ⟨f,wk,abi,sy,rest⟩ := next w t ⟨rfl,h.frame,h.saved,aw,bw⟩ rfl (fun _ => rfl)
  exact ⟨f,toNext (e := e) st aw cpu rfl obs wk,abi,sys.trans sy,rest⟩

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 32 m1 s1)
    (post : Post m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 32,quiet e 36] := by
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
  have step1 := step32 ag1 bd1 updated 32 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode32 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 36 := advanceAt (s := s1) (i := 32) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 36 (by decide) (by decide) pc2
    wideRet (by decide) (decode36 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 32 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 36 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 36] := by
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
    exact post




private theorem finish4 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 40 m1 s1)
    (post : Post m a 4 s1.mem) :
    Runs e m a m1 s1 [quiet e 40,quiet e 44] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 4) 10 4
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 4
  have step1 := step32 ag1 bd1 updated 40 (by decide) (by decide) pc1
    (addi 10 0 4) (by decide) (decode40 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 4) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 4)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 4)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 44 := advanceAt (s := s1) (i := 40) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 4 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 44 (by decide) (by decide) pc2
    wideRet (by decide) (decode44 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 4), none⟩ : Event) = quiet e 40 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 44 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 44] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  refine ⟨final,toNext (e := e) step1 ag2 cpu1 rfl obs1 last,⟨?_,?_⟩,sys1.trans sys2,?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

  · have hz : final.cpu.reg 10 = 4 := putSelf s1 4 10 4 (by decide)
    rw [hz]
    exact post




def events (e : Env) (a : Args) (path : Path) : List Event :=
  rd e 0 a.requested :: rd e 4 a.current :: quiet e 8 ::
  match path with
  | .same => [quiet e 32,quiet e 36]
  | .full => [rd e 12 a.seq,quiet e 16,quiet e 20,quiet e 40,quiet e 44]
  | .update => [rd e 12 a.seq,quiet e 16,quiet e 20,wr e 24 a.current,wr e 28 a.seq,quiet e 32,quiet e 36]

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := events e a (route m a)

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : Post m a (final.cpu.reg 10).toNat final.cpu.mem




theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.requested := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by


    have current : e.cpu.reg 11 = addr a.current := h.argRegs 1 (by simp [argsList])
    have seq : e.cpu.reg 12 = addr a.seq := h.argRegs 2 (by simp [argsList])
    refine putStep ha H0 (readAt 5 10 0) (by decide) (by decide) (by decide)
      (decode0 m0 H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 0 a.requested (by rw [input];exact BitVec.add_zero _)
        he.requestFit he.requestAligned ha.2.2.1
        (fun _ hp => .inl hp) (u64At m a.requested) (by rw [mem0])) _ ?_
    intro m4 s4 H4 mem4 val4 keep4
    have ptr4 : s4.reg 11 = addr a.current := (keep4 _ (by decide)).trans current
    refine putStep ha H4 (readAt 6 11 0) (by decide) (by decide) (by decide)
      (decode4 m4 H4.board) rfl 6 (by decide) _ _
      (loadField ha H4 6 11 0 a.current (by rw [ptr4];exact BitVec.add_zero _)
        he.currentFit he.currentAligned ha.2.2.2.1
        (fun _ hp => .inr (.inl hp)) (u64At m a.current) (by rw [mem4,mem0])) _ ?_
    intro m8 s8 H8 mem8 val8 keep8
    have M8 : s8.mem = m := mem8.trans (mem4.trans mem0)
    have want : s8.reg 5 = wanted m a := (keep8 _ (by decide)).trans val4
    have old8 : s8.reg 6 = old m a := val8
    refine branch ha H8 5 6 24 (by decide) (by decide) (by decide) (decode8 _ H8.board)
      (by decide) 32 rfl _ ?_
    intro m12 s12 H12 mem12 keep12
    rw [want,old8] at H12
    have M12 := mem12.trans M8
    by_cases eq : wanted m a = old m a
    · rw [ite_eq_left eq] at H12
      have path : route m a = .same := ite_eq_left eq
      change Runs e m a m12 s12 ((events e a (route m a)).drop 3)
      rw [path]
      refine finish0 ha H12 ?_
      rw [M12]; exact noWrite path (by decide)
    rw [ite_eq_right eq] at H12
    have tail : (events e a (route m a)).drop 3 =
        rd e 12 a.seq :: quiet e 16 :: quiet e 20 ::
        (if bumped m a = 0 then [quiet e 40,quiet e 44] else
          [wr e 24 a.current,wr e 28 a.seq,quiet e 32,quiet e 36]) := by
      rw [route,ite_eq_right eq];split <;> rfl
    change Runs e m a m12 s12 ((events e a (route m a)).drop 3)
    rw [tail]
    have ptr12 : s12.reg 12 = addr a.seq :=
      (H12.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans seq
    refine putStep ha H12 (readAt 7 12 0) (by decide) (by decide) (by decide)
      (decode12 _ H12.board) rfl 7 (by decide) _ _
      (loadField ha H12 7 12 0 a.seq (by rw [ptr12];exact BitVec.add_zero _)
        he.seqFit he.seqAligned ha.2.2.2.2
        (fun _ hp => .inr (.inr hp)) (u64At m a.seq) (by rw [M12])) _ ?_
    intro m16 s16 H16 mem16 val16 keep16
    refine putStep ha H16 (addi 7 7 1) (by decide) (by decide) (by decide)
      (decode16 _ H16.board) rfl 7 (by decide) (bumped m a) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m16 s16 H16.agree H16.board 7 7 1
      have cpu : cpuStep s16 (addi 7 7 1) = cpuPut (cpuAdvance s16 4) 7 (bumped m a) := by
        rw [bumped,← val16];rfl
      change StateAgrees e.canRead w (cpuStep s16 (addi 7 7 1)) at ag
      rw [cpu] at ag
      exact ⟨w,rt,bd,ag,sys,cpu,rfl⟩
    intro m20 s20 H20 mem20 val20 keep20
    refine branch ha H20 7 0 20 (by decide) (by decide) (by decide) (decode20 _ H20.board)
      (by decide) 40 rfl _ ?_
    intro m24 s24 H24 mem24 keep24
    have M24 : s24.mem = m := mem24.trans (mem20.trans (mem16.trans M12))
    rw [val20,show s20.reg 0 = 0 from rfl] at H24
    by_cases z : bumped m a = 0
    · rw [ite_eq_left z] at H24 ⊢
      have path : route m a = .full := by rw [route,ite_eq_right eq,ite_eq_left z]
      refine finish4 ha H24 ?_
      rw [M24];exact noWrite path (by decide)
    rw [ite_eq_right z] at H24 ⊢
    have path : route m a = .update := by rw [route,ite_eq_right eq,ite_eq_right z]
    have ptr24 : s24.reg 11 = addr a.current :=
      (H24.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans current
    have value24 : s24.reg 5 = wanted m a := by
      rw [keep24,keep20 _ (by decide),keep16 _ (by decide),keep12,want]
    refine storeStep ha H24 5 11 0 (by decide) (by decide) (by decide) (decode24 _ H24.board)
      a.current (by rw [ptr24];exact BitVec.add_zero _) he.currentFit he.currentAligned ha.2.2.2.1
      (fun _ h => Or.inl h) _ value24 _ ?_
    intro m28 s28 H28 mem28 keep28
    have ptr28 : s28.reg 12 = addr a.seq :=
      (H28.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans seq
    refine storeStep ha H28 7 12 0 (by decide) (by decide) (by decide) (decode28 _ H28.board)
      a.seq (by rw [ptr28];exact BitVec.add_zero _) he.seqFit he.seqAligned ha.2.2.2.2
      (fun _ h => Or.inr h) (bumped m a) (by rw [keep28,keep24,val20]) _ ?_
    intro m32 s32 H32 mem32 keep32
    refine finish0 ha H32 ?_
    rw [M24] at mem28
    refine changed (m' := s28.mem) he path ?_ ?_ ?_ ?_
    · rw [mem28];exact ⟨BitVec.isLt _,u64At_store64Mem _ _ _ he.currentFit⟩
    · rw [mem28];exact store64Mem_outside _ _ _ he.currentFit
    · rw [mem32];exact ⟨BitVec.isLt _,u64At_store64Mem _ _ _ he.seqFit⟩
    · rw [mem32];exact store64Mem_outside _ _ _ he.seqFit
  obtain ⟨f,wk,abi,sys,ok⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_attnets_set
