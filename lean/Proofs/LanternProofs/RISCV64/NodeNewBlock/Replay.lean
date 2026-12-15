import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.NodeNewBlock.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeNewBlock

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeNewBlock
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSll)
open lantern_store_size (alu retireAdd accesses)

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



def finishLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  [wr e 52 (dest m a+0),wr e 56 (dest m a+8),wr e 60 (dest m a+16),
   wr e 64 (dest m a+24),wr e 68 (dest m a+32),wr e 72 (dest m a+40),
   wr e 76 (dest m a+48),wr e 80 (dest m a+56),wr e 84 (dest m a+64),
   wr e 88 (dest m a+72),wr e 92 (dest m a+80),wr e 96 (dest m a+88),
   wr e 100 (dest m a+96),wr e 104 (dest m a+104),wr e 108 (dest m a+112),
   wr e 112 (dest m a+120),wr e 116 (dest m a+128),wr e 120 (dest m a+136),
   wr e 124 (dest m a+144),wr e 128 (dest m a+152),wr e 132 (dest m a+160),
   wr e 136 (dest m a+168),wr e 140 (dest m a+176),wr e 144 (dest m a+184),
   wr e 148 (dest m a+192),wr e 152 (dest m a+200),wr e 156 (dest m a+208),
   wr e 160 (dest m a+216),wr e 164 (dest m a+224),wr e 168 (dest m a+232),
   wr e 172 (dest m a+240),
   wr e 176 a.out,quiet e 180,quiet e 182]

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | i, 0 => quiet e 16 :: (if i = a.count then quiet e 44 :: wr e 48 (countPtr a) :: finishLog e m a
      else rd e 20 (statusPtr a i) :: quiet e 24 :: quiet e 28 :: finishLog e m a)
  | i, n+1 => quiet e 16 :: rd e 20 (statusPtr a i) :: quiet e 24 :: quiet e 28 ::
      quiet e 32 :: quiet e 36 :: quiet e 40 :: scan e m a (i+1) n

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  rd e 0 (a.node+64) :: quiet e 4 :: rd e 8 (countPtr a) :: quiet e 12 :: scan e m a 0 (index m a)

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : spec.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬spec.writable m a q → final.cpu.mem q = m q

private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬spec.writable m a p → mem p = e.cpu.mem p) : Placed e.canRead e.base mem := by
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
  frame : ∀ p, ¬Writable m a p → s.mem p = m p
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e m a i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide)

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ spec.result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬spec.writable m a q → f.cpu.mem q = m q)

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
    (ins : instruction) (room : i+4 ≤ 184) (align : i%2 = 0)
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

private theorem branchEq {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 184) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (br r y delta .BEQ))
    (pc : addr i + delta.signExtend 64 = addr j)
    (log : List Event)
    (next : ∀ v t, Ready e m a (if s.reg r = s.reg y then j else i+4) v t →
      t.mem = s.mem → (∀ k, t.reg k = s.reg k) → Runs e m a v t log) :
    Runs e m a u s (quiet e i :: log) := by
  have code : Placed e.canRead e.base s.mem := h.code ha
  have evenPc : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcAt,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := NodeStreamList.retireBeq u s h.agree h.board r y delta even evenPc
  have step := step32 h.agree h.board code i align room h.pc (br r y delta .BEQ) wide decode rt
  let t := cpuStep s (br r y delta .BEQ)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r y delta .BEQ),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if s.reg r = s.reg y then j else i+4)} := by
    change (if decide (s.reg r = s.reg y) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [decide_eq_true_eq]
    by_cases z : s.reg r = s.reg y
    · rw [ite_eq_left z,ite_eq_left z,dest]
    · rw [ite_eq_right z,ite_eq_right z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
  have ready : Ready e m a (if s.reg r = s.reg y then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.frame,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq]) (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩


private theorem storeStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 184) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i (publish r b imm))
    (p : Nat) (ptr : s.reg b + imm.signExtend 64 = addr p) (fit : Fits p 8)
    (aligned : p % 8 = 0) (ram : RAMWindow (addr p) 8)
    (perm : ∀ q, Within p 8 q → Writable m a q) (v : Addr) (val : s.reg r = v)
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

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 180 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 180,quiet e 182] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 180 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decodeStatus m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 182 := advanceAt (s := s1) (i := 180) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 182 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 180 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 182 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 182] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  refine ⟨final,toNext (e := e) step1 ag2 cpu1 rfl obs1 last,⟨?_,?_⟩,sys1.trans sys2,?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]
    exact ⟨post,init.frame⟩



private theorem cellRam {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (i d : Nat) (hi : a.rows + i*248+d+8 ≤ a.stop) :
    RAMWindow (addr (row a i+d)) 8 := by
  have h : addr (row a i+d) = addr (table a)+addr (i*248+d) := by
    rw [row,Nat.add_assoc];exact BitVec.ofNat_add ..
  rw [h]
  exact ha.2.2.2.2.offset (by omega)

private theorem stored {s t : CPU} {p v : Nat} (fit : Fits p 8) (lt : v < 2^64)
    (eq : t.mem = store64Mem s.mem (addr p) (addr v)) :
    Lantern.Reference.NodeNewBlock.Store s.mem t.mem p v := by
  rw [eq]
  exact ⟨⟨lt,(u64At_store64Mem _ _ _ fit).trans (Nat.mod_eq_of_lt lt)⟩,store64Mem_outside _ _ _ fit⟩

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m52 : SailMachine} {s52 : CPU}
    (H52 : Ready e m a 52 m52 s52) (c0 : Clearing m a 0 false s52.mem)
    (ptr52 : s52.reg 5 = addr (dest m a)) (ix52 : s52.reg 7 = addr (index m a)) :
    Runs e m a m52 s52 (finishLog e m a) := by
  have aligned : dest m a % 8 = 0 := he.rowAligned _
  have space := he.space
  have fit52 := he.wordFit (by decide : 0+8 ≤ 248)
  refine storeStep ha H52 0 5 0 (by decide) (by decide) (by decide) (decode52 m52 H52.board)
    (dest m a+0) (by rw [ptr52];exact (BitVec.ofNat_add ..).symm) fit52 (by omega)
    (cellRam ha (index m a) 0 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m56 s56 H56 mem56 keep56
  have c1 := c0.next he (by decide) (stored (s := s52) (t := s56) fit52 (by decide) mem56)
  have ix56 : s56.reg 7 = addr (index m a) := (keep56 7).trans ix52
  have ptr56 : s56.reg 5 = addr (dest m a) := (keep56 5).trans ptr52
  have fit56 := he.wordFit (by decide : 8+8 ≤ 248)
  refine storeStep ha H56 0 5 8 (by decide) (by decide) (by decide) (decode56 m56 H56.board)
    (dest m a+8) (by rw [ptr56];exact (BitVec.ofNat_add ..).symm) fit56 (by omega)
    (cellRam ha (index m a) 8 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m60 s60 H60 mem60 keep60
  have c2 := c1.next he (by decide) (stored (s := s56) (t := s60) fit56 (by decide) mem60)
  have ix60 : s60.reg 7 = addr (index m a) := (keep60 7).trans ix56
  have ptr60 : s60.reg 5 = addr (dest m a) := (keep60 5).trans ptr56
  have fit60 := he.wordFit (by decide : 16+8 ≤ 248)
  refine storeStep ha H60 0 5 16 (by decide) (by decide) (by decide) (decode60 m60 H60.board)
    (dest m a+16) (by rw [ptr60];exact (BitVec.ofNat_add ..).symm) fit60 (by omega)
    (cellRam ha (index m a) 16 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m64 s64 H64 mem64 keep64
  have c3 := c2.next he (by decide) (stored (s := s60) (t := s64) fit60 (by decide) mem64)
  have ix64 : s64.reg 7 = addr (index m a) := (keep64 7).trans ix60
  have ptr64 : s64.reg 5 = addr (dest m a) := (keep64 5).trans ptr60
  have fit64 := he.wordFit (by decide : 24+8 ≤ 248)
  refine storeStep ha H64 0 5 24 (by decide) (by decide) (by decide) (decode64 m64 H64.board)
    (dest m a+24) (by rw [ptr64];exact (BitVec.ofNat_add ..).symm) fit64 (by omega)
    (cellRam ha (index m a) 24 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m68 s68 H68 mem68 keep68
  have c4 := c3.next he (by decide) (stored (s := s64) (t := s68) fit64 (by decide) mem68)
  have ix68 : s68.reg 7 = addr (index m a) := (keep68 7).trans ix64
  have ptr68 : s68.reg 5 = addr (dest m a) := (keep68 5).trans ptr64
  have fit68 := he.wordFit (by decide : 32+8 ≤ 248)
  refine storeStep ha H68 0 5 32 (by decide) (by decide) (by decide) (decode68 m68 H68.board)
    (dest m a+32) (by rw [ptr68];exact (BitVec.ofNat_add ..).symm) fit68 (by omega)
    (cellRam ha (index m a) 32 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m72 s72 H72 mem72 keep72
  have c5 := c4.next he (by decide) (stored (s := s68) (t := s72) fit68 (by decide) mem72)
  have ix72 : s72.reg 7 = addr (index m a) := (keep72 7).trans ix68
  have ptr72 : s72.reg 5 = addr (dest m a) := (keep72 5).trans ptr68
  have fit72 := he.wordFit (by decide : 40+8 ≤ 248)
  refine storeStep ha H72 0 5 40 (by decide) (by decide) (by decide) (decode72 m72 H72.board)
    (dest m a+40) (by rw [ptr72];exact (BitVec.ofNat_add ..).symm) fit72 (by omega)
    (cellRam ha (index m a) 40 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m76 s76 H76 mem76 keep76
  have c6 := c5.next he (by decide) (stored (s := s72) (t := s76) fit72 (by decide) mem76)
  have ix76 : s76.reg 7 = addr (index m a) := (keep76 7).trans ix72
  have ptr76 : s76.reg 5 = addr (dest m a) := (keep76 5).trans ptr72
  have fit76 := he.wordFit (by decide : 48+8 ≤ 248)
  refine storeStep ha H76 0 5 48 (by decide) (by decide) (by decide) (decode76 m76 H76.board)
    (dest m a+48) (by rw [ptr76];exact (BitVec.ofNat_add ..).symm) fit76 (by omega)
    (cellRam ha (index m a) 48 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m80 s80 H80 mem80 keep80
  have c7 := c6.next he (by decide) (stored (s := s76) (t := s80) fit76 (by decide) mem80)
  have ix80 : s80.reg 7 = addr (index m a) := (keep80 7).trans ix76
  have ptr80 : s80.reg 5 = addr (dest m a) := (keep80 5).trans ptr76
  have fit80 := he.wordFit (by decide : 56+8 ≤ 248)
  refine storeStep ha H80 0 5 56 (by decide) (by decide) (by decide) (decode80 m80 H80.board)
    (dest m a+56) (by rw [ptr80];exact (BitVec.ofNat_add ..).symm) fit80 (by omega)
    (cellRam ha (index m a) 56 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m84 s84 H84 mem84 keep84
  have c8 := c7.next he (by decide) (stored (s := s80) (t := s84) fit80 (by decide) mem84)
  have ix84 : s84.reg 7 = addr (index m a) := (keep84 7).trans ix80
  have ptr84 : s84.reg 5 = addr (dest m a) := (keep84 5).trans ptr80
  have fit84 := he.wordFit (by decide : 64+8 ≤ 248)
  refine storeStep ha H84 0 5 64 (by decide) (by decide) (by decide) (decode84 m84 H84.board)
    (dest m a+64) (by rw [ptr84];exact (BitVec.ofNat_add ..).symm) fit84 (by omega)
    (cellRam ha (index m a) 64 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m88 s88 H88 mem88 keep88
  have c9 := c8.next he (by decide) (stored (s := s84) (t := s88) fit84 (by decide) mem88)
  have ix88 : s88.reg 7 = addr (index m a) := (keep88 7).trans ix84
  have ptr88 : s88.reg 5 = addr (dest m a) := (keep88 5).trans ptr84
  have fit88 := he.wordFit (by decide : 72+8 ≤ 248)
  refine storeStep ha H88 0 5 72 (by decide) (by decide) (by decide) (decode88 m88 H88.board)
    (dest m a+72) (by rw [ptr88];exact (BitVec.ofNat_add ..).symm) fit88 (by omega)
    (cellRam ha (index m a) 72 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m92 s92 H92 mem92 keep92
  have c10 := c9.next he (by decide) (stored (s := s88) (t := s92) fit88 (by decide) mem92)
  have ix92 : s92.reg 7 = addr (index m a) := (keep92 7).trans ix88
  have ptr92 : s92.reg 5 = addr (dest m a) := (keep92 5).trans ptr88
  have fit92 := he.wordFit (by decide : 80+8 ≤ 248)
  refine storeStep ha H92 0 5 80 (by decide) (by decide) (by decide) (decode92 m92 H92.board)
    (dest m a+80) (by rw [ptr92];exact (BitVec.ofNat_add ..).symm) fit92 (by omega)
    (cellRam ha (index m a) 80 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m96 s96 H96 mem96 keep96
  have c11 := c10.next he (by decide) (stored (s := s92) (t := s96) fit92 (by decide) mem96)
  have ix96 : s96.reg 7 = addr (index m a) := (keep96 7).trans ix92
  have ptr96 : s96.reg 5 = addr (dest m a) := (keep96 5).trans ptr92
  have fit96 := he.wordFit (by decide : 88+8 ≤ 248)
  refine storeStep ha H96 0 5 88 (by decide) (by decide) (by decide) (decode96 m96 H96.board)
    (dest m a+88) (by rw [ptr96];exact (BitVec.ofNat_add ..).symm) fit96 (by omega)
    (cellRam ha (index m a) 88 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m100 s100 H100 mem100 keep100
  have c12 := c11.next he (by decide) (stored (s := s96) (t := s100) fit96 (by decide) mem100)
  have ix100 : s100.reg 7 = addr (index m a) := (keep100 7).trans ix96
  have ptr100 : s100.reg 5 = addr (dest m a) := (keep100 5).trans ptr96
  have fit100 := he.wordFit (by decide : 96+8 ≤ 248)
  refine storeStep ha H100 0 5 96 (by decide) (by decide) (by decide) (decode100 m100 H100.board)
    (dest m a+96) (by rw [ptr100];exact (BitVec.ofNat_add ..).symm) fit100 (by omega)
    (cellRam ha (index m a) 96 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m104 s104 H104 mem104 keep104
  have c13 := c12.next he (by decide) (stored (s := s100) (t := s104) fit100 (by decide) mem104)
  have ix104 : s104.reg 7 = addr (index m a) := (keep104 7).trans ix100
  have ptr104 : s104.reg 5 = addr (dest m a) := (keep104 5).trans ptr100
  have fit104 := he.wordFit (by decide : 104+8 ≤ 248)
  refine storeStep ha H104 0 5 104 (by decide) (by decide) (by decide) (decode104 m104 H104.board)
    (dest m a+104) (by rw [ptr104];exact (BitVec.ofNat_add ..).symm) fit104 (by omega)
    (cellRam ha (index m a) 104 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m108 s108 H108 mem108 keep108
  have c14 := c13.next he (by decide) (stored (s := s104) (t := s108) fit104 (by decide) mem108)
  have ix108 : s108.reg 7 = addr (index m a) := (keep108 7).trans ix104
  have ptr108 : s108.reg 5 = addr (dest m a) := (keep108 5).trans ptr104
  have fit108 := he.wordFit (by decide : 112+8 ≤ 248)
  refine storeStep ha H108 0 5 112 (by decide) (by decide) (by decide) (decode108 m108 H108.board)
    (dest m a+112) (by rw [ptr108];exact (BitVec.ofNat_add ..).symm) fit108 (by omega)
    (cellRam ha (index m a) 112 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m112 s112 H112 mem112 keep112
  have c15 := c14.next he (by decide) (stored (s := s108) (t := s112) fit108 (by decide) mem112)
  have ix112 : s112.reg 7 = addr (index m a) := (keep112 7).trans ix108
  have ptr112 : s112.reg 5 = addr (dest m a) := (keep112 5).trans ptr108
  have fit112 := he.wordFit (by decide : 120+8 ≤ 248)
  refine storeStep ha H112 0 5 120 (by decide) (by decide) (by decide) (decode112 m112 H112.board)
    (dest m a+120) (by rw [ptr112];exact (BitVec.ofNat_add ..).symm) fit112 (by omega)
    (cellRam ha (index m a) 120 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m116 s116 H116 mem116 keep116
  have c16 := c15.next he (by decide) (stored (s := s112) (t := s116) fit112 (by decide) mem116)
  have ix116 : s116.reg 7 = addr (index m a) := (keep116 7).trans ix112
  have ptr116 : s116.reg 5 = addr (dest m a) := (keep116 5).trans ptr112
  have fit116 := he.wordFit (by decide : 128+8 ≤ 248)
  refine storeStep ha H116 0 5 128 (by decide) (by decide) (by decide) (decode116 m116 H116.board)
    (dest m a+128) (by rw [ptr116];exact (BitVec.ofNat_add ..).symm) fit116 (by omega)
    (cellRam ha (index m a) 128 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m120 s120 H120 mem120 keep120
  have c17 := c16.next he (by decide) (stored (s := s116) (t := s120) fit116 (by decide) mem120)
  have ix120 : s120.reg 7 = addr (index m a) := (keep120 7).trans ix116
  have ptr120 : s120.reg 5 = addr (dest m a) := (keep120 5).trans ptr116
  have fit120 := he.wordFit (by decide : 136+8 ≤ 248)
  refine storeStep ha H120 0 5 136 (by decide) (by decide) (by decide) (decode120 m120 H120.board)
    (dest m a+136) (by rw [ptr120];exact (BitVec.ofNat_add ..).symm) fit120 (by omega)
    (cellRam ha (index m a) 136 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m124 s124 H124 mem124 keep124
  have c18 := c17.next he (by decide) (stored (s := s120) (t := s124) fit120 (by decide) mem124)
  have ix124 : s124.reg 7 = addr (index m a) := (keep124 7).trans ix120
  have ptr124 : s124.reg 5 = addr (dest m a) := (keep124 5).trans ptr120
  have fit124 := he.wordFit (by decide : 144+8 ≤ 248)
  refine storeStep ha H124 0 5 144 (by decide) (by decide) (by decide) (decode124 m124 H124.board)
    (dest m a+144) (by rw [ptr124];exact (BitVec.ofNat_add ..).symm) fit124 (by omega)
    (cellRam ha (index m a) 144 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m128 s128 H128 mem128 keep128
  have c19 := c18.next he (by decide) (stored (s := s124) (t := s128) fit124 (by decide) mem128)
  have ix128 : s128.reg 7 = addr (index m a) := (keep128 7).trans ix124
  have ptr128 : s128.reg 5 = addr (dest m a) := (keep128 5).trans ptr124
  have fit128 := he.wordFit (by decide : 152+8 ≤ 248)
  refine storeStep ha H128 0 5 152 (by decide) (by decide) (by decide) (decode128 m128 H128.board)
    (dest m a+152) (by rw [ptr128];exact (BitVec.ofNat_add ..).symm) fit128 (by omega)
    (cellRam ha (index m a) 152 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m132 s132 H132 mem132 keep132
  have c20 := c19.next he (by decide) (stored (s := s128) (t := s132) fit128 (by decide) mem132)
  have ix132 : s132.reg 7 = addr (index m a) := (keep132 7).trans ix128
  have ptr132 : s132.reg 5 = addr (dest m a) := (keep132 5).trans ptr128
  have fit132 := he.wordFit (by decide : 160+8 ≤ 248)
  refine storeStep ha H132 0 5 160 (by decide) (by decide) (by decide) (decode132 m132 H132.board)
    (dest m a+160) (by rw [ptr132];exact (BitVec.ofNat_add ..).symm) fit132 (by omega)
    (cellRam ha (index m a) 160 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m136 s136 H136 mem136 keep136
  have c21 := c20.next he (by decide) (stored (s := s132) (t := s136) fit132 (by decide) mem136)
  have ix136 : s136.reg 7 = addr (index m a) := (keep136 7).trans ix132
  have ptr136 : s136.reg 5 = addr (dest m a) := (keep136 5).trans ptr132
  have fit136 := he.wordFit (by decide : 168+8 ≤ 248)
  refine storeStep ha H136 0 5 168 (by decide) (by decide) (by decide) (decode136 m136 H136.board)
    (dest m a+168) (by rw [ptr136];exact (BitVec.ofNat_add ..).symm) fit136 (by omega)
    (cellRam ha (index m a) 168 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m140 s140 H140 mem140 keep140
  have c22 := c21.next he (by decide) (stored (s := s136) (t := s140) fit136 (by decide) mem140)
  have ix140 : s140.reg 7 = addr (index m a) := (keep140 7).trans ix136
  have ptr140 : s140.reg 5 = addr (dest m a) := (keep140 5).trans ptr136
  have fit140 := he.wordFit (by decide : 176+8 ≤ 248)
  refine storeStep ha H140 0 5 176 (by decide) (by decide) (by decide) (decode140 m140 H140.board)
    (dest m a+176) (by rw [ptr140];exact (BitVec.ofNat_add ..).symm) fit140 (by omega)
    (cellRam ha (index m a) 176 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m144 s144 H144 mem144 keep144
  have c23 := c22.next he (by decide) (stored (s := s140) (t := s144) fit140 (by decide) mem144)
  have ix144 : s144.reg 7 = addr (index m a) := (keep144 7).trans ix140
  have ptr144 : s144.reg 5 = addr (dest m a) := (keep144 5).trans ptr140
  have fit144 := he.wordFit (by decide : 184+8 ≤ 248)
  refine storeStep ha H144 0 5 184 (by decide) (by decide) (by decide) (decode144 m144 H144.board)
    (dest m a+184) (by rw [ptr144];exact (BitVec.ofNat_add ..).symm) fit144 (by omega)
    (cellRam ha (index m a) 184 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m148 s148 H148 mem148 keep148
  have c24 := c23.next he (by decide) (stored (s := s144) (t := s148) fit144 (by decide) mem148)
  have ix148 : s148.reg 7 = addr (index m a) := (keep148 7).trans ix144
  have ptr148 : s148.reg 5 = addr (dest m a) := (keep148 5).trans ptr144
  have fit148 := he.wordFit (by decide : 192+8 ≤ 248)
  refine storeStep ha H148 0 5 192 (by decide) (by decide) (by decide) (decode148 m148 H148.board)
    (dest m a+192) (by rw [ptr148];exact (BitVec.ofNat_add ..).symm) fit148 (by omega)
    (cellRam ha (index m a) 192 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m152 s152 H152 mem152 keep152
  have c25 := c24.next he (by decide) (stored (s := s148) (t := s152) fit148 (by decide) mem152)
  have ix152 : s152.reg 7 = addr (index m a) := (keep152 7).trans ix148
  have ptr152 : s152.reg 5 = addr (dest m a) := (keep152 5).trans ptr148
  have fit152 := he.wordFit (by decide : 200+8 ≤ 248)
  refine storeStep ha H152 0 5 200 (by decide) (by decide) (by decide) (decode152 m152 H152.board)
    (dest m a+200) (by rw [ptr152];exact (BitVec.ofNat_add ..).symm) fit152 (by omega)
    (cellRam ha (index m a) 200 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m156 s156 H156 mem156 keep156
  have c26 := c25.next he (by decide) (stored (s := s152) (t := s156) fit152 (by decide) mem156)
  have ix156 : s156.reg 7 = addr (index m a) := (keep156 7).trans ix152
  have ptr156 : s156.reg 5 = addr (dest m a) := (keep156 5).trans ptr152
  have fit156 := he.wordFit (by decide : 208+8 ≤ 248)
  refine storeStep ha H156 0 5 208 (by decide) (by decide) (by decide) (decode156 m156 H156.board)
    (dest m a+208) (by rw [ptr156];exact (BitVec.ofNat_add ..).symm) fit156 (by omega)
    (cellRam ha (index m a) 208 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m160 s160 H160 mem160 keep160
  have c27 := c26.next he (by decide) (stored (s := s156) (t := s160) fit156 (by decide) mem160)
  have ix160 : s160.reg 7 = addr (index m a) := (keep160 7).trans ix156
  have ptr160 : s160.reg 5 = addr (dest m a) := (keep160 5).trans ptr156
  have fit160 := he.wordFit (by decide : 216+8 ≤ 248)
  refine storeStep ha H160 0 5 216 (by decide) (by decide) (by decide) (decode160 m160 H160.board)
    (dest m a+216) (by rw [ptr160];exact (BitVec.ofNat_add ..).symm) fit160 (by omega)
    (cellRam ha (index m a) 216 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m164 s164 H164 mem164 keep164
  have c28 := c27.next he (by decide) (stored (s := s160) (t := s164) fit160 (by decide) mem164)
  have ix164 : s164.reg 7 = addr (index m a) := (keep164 7).trans ix160
  have ptr164 : s164.reg 5 = addr (dest m a) := (keep164 5).trans ptr160
  have fit164 := he.wordFit (by decide : 224+8 ≤ 248)
  refine storeStep ha H164 0 5 224 (by decide) (by decide) (by decide) (decode164 m164 H164.board)
    (dest m a+224) (by rw [ptr164];exact (BitVec.ofNat_add ..).symm) fit164 (by omega)
    (cellRam ha (index m a) 224 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m168 s168 H168 mem168 keep168
  have c29 := c28.next he (by decide) (stored (s := s164) (t := s168) fit164 (by decide) mem168)
  have ix168 : s168.reg 7 = addr (index m a) := (keep168 7).trans ix164
  have ptr168 : s168.reg 5 = addr (dest m a) := (keep168 5).trans ptr164
  have fit168 := he.wordFit (by decide : 232+8 ≤ 248)
  refine storeStep ha H168 0 5 232 (by decide) (by decide) (by decide) (decode168 m168 H168.board)
    (dest m a+232) (by rw [ptr168];exact (BitVec.ofNat_add ..).symm) fit168 (by omega)
    (cellRam ha (index m a) 232 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m172 s172 H172 mem172 keep172
  have c30 := c29.next he (by decide) (stored (s := s168) (t := s172) fit168 (by decide) mem172)
  have ix172 : s172.reg 7 = addr (index m a) := (keep172 7).trans ix168
  have ptr172 : s172.reg 5 = addr (dest m a) := (keep172 5).trans ptr168
  have fit172 := he.wordFit (by decide : 240+8 ≤ 248)
  refine storeStep ha H172 0 5 240 (by decide) (by decide) (by decide) (decode172 m172 H172.board)
    (dest m a+240) (by rw [ptr172];exact (BitVec.ofNat_add ..).symm) fit172 (by omega)
    (cellRam ha (index m a) 240 (by omega)) (writeRow (by decide)) (addr 0) rfl _ ?_
  intro m176 s176 H176 mem176 keep176
  have c31 := c30.next he (by decide) (stored (s := s172) (t := s176) fit172 (by decide) mem176)
  have ix176 : s176.reg 7 = addr (index m a) := (keep176 7).trans ix172
  have out : s176.reg 11 = addr a.out :=
    (H176.saved _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.1.argRegs 1 (by simp [argsList]))
  refine storeStep ha H176 7 11 0 (by decide) (by decide) (by decide) (decode176 m176 H176.board)
    a.out (by rw [out];exact BitVec.add_zero _) he.outFit he.outAligned ha.2.2.2.1
    (fun _ h => Or.inr (Or.inr h)) _ ix176 _ ?_
  intro m180 s180 H180 mem180 _
  have lt : index m a < 2^64 := by have := bound m a;have := he.countBound;omega
  exact finish0 ha H180 (c31.publish he (by decide) (stored (s := s176) (t := s180) he.outFit lt mem180)).done


private theorem appendSlot {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m44 : SailMachine} {s44 : CPU}
    (H44 : Ready e m a 44 m44 s44) (mem : s44.mem = m) (last : index m a = a.count)
    (ptr : s44.reg 5 = addr (dest m a)) (n : s44.reg 6 = addr a.count)
    (ix : s44.reg 7 = addr (index m a)) (node : s44.reg 10 = addr a.node) :
    Runs e m a m44 s44 (quiet e 44 :: wr e 48 (countPtr a) :: finishLog e m a) := by
  refine putStep ha H44 (addi 6 6 1) (by decide) (by decide) (by decide)
    (decode44 m44 H44.board) rfl 6 (by decide) (s44.reg 6 + 1) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m44 s44 H44.agree H44.board 6 6 1
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m48 s48 H48 mem48 val48 keep48
  have newCount : s48.reg 6 = addr (a.count+1) := by rw [val48,n];exact (BitVec.ofNat_add ..).symm
  have ram : RAMWindow (addr (countPtr a)) 8 := by
    rw [show addr (countPtr a) = addr (a.node+64)+addr 8 from by rw [← BitVec.ofNat_add]]
    exact ha.2.2.1.offset (by decide)
  refine storeStep ha H48 6 10 72 (by decide) (by decide) (by decide) (decode48 m48 H48.board)
    (countPtr a) (by rw [keep48 _ (by decide),node];exact (BitVec.ofNat_add ..).symm)
    he.countFit (by unfold countPtr;have := he.aligned;omega) ram (fun _ h => Or.inl h) _ newCount _ ?_
  intro m52 s52 H52 mem52 keep52
  exact finish ha he H52 (extend last (by rw [mem48,mem];intro;rfl)
    (stored (s := s48) (t := s52) he.countFit he.countBound mem52))
    (by rw [keep52,keep48 _ (by decide),ptr]) (by rw [keep52,keep48 _ (by decide),ix])

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ u s, Ready e m a 16 u s → s.mem = m → s.reg 5 = addr (row a i) → s.reg 6 = addr a.count →
    s.reg 7 = addr i → s.reg 10 = addr a.node → Runs e m a u s (scan e m a i n)

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m32 : SailMachine} {s32 : CPU}
    (H32 : Ready e m a 32 m32 s32) (mem : s32.mem = m) (i n : Nat)
    (ptr : s32.reg 5 = addr (row a i)) (size : s32.reg 6 = addr a.count)
    (ix : s32.reg 7 = addr i) (node : s32.reg 10 = addr a.node)
    (next : Chain e m a (i+1) n) :
    Runs e m a m32 s32 (quiet e 32 :: quiet e 36 :: quiet e 40 :: scan e m a (i+1) n) := by
  refine putStep ha H32 (addi 5 5 248) (by decide) (by decide) (by decide)
    (decode32 m32 H32.board) rfl 5 (by decide) (s32.reg 5 + 248) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m32 s32 H32.agree H32.board 5 5 248
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m36 s36 H36 mem36 val36 keep36
  refine putStep ha H36 (addi 7 7 1) (by decide) (by decide) (by decide)
    (decode36 m36 H36.board) rfl 7 (by decide) (s36.reg 7 + 1) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m36 s36 H36.agree H36.board 7 7 1
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m40 s40 H40 mem40 val40 keep40
  refine branchEq ha H40 0 0 (-24) 16 (by decide) (by decide) (by decide)
    (by decide) (decode40 m40 H40.board) (by decide) _ ?_
  intro u t T mt kt
  rw [ite_eq_left rfl] at T
  exact next u t T (by rw [mt,mem40,mem36,mem])
    (by rw [kt,keep40 _ (by decide),val36,ptr,nextRow])
    (by rw [kt,keep40 _ (by decide),keep36 _ (by decide),size])
    (by rw [kt,val40,keep36 _ (by decide),ix];exact (BitVec.ofNat_add ..).symm)
    (by rw [kt,keep40 _ (by decide),keep36 _ (by decide),node])


private theorem check {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (i n : Nat) (total : i+n = index m a)
    (next : ∀ k, n = k+1 → Chain e m a (i+1) k) : Chain e m a i n := by
  intro m16 s16 H16 mem ptr size ix node
  have le := bound m a
  have lim := he.countBound
  have test : s16.reg 7 = s16.reg 6 ↔ i = a.count := by
    rw [ix,size]
    constructor
    · intro h
      have t := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
        Nat.mod_eq_of_lt (by omega : a.count < 2^64)] at t
      exact t
    · intro h;rw [h]
  by_cases done : i = a.count
  · have z : n = 0 := by omega
    rw [z,scan,ite_eq_left done]
    refine branchEq ha H16 7 6 28 44 (by decide) (by decide) (by decide)
      (by decide) (decode16 m16 H16.board) (by decide) _ ?_
    intro u t T mt kt
    rw [ite_eq_left (test.mpr done)] at T
    have eq : i = index m a := by omega
    exact appendSlot ha he T (mt.trans mem) (by omega)
      (by rw [kt,ptr,eq];rfl) (by rw [kt,size]) (by rw [kt,ix,eq]) (by rw [kt,node])
  have lt : i < a.count := by omega
  have rest : scan e m a i n = quiet e 16 :: rd e 20 (statusPtr a i) :: quiet e 24 :: quiet e 28 ::
      (match n with
        | 0 => finishLog e m a
        | k+1 => quiet e 32 :: quiet e 36 :: quiet e 40 :: scan e m a (i+1) k) := by
    cases n <;> simp only [scan,ite_eq_right done]
  rw [rest]
  refine branchEq ha H16 7 6 28 44 (by decide) (by decide) (by decide)
    (by decide) (decode16 m16 H16.board) (by decide) _ ?_
  intro m20 s20 H20 mem20 keep20
  rw [ite_eq_right (fun h => done (test.mp h))] at H20
  refine putStep ha H20 (readAt 28 5 88) (by decide) (by decide) (by decide)
    (decode20 m20 H20.board) rfl 28 (by decide) _ _
    (loadField ha H20 28 5 88 (statusPtr a i) (by rw [keep20,ptr];exact (BitVec.ofNat_add ..).symm)
      (he.nextFit lt) (he.statusAligned _) (cellRam ha i 88 (by have := he.valid;omega))
      (readRow lt) (u64At m (statusPtr a i)) (by rw [mem20,mem])) _ ?_
  intro m24 s24 H24 mem24 val24 keep24
  refine putStep ha H24 (addi 28 28 4087) (by decide) (by decide) (by decide)
    (decode24 m24 H24.board) rfl 28 (by decide) (s24.reg 28 + (4087 : BitVec 12).signExtend 64) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m24 s24 H24.agree H24.board 28 28 4087
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro m28 s28 H28 mem28 val28 keep28
  refine branchEq ha H28 28 0 24 52 (by decide) (by decide) (by decide)
    (by decide) (decode28 m28 H28.board) (by decide) _ ?_
  intro u t T mt kt
  have foundIt : s28.reg 28 = s28.reg 0 ↔ i = index m a := by
    rw [val28,val24,show (4087 : BitVec 12).signExtend 64 = -9#64 by decide,← BitVec.sub_eq_add_neg]
    exact statusMatch (by omega) lt
  have b : t.reg 5 = addr (row a i) := by
    rw [kt,keep28 _ (by decide),keep24 _ (by decide),keep20,ptr]
  have k : t.reg 7 = addr i := by
    rw [kt,keep28 _ (by decide),keep24 _ (by decide),keep20,ix]
  have mm : t.mem = m := by rw [mt,mem28,mem24,mem20,mem]
  cases n with
  | zero =>
    have last : i = index m a := by omega
    rw [ite_eq_left (foundIt.mpr last)] at T
    rw [last] at b k
    exact finish ha he T (reuse he (by omega) (by rw [mm];intro;rfl)) b k
  | succ j =>
    rw [ite_eq_right (fun h => by have := foundIt.mp h;omega)] at T
    exact advance ha T mm i j b
      (by rw [kt,keep28 _ (by decide),keep24 _ (by decide),keep20,size]) k
      (by rw [kt,keep28 _ (by decide),keep24 _ (by decide),keep20,node]) (next j rfl)

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (n i : Nat) (sum : i+n = index m a) :
    Chain e m a i n := by
  induction n generalizing i with
  | zero => exact check ha he i 0 sum (by intro j h;omega)
  | succ n ih =>
    apply check ha he i (n+1) sum
    intro k hk
    have eq : k = n := by omega
    subst k
    exact ih (i+1) (by omega)

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.node := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by
    have fits (n : Nat) (l : 64 ≤ n) (r : n ≤ 72) : Fits (a.node+n) 8 := by
      have := he.headFit
      unfold Fits at *
      omega
    have ram (n : Nat) (hn : n ≤ 8) : RAMWindow (addr (a.node+64+n)) 8 := by
      rw [show addr (a.node+64+n) = addr (a.node+64)+addr n from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset (by omega)
    refine putStep ha H0 (readAt 5 10 64) (by decide) (by decide) (by decide)
      (decode0 m0 H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 64 (a.node+64) (by rw [input];exact (BitVec.ofNat_add ..).symm)
        (fits 64 (by decide) (by decide)) (by have := he.aligned;omega) (ram 0 (by decide))
        (fun _ h => Or.inl (by unfold Within at *;omega)) a.rows (by rw [mem0,he.offsetEq])) _ ?_
    intro m4 s4 H4 mem4 val4 keep4
    refine putStep ha H4 (alu 5 10 5 .ADD) (by decide) (by decide) (by decide)
      (decode4 m4 H4.board) rfl 5 (by decide) (s4.reg 10 + s4.reg 5) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m4 s4 H4.agree H4.board 5 10 5
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m8 s8 H8 mem8 val8 keep8
    have db8 : s8.reg 10 = addr a.node := by rw [keep8 _ (by decide),keep4 _ (by decide),input]
    have b8 : s8.reg 5 = addr (table a) := by
      rw [val8,keep4 10 (by decide),input,val4];exact (BitVec.ofNat_add ..).symm
    refine putStep ha H8 (readAt 6 10 72) (by decide) (by decide) (by decide)
      (decode8 m8 H8.board) rfl 6 (by decide) _ _
      (loadField ha H8 6 10 72 (a.node+72) (by rw [db8];exact (BitVec.ofNat_add ..).symm)
        (fits 72 (by decide) (by decide)) (by have := he.aligned;omega) (ram 8 (by decide))
        (fun _ h => Or.inl (by unfold Within at *;omega)) a.count (by rw [mem8,mem4,mem0];exact he.countEq)) _ ?_
    intro m12 s12 H12 mem12 val12 keep12
    refine putStep ha H12 (addi 7 0 0) (by decide) (by decide) (by decide)
      (decode12 m12 H12.board) rfl 7 (by decide) (s12.reg 0 + 0) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m12 s12 H12.agree H12.board 7 0 0
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m16 s16 H16 mem16 val16 keep16
    exact loop ha he (index m a) 0 (Nat.zero_add _) m16 s16 H16
      (by rw [mem16,mem12,mem8,mem4,mem0])
      (by rw [keep16 _ (by decide),keep12 _ (by decide),b8];simp [row])
      (by rw [keep16 _ (by decide),val12]) (by rw [val16];rfl)
      (by rw [keep16 _ (by decide),keep12 _ (by decide),db8])
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.NodeNewBlock
