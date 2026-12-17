import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_drop_peer.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_drop_peer

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeDropPeer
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
    (ins : instruction) (room : i+4 ≤ 280) (align : i%2 = 0)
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 280) (align : i%2 = 0)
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

private theorem progress {f f' : Lantern.Reference.Memory} {n : Nat}
    (h : Filled m a n f) (he : Entry m a) (hn : n < 31)
    (eq : f' = store64Mem f (addr (cell a n)) (addr (value m a n))) :
    Filled m a (n+1) f' := by
  subst f'
  exact h.next he hn
    ⟨valueLt he n,(u64At_store64Mem f _ _ (he.wordFit hn)).trans (Nat.mod_eq_of_lt (valueLt he n))⟩
    (store64Mem_outside f _ _ (he.wordFit hn))


private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 272 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 272,quiet e 276] := by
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
  have step1 := step32 ag1 bd1 updated 272 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode272 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 276 := advanceAt (s := s1) (i := 272) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 276 (by decide) (by decide) pc2
    wideRet (by decide) (decode276 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 272 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 276 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 276] := by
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
  [rd e 0 a.count,quiet e 4,quiet e 8,quiet e 12,
   quiet e 16,rd e 20 a.index,quiet e 24,wr e 28 a.count,
   rd e 32 (src a 0),wr e 36 (cell a 1),rd e 40 (src a 1),wr e 44 (cell a 2),
   rd e 48 (src a 2),wr e 52 (cell a 3),rd e 56 (src a 3),wr e 60 (cell a 4),
   rd e 64 (src a 4),wr e 68 (cell a 5),rd e 72 (src a 5),wr e 76 (cell a 6),
   rd e 80 (src a 6),wr e 84 (cell a 7),rd e 88 (src a 7),wr e 92 (cell a 8),
   rd e 96 (src a 8),wr e 100 (cell a 9),rd e 104 (src a 9),wr e 108 (cell a 10),
   rd e 112 (src a 10),wr e 116 (cell a 11),rd e 120 (src a 11),wr e 124 (cell a 12),
   rd e 128 (src a 12),wr e 132 (cell a 13),rd e 136 (src a 13),wr e 140 (cell a 14),
   rd e 144 (src a 14),wr e 148 (cell a 15),rd e 152 (src a 15),wr e 156 (cell a 16),
   rd e 160 (src a 16),wr e 164 (cell a 17),rd e 168 (src a 17),wr e 172 (cell a 18),
   rd e 176 (src a 18),wr e 180 (cell a 19),rd e 184 (src a 19),wr e 188 (cell a 20),
   rd e 192 (src a 20),wr e 196 (cell a 21),rd e 200 (src a 21),wr e 204 (cell a 22),
   rd e 208 (src a 22),wr e 212 (cell a 23),rd e 216 (src a 23),wr e 220 (cell a 24),
   rd e 224 (src a 24),wr e 228 (cell a 25),rd e 232 (src a 25),wr e 236 (cell a 26),
   rd e 240 (src a 26),wr e 244 (cell a 27),rd e 248 (src a 27),wr e 252 (cell a 28),
   rd e 256 (src a 28),wr e 260 (cell a 29),rd e 264 (src a 29),wr e 268 (cell a 30),
   quiet e 272,quiet e 276]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q




private theorem aluStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 280) (align : i%2 = 0)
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


private theorem strideMul {j : Nat} (hj : j < 2^64) :
    mult_to_bits_half (l := 64) .Signed .Signed (addr j) (addr 240) .Low = addr (j*240) := by
  rw [mult_signed_low,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj,show (addr 240).toNat = 240 by rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat]

open lantern_store_size (multiply mulOp retireMultiply)


private theorem copyWord {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e m a i u s) (j : Nat) (hj : j < 30) (off : BitVec 12)
    (imm : off.signExtend 64 = addr (j*8)) (room : i+8 ≤ 280) (aligned : i%2 = 0)
    (wide : isRVC (half i) = false) (wide' : isRVC (half (i+4)) = false)
    (dl : ∀ w, ScalarBoard w → Dec32 w i (readAt 5 7 off))
    (ds : ∀ w, ScalarBoard w → Dec32 w (i+4) (publish 5 28 off))
    (fromRow : s.reg 7 = addr (row a (a.len-1))) (toRow : s.reg 28 = addr (row a a.pos))
    (filled : Filled m a (j+1) s.mem) (log : List Event)
    (next : ∀ w t, Ready e m a (i+8) w t → t.reg 7 = addr (row a (a.len-1)) →
      t.reg 28 = addr (row a a.pos) → Filled m a (j+2) t.mem → Runs e m a w t log) :
    Runs e m a u s (rd e i (src a j) :: wr e (i+4) (cell a (j+1)) :: log) := by
  have valid := he.valid
  have win (n : Nat) (hn : n < a.len) : RAMWindow (addr (row a n + j*8)) 8 := by
    unfold row addr
    rw [Nat.add_assoc,BitVec.ofNat_add]
    exact ha.2.2.2.2.offset (by omega : n*240+j*8+8 ≤ a.len*240)
  refine putStep ha h (readAt 5 7 off) (by omega) aligned wide (dl _ h.board) rfl 5 (by decide) _ _
    (loadField ha h 5 7 off (src a j) (by rw [fromRow,imm];exact (BitVec.ofNat_add ..).symm)
      (he.srcFit hj) (he.srcAligned j) (win _ (by omega : a.len-1 < a.len))
      (fun _ hp => allowRead he hj hp) (u64At m (src a j)) (filled.pending j hj (by omega))) _ ?_
  intro u1 s1 h1 m1 val1 k1
  refine storeStep ha h1 5 28 off room (by omega) wide' (ds _ h1.board)
    (cell a (j+1)) (by rw [k1 _ (by decide),toRow,imm];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit (by omega)) (he.wordAligned _) (win _ he.valid)
    (fun _ hp => offsetWrite (by omega : j+1 < 31) hp) _ val1 _ ?_
  intro u2 s2 h2 m2 k2
  rw [m1] at m2
  exact next _ _ h2 ((k2 _).trans ((k1 _ (by decide)).trans fromRow))
    ((k2 _).trans ((k1 _ (by decide)).trans toRow)) (progress filled he (by omega) m2)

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
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by



    have count : s0.reg 11 = addr a.count := h.argRegs 1 (by simp [argsList])
    have rows : e.cpu.reg 12 = addr a.rows := h.argRegs 2 (by simp [argsList])
    refine putStep ha H0 (readAt 5 11 0) (by decide) (by decide) (by decide)
      (decode0 _ H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 11 0 a.count (by rw [count];exact BitVec.add_zero _) he.countFit he.countAligned
        ha.2.2.2.1 (fun _ hp => .inr (.inl hp)) a.len (by rw [mem0,he.length])) _ ?_
    intro u1 s1 h1 m1 val1 k1
    refine aluStep ha h1 (addi 5 5 4095) (by decide) (by decide) (by decide)
      (decode4 _ h1.board) rfl 5 (by decide) (addr (a.len-1))
      (retireAddi _ s1 h1.agree h1.board 5 5 4095) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s1 4) 5 (s1.reg 5 + 18446744073709551615#64) = _
      rw [val1,← he.dec,BitVec.sub_eq_add_neg];rfl
    intro u2 s2 h2 m2 val2 k2
    refine aluStep ha h2 (addi 6 0 240) (by decide) (by decide) (by decide)
      (decode8 _ h2.board) rfl 6 (by decide) (addr 240)
      (retireAddi _ s2 h2.agree h2.board 6 0 240) rfl rfl _ ?_
    intro u3 s3 h3 m3 val3 k3
    refine aluStep ha h3 (multiply 7 mulOp) (by decide) (by decide) (by decide)
      (decode12 _ h3.board) rfl 7 (by decide) (addr ((a.len-1)*240))
      (retireMultiply _ s3 h3.agree h3.board 7 mulOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s3 4) 7 (mult_to_bits_half (l := 64) .Signed .Signed (s3.reg 5) (s3.reg 6) .Low) = _
      rw [k3 5 (by decide),val2,val3,strideMul (by have := he.bound;omega : a.len-1 < 2^64)]
    intro u4 s4 h4 m4 val4 k4
    refine aluStep ha h4 (alu 7 12 7 .ADD) (by decide) (by decide) (by decide)
      (decode16 _ h4.board) rfl 7 (by decide) (addr (row a (a.len-1)))
      (retireAdd _ s4 h4.agree h4.board 7 12 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s4 4) 7 (s4.reg 12 + s4.reg 7) = _
      rw [h4.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide),rows,val4,← BitVec.ofNat_add];rfl
    intro u5 s5 h5 m5 val5 k5
    have arg : s5.reg 10 = addr a.index := by
      rw [k5 _ (by decide),k4 _ (by decide),k3 _ (by decide),k2 _ (by decide),k1 _ (by decide),input]
    refine putStep ha h5 (readAt 28 10 0) (by decide) (by decide) (by decide)
      (decode20 _ h5.board) rfl 28 (by decide) _ _
      (loadField ha h5 28 10 0 a.index (by rw [arg];exact BitVec.add_zero _) he.indexFit he.indexAligned
        ha.2.2.1 (fun _ hp => .inl hp) (a.pos*240) (by rw [m5,m4,m3,m2,m1,mem0,he.selected])) _ ?_
    intro u6 s6 h6 m6 val6 k6
    refine aluStep ha h6 (alu 28 12 28 .ADD) (by decide) (by decide) (by decide)
      (decode24 _ h6.board) rfl 28 (by decide) (addr (row a a.pos))
      (retireAdd _ s6 h6.agree h6.board 28 12 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s6 4) 28 (s6.reg 12 + s6.reg 28) = _
      rw [h6.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide),rows,val6,← BitVec.ofNat_add];rfl
    intro u7 s7 h7 m7 val7 k7
    have newLen : s7.reg 5 = addr (a.len-1) := by
      rw [k7 _ (by decide),k6 _ (by decide),k5 _ (by decide),k4 _ (by decide),k3 _ (by decide),val2]
    refine storeStep ha h7 5 11 0 (by decide) (by decide) (by decide) (decode28 _ h7.board)
      a.count (by rw [h7.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide),count];exact BitVec.add_zero _)
      he.countFit he.countAligned ha.2.2.2.1 (fun _ hp => .inl hp) _ newLen _ ?_
    intro u8 s8 h8 m8 k8
    rw [m7,m6,m5,m4,m3,m2,m1,mem0] at m8
    have f8 := progress (empty m a) he (by decide) m8
    have src8 : s8.reg 7 = addr (row a (a.len-1)) := by rw [k8,k7 _ (by decide),k6 _ (by decide),val5]
    have dst8 := (k8 28).trans val7
    refine copyWord ha he h8 0 (by decide) 0 rfl (by decide) (by decide) (by decide) (by decide)
      decode32 decode36 src8 dst8 f8 _ ?_
    intro u9 s9 h9 src9 dst9 f9
    refine copyWord ha he h9 1 (by decide) 8 rfl (by decide) (by decide) (by decide) (by decide)
      decode40 decode44 src9 dst9 f9 _ ?_
    intro u10 s10 h10 src10 dst10 f10
    refine copyWord ha he h10 2 (by decide) 16 rfl (by decide) (by decide) (by decide) (by decide)
      decode48 decode52 src10 dst10 f10 _ ?_
    intro u11 s11 h11 src11 dst11 f11
    refine copyWord ha he h11 3 (by decide) 24 rfl (by decide) (by decide) (by decide) (by decide)
      decode56 decode60 src11 dst11 f11 _ ?_
    intro u12 s12 h12 src12 dst12 f12
    refine copyWord ha he h12 4 (by decide) 32 rfl (by decide) (by decide) (by decide) (by decide)
      decode64 decode68 src12 dst12 f12 _ ?_
    intro u13 s13 h13 src13 dst13 f13
    refine copyWord ha he h13 5 (by decide) 40 rfl (by decide) (by decide) (by decide) (by decide)
      decode72 decode76 src13 dst13 f13 _ ?_
    intro u14 s14 h14 src14 dst14 f14
    refine copyWord ha he h14 6 (by decide) 48 rfl (by decide) (by decide) (by decide) (by decide)
      decode80 decode84 src14 dst14 f14 _ ?_
    intro u15 s15 h15 src15 dst15 f15
    refine copyWord ha he h15 7 (by decide) 56 rfl (by decide) (by decide) (by decide) (by decide)
      decode88 decode92 src15 dst15 f15 _ ?_
    intro u16 s16 h16 src16 dst16 f16
    refine copyWord ha he h16 8 (by decide) 64 rfl (by decide) (by decide) (by decide) (by decide)
      decode96 decode100 src16 dst16 f16 _ ?_
    intro u17 s17 h17 src17 dst17 f17
    refine copyWord ha he h17 9 (by decide) 72 rfl (by decide) (by decide) (by decide) (by decide)
      decode104 decode108 src17 dst17 f17 _ ?_
    intro u18 s18 h18 src18 dst18 f18
    refine copyWord ha he h18 10 (by decide) 80 rfl (by decide) (by decide) (by decide) (by decide)
      decode112 decode116 src18 dst18 f18 _ ?_
    intro u19 s19 h19 src19 dst19 f19
    refine copyWord ha he h19 11 (by decide) 88 rfl (by decide) (by decide) (by decide) (by decide)
      decode120 decode124 src19 dst19 f19 _ ?_
    intro u20 s20 h20 src20 dst20 f20
    refine copyWord ha he h20 12 (by decide) 96 rfl (by decide) (by decide) (by decide) (by decide)
      decode128 decode132 src20 dst20 f20 _ ?_
    intro u21 s21 h21 src21 dst21 f21
    refine copyWord ha he h21 13 (by decide) 104 rfl (by decide) (by decide) (by decide) (by decide)
      decode136 decode140 src21 dst21 f21 _ ?_
    intro u22 s22 h22 src22 dst22 f22
    refine copyWord ha he h22 14 (by decide) 112 rfl (by decide) (by decide) (by decide) (by decide)
      decode144 decode148 src22 dst22 f22 _ ?_
    intro u23 s23 h23 src23 dst23 f23
    refine copyWord ha he h23 15 (by decide) 120 rfl (by decide) (by decide) (by decide) (by decide)
      decode152 decode156 src23 dst23 f23 _ ?_
    intro u24 s24 h24 src24 dst24 f24
    refine copyWord ha he h24 16 (by decide) 128 rfl (by decide) (by decide) (by decide) (by decide)
      decode160 decode164 src24 dst24 f24 _ ?_
    intro u25 s25 h25 src25 dst25 f25
    refine copyWord ha he h25 17 (by decide) 136 rfl (by decide) (by decide) (by decide) (by decide)
      decode168 decode172 src25 dst25 f25 _ ?_
    intro u26 s26 h26 src26 dst26 f26
    refine copyWord ha he h26 18 (by decide) 144 rfl (by decide) (by decide) (by decide) (by decide)
      decode176 decode180 src26 dst26 f26 _ ?_
    intro u27 s27 h27 src27 dst27 f27
    refine copyWord ha he h27 19 (by decide) 152 rfl (by decide) (by decide) (by decide) (by decide)
      decode184 decode188 src27 dst27 f27 _ ?_
    intro u28 s28 h28 src28 dst28 f28
    refine copyWord ha he h28 20 (by decide) 160 rfl (by decide) (by decide) (by decide) (by decide)
      decode192 decode196 src28 dst28 f28 _ ?_
    intro u29 s29 h29 src29 dst29 f29
    refine copyWord ha he h29 21 (by decide) 168 rfl (by decide) (by decide) (by decide) (by decide)
      decode200 decode204 src29 dst29 f29 _ ?_
    intro u30 s30 h30 src30 dst30 f30
    refine copyWord ha he h30 22 (by decide) 176 rfl (by decide) (by decide) (by decide) (by decide)
      decode208 decode212 src30 dst30 f30 _ ?_
    intro u31 s31 h31 src31 dst31 f31
    refine copyWord ha he h31 23 (by decide) 184 rfl (by decide) (by decide) (by decide) (by decide)
      decode216 decode220 src31 dst31 f31 _ ?_
    intro u32 s32 h32 src32 dst32 f32
    refine copyWord ha he h32 24 (by decide) 192 rfl (by decide) (by decide) (by decide) (by decide)
      decode224 decode228 src32 dst32 f32 _ ?_
    intro u33 s33 h33 src33 dst33 f33
    refine copyWord ha he h33 25 (by decide) 200 rfl (by decide) (by decide) (by decide) (by decide)
      decode232 decode236 src33 dst33 f33 _ ?_
    intro u34 s34 h34 src34 dst34 f34
    refine copyWord ha he h34 26 (by decide) 208 rfl (by decide) (by decide) (by decide) (by decide)
      decode240 decode244 src34 dst34 f34 _ ?_
    intro u35 s35 h35 src35 dst35 f35
    refine copyWord ha he h35 27 (by decide) 216 rfl (by decide) (by decide) (by decide) (by decide)
      decode248 decode252 src35 dst35 f35 _ ?_
    intro u36 s36 h36 src36 dst36 f36
    refine copyWord ha he h36 28 (by decide) 224 rfl (by decide) (by decide) (by decide) (by decide)
      decode256 decode260 src36 dst36 f36 _ ?_
    intro u37 s37 h37 src37 dst37 f37
    refine copyWord ha he h37 29 (by decide) 232 rfl (by decide) (by decide) (by decide) (by decide)
      decode264 decode268 src37 dst37 f37 _ ?_
    intro u38 s38 h38 src38 dst38 f38
    exact finish0 ha h38 (f38.finish he)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_drop_peer
