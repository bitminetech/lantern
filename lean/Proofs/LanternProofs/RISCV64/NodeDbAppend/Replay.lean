import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.NodeDbAppend.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeDbAppend

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeDbAppend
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
    (ins : instruction) (room : i+4 ≤ 152) (align : i%2 = 0)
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 152) (align : i%2 = 0)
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
    (ha : admitted e m a) (n : Nat) (hn : n < 16) :
    RAMWindow (addr (dst a+n*8)) 8 := by
  rw [show addr (dst a+n*8) = addr (dst a)+addr (n*8) from BitVec.ofNat_add ..]
  exact ha.2.2.2.1.offset (by omega)

private theorem progress {m mem mem' : Lantern.Reference.Memory} {a : Args} {n : Nat}
    (h : Filled m a n mem) (he : Entry m a) (hn : n < 16)
    (eq : mem' = store64Mem mem (addr (dst a+n*8)) (addr (value m a n))) :
    Filled m a (n+1) mem' := by
  subst mem'
  exact h.next he hn
    ⟨valueLt m a n,(u64At_store64Mem mem _ _ (he.wordFit hn)).trans (Nat.mod_eq_of_lt (valueLt m a n))⟩
    (store64Mem_outside mem _ _ (he.wordFit hn))

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 148 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 148,quiet e 150] := by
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
  have step1 := step16 ag1 bd1 updated 148 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decode148 m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 150 := advanceAt (s := s1) (i := 148) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 150 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decode150 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 148 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 150 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 150] := by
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


def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) : List Event := [
    rd e 0 (a.list+8),
    rd e 4 (countPtr a),
    quiet e 8,
    quiet e 12,
    quiet e 14,
    wr e 18 (countPtr a),
    quiet e 22,
    wr e 26 (dst a),
    quiet e 30,
    wr e 32 (dst a+8),
    rd e 36 (src a 0),
    wr e 40 (dst a+16),
    rd e 44 (src a 1),
    wr e 48 (dst a+24),
    rd e 52 (src a 2),
    wr e 56 (dst a+32),
    rd e 60 (src a 3),
    wr e 64 (dst a+40),
    rd e 68 (src a 4),
    wr e 72 (dst a+48),
    rd e 76 (src a 5),
    wr e 80 (dst a+56),
    rd e 84 (src a 6),
    wr e 88 (dst a+64),
    rd e 92 (src a 7),
    wr e 96 (dst a+72),
    rd e 100 (src a 8),
    wr e 104 (dst a+80),
    rd e 108 (src a 9),
    wr e 112 (dst a+88),
    rd e 116 (src a 10),
    wr e 120 (dst a+96),
    rd e 124 (src a 11),
    wr e 128 (dst a+104),
    rd e 132 (src a 12),
    wr e 136 (dst a+112),
    rd e 140 (src a 13),
    wr e 144 (dst a+120),
    quiet e 148,
    quiet e 150]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q


private theorem rows {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m36 : SailMachine} {s36 : CPU}
    (h36 : Ready e m a 36 m36 s36) (f36 : Filled m a 2 s36.mem)
    (dst36 : s36.reg 7 = addr (dst a)) :
    Runs e m a m36 s36 ((footprint e m a).drop 10) := by
  have ptr36 : s36.reg 11 + (0#12).signExtend 64 = addr (src a 0) := by
    have arg : e.cpu.reg 11 = addr a.ident := ha.2.1.argRegs 1 (by simp [argsList])
    rw [h36.saved 11 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (0#12).signExtend 64 = addr 0 by rfl,← BitVec.ofNat_add];rfl
  have src36 := he.source (i := 0) (by decide)
  refine putStep ha h36 (readAt 5 11 0) (by decide) (by decide) (by decide)
    (decode36 m36 h36.board) rfl 5 (by decide) _ _
    (loadField ha h36 5 11 0 (src a 0) ptr36 src36.1.fit src36.1.aligned
      (ha.2.2.2.2 0 (by decide)) src36.2 (value m a 2) (f36.read he (by decide : 0 < 14))) _ ?_
  intro m40 s40 h40 mem40 val40 keep40
  have dst40 : s40.reg 7 = addr (dst a) := by rw [keep40 _ (by decide),dst36]
  refine storeStep ha h40 5 7 16 (by decide) (by decide) (by decide) (decode40 m40 h40.board)
    (dst a+2*8) (by rw [dst40];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 2 < 16))
    (he.wordAligned 2) (outputWindow ha 2 (by decide))
    (fun _ h => offsetWrite (by decide : 2 < 16) h) _ val40 _ ?_
  intro m44 s44 h44 mem44 keep44
  have f44 : Filled m a 3 s44.mem := progress f36 he (by decide) (by rw [mem44,mem40])
  have dst44 : s44.reg 7 = addr (dst a) := by rw [keep44,dst40]
  have ptr44 : s44.reg 12 + (0#12).signExtend 64 = addr (src a 1) := by
    have arg : e.cpu.reg 12 = addr a.segment := ha.2.1.argRegs 2 (by simp [argsList])
    rw [h44.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (0#12).signExtend 64 = addr 0 by rfl,← BitVec.ofNat_add];rfl
  have src44 := he.source (i := 1) (by decide)
  refine putStep ha h44 (readAt 5 12 0) (by decide) (by decide) (by decide)
    (decode44 m44 h44.board) rfl 5 (by decide) _ _
    (loadField ha h44 5 12 0 (src a 1) ptr44 src44.1.fit src44.1.aligned
      (ha.2.2.2.2 1 (by decide)) src44.2 (value m a 3) (f44.read he (by decide : 1 < 14))) _ ?_
  intro m48 s48 h48 mem48 val48 keep48
  have dst48 : s48.reg 7 = addr (dst a) := by rw [keep48 _ (by decide),dst44]
  refine storeStep ha h48 5 7 24 (by decide) (by decide) (by decide) (decode48 m48 h48.board)
    (dst a+3*8) (by rw [dst48];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 3 < 16))
    (he.wordAligned 3) (outputWindow ha 3 (by decide))
    (fun _ h => offsetWrite (by decide : 3 < 16) h) _ val48 _ ?_
  intro m52 s52 h52 mem52 keep52
  have f52 : Filled m a 4 s52.mem := progress f44 he (by decide) (by rw [mem52,mem48])
  have dst52 : s52.reg 7 = addr (dst a) := by rw [keep52,dst48]
  have ptr52 : s52.reg 13 + (0#12).signExtend 64 = addr (src a 2) := by
    have arg : e.cpu.reg 13 = addr a.sidecars := ha.2.1.argRegs 3 (by simp [argsList])
    rw [h52.saved 13 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (0#12).signExtend 64 = addr 0 by rfl,← BitVec.ofNat_add];rfl
  have src52 := he.source (i := 2) (by decide)
  refine putStep ha h52 (readAt 5 13 0) (by decide) (by decide) (by decide)
    (decode52 m52 h52.board) rfl 5 (by decide) _ _
    (loadField ha h52 5 13 0 (src a 2) ptr52 src52.1.fit src52.1.aligned
      (ha.2.2.2.2 2 (by decide)) src52.2 (value m a 4) (f52.read he (by decide : 2 < 14))) _ ?_
  intro m56 s56 h56 mem56 val56 keep56
  have dst56 : s56.reg 7 = addr (dst a) := by rw [keep56 _ (by decide),dst52]
  refine storeStep ha h56 5 7 32 (by decide) (by decide) (by decide) (decode56 m56 h56.board)
    (dst a+4*8) (by rw [dst56];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 4 < 16))
    (he.wordAligned 4) (outputWindow ha 4 (by decide))
    (fun _ h => offsetWrite (by decide : 4 < 16) h) _ val56 _ ?_
  intro m60 s60 h60 mem60 keep60
  have f60 : Filled m a 5 s60.mem := progress f52 he (by decide) (by rw [mem60,mem56])
  have dst60 : s60.reg 7 = addr (dst a) := by rw [keep60,dst56]
  have ptr60 : s60.reg 14 + (0#12).signExtend 64 = addr (src a 3) := by
    have arg : e.cpu.reg 14 = addr a.offset := ha.2.1.argRegs 4 (by simp [argsList])
    rw [h60.saved 14 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (0#12).signExtend 64 = addr 0 by rfl,← BitVec.ofNat_add];rfl
  have src60 := he.source (i := 3) (by decide)
  refine putStep ha h60 (readAt 5 14 0) (by decide) (by decide) (by decide)
    (decode60 m60 h60.board) rfl 5 (by decide) _ _
    (loadField ha h60 5 14 0 (src a 3) ptr60 src60.1.fit src60.1.aligned
      (ha.2.2.2.2 3 (by decide)) src60.2 (value m a 5) (f60.read he (by decide : 3 < 14))) _ ?_
  intro m64 s64 h64 mem64 val64 keep64
  have dst64 : s64.reg 7 = addr (dst a) := by rw [keep64 _ (by decide),dst60]
  refine storeStep ha h64 5 7 40 (by decide) (by decide) (by decide) (decode64 m64 h64.board)
    (dst a+5*8) (by rw [dst64];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 5 < 16))
    (he.wordAligned 5) (outputWindow ha 5 (by decide))
    (fun _ h => offsetWrite (by decide : 5 < 16) h) _ val64 _ ?_
  intro m68 s68 h68 mem68 keep68
  have f68 : Filled m a 6 s68.mem := progress f60 he (by decide) (by rw [mem68,mem64])
  have dst68 : s68.reg 7 = addr (dst a) := by rw [keep68,dst64]
  have ptr68 : s68.reg 15 + (0#12).signExtend 64 = addr (src a 4) := by
    have arg : e.cpu.reg 15 = addr a.record := ha.2.1.argRegs 5 (by simp [argsList])
    rw [h68.saved 15 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (0#12).signExtend 64 = addr 0 by rfl,← BitVec.ofNat_add];rfl
  have src68 := he.source (i := 4) (by decide)
  refine putStep ha h68 (readAt 5 15 0) (by decide) (by decide) (by decide)
    (decode68 m68 h68.board) rfl 5 (by decide) _ _
    (loadField ha h68 5 15 0 (src a 4) ptr68 src68.1.fit src68.1.aligned
      (ha.2.2.2.2 4 (by decide)) src68.2 (value m a 6) (f68.read he (by decide : 4 < 14))) _ ?_
  intro m72 s72 h72 mem72 val72 keep72
  have dst72 : s72.reg 7 = addr (dst a) := by rw [keep72 _ (by decide),dst68]
  refine storeStep ha h72 5 7 48 (by decide) (by decide) (by decide) (decode72 m72 h72.board)
    (dst a+6*8) (by rw [dst72];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 6 < 16))
    (he.wordAligned 6) (outputWindow ha 6 (by decide))
    (fun _ h => offsetWrite (by decide : 6 < 16) h) _ val72 _ ?_
  intro m76 s76 h76 mem76 keep76
  have f76 : Filled m a 7 s76.mem := progress f68 he (by decide) (by rw [mem76,mem72])
  have dst76 : s76.reg 7 = addr (dst a) := by rw [keep76,dst72]
  have ptr76 : s76.reg 15 + (8#12).signExtend 64 = addr (src a 5) := by
    have arg : e.cpu.reg 15 = addr a.record := ha.2.1.argRegs 5 (by simp [argsList])
    rw [h76.saved 15 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (8#12).signExtend 64 = addr 8 by rfl,← BitVec.ofNat_add];rfl
  have src76 := he.source (i := 5) (by decide)
  refine putStep ha h76 (readAt 5 15 8) (by decide) (by decide) (by decide)
    (decode76 m76 h76.board) rfl 5 (by decide) _ _
    (loadField ha h76 5 15 8 (src a 5) ptr76 src76.1.fit src76.1.aligned
      (ha.2.2.2.2 5 (by decide)) src76.2 (value m a 7) (f76.read he (by decide : 5 < 14))) _ ?_
  intro m80 s80 h80 mem80 val80 keep80
  have dst80 : s80.reg 7 = addr (dst a) := by rw [keep80 _ (by decide),dst76]
  refine storeStep ha h80 5 7 56 (by decide) (by decide) (by decide) (decode80 m80 h80.board)
    (dst a+7*8) (by rw [dst80];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 7 < 16))
    (he.wordAligned 7) (outputWindow ha 7 (by decide))
    (fun _ h => offsetWrite (by decide : 7 < 16) h) _ val80 _ ?_
  intro m84 s84 h84 mem84 keep84
  have f84 : Filled m a 8 s84.mem := progress f76 he (by decide) (by rw [mem84,mem80])
  have dst84 : s84.reg 7 = addr (dst a) := by rw [keep84,dst80]
  have ptr84 : s84.reg 15 + (16#12).signExtend 64 = addr (src a 6) := by
    have arg : e.cpu.reg 15 = addr a.record := ha.2.1.argRegs 5 (by simp [argsList])
    rw [h84.saved 15 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (16#12).signExtend 64 = addr 16 by rfl,← BitVec.ofNat_add];rfl
  have src84 := he.source (i := 6) (by decide)
  refine putStep ha h84 (readAt 5 15 16) (by decide) (by decide) (by decide)
    (decode84 m84 h84.board) rfl 5 (by decide) _ _
    (loadField ha h84 5 15 16 (src a 6) ptr84 src84.1.fit src84.1.aligned
      (ha.2.2.2.2 6 (by decide)) src84.2 (value m a 8) (f84.read he (by decide : 6 < 14))) _ ?_
  intro m88 s88 h88 mem88 val88 keep88
  have dst88 : s88.reg 7 = addr (dst a) := by rw [keep88 _ (by decide),dst84]
  refine storeStep ha h88 5 7 64 (by decide) (by decide) (by decide) (decode88 m88 h88.board)
    (dst a+8*8) (by rw [dst88];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 8 < 16))
    (he.wordAligned 8) (outputWindow ha 8 (by decide))
    (fun _ h => offsetWrite (by decide : 8 < 16) h) _ val88 _ ?_
  intro m92 s92 h92 mem92 keep92
  have f92 : Filled m a 9 s92.mem := progress f84 he (by decide) (by rw [mem92,mem88])
  have dst92 : s92.reg 7 = addr (dst a) := by rw [keep92,dst88]
  have ptr92 : s92.reg 15 + (24#12).signExtend 64 = addr (src a 7) := by
    have arg : e.cpu.reg 15 = addr a.record := ha.2.1.argRegs 5 (by simp [argsList])
    rw [h92.saved 15 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (24#12).signExtend 64 = addr 24 by rfl,← BitVec.ofNat_add];rfl
  have src92 := he.source (i := 7) (by decide)
  refine putStep ha h92 (readAt 5 15 24) (by decide) (by decide) (by decide)
    (decode92 m92 h92.board) rfl 5 (by decide) _ _
    (loadField ha h92 5 15 24 (src a 7) ptr92 src92.1.fit src92.1.aligned
      (ha.2.2.2.2 7 (by decide)) src92.2 (value m a 9) (f92.read he (by decide : 7 < 14))) _ ?_
  intro m96 s96 h96 mem96 val96 keep96
  have dst96 : s96.reg 7 = addr (dst a) := by rw [keep96 _ (by decide),dst92]
  refine storeStep ha h96 5 7 72 (by decide) (by decide) (by decide) (decode96 m96 h96.board)
    (dst a+9*8) (by rw [dst96];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 9 < 16))
    (he.wordAligned 9) (outputWindow ha 9 (by decide))
    (fun _ h => offsetWrite (by decide : 9 < 16) h) _ val96 _ ?_
  intro m100 s100 h100 mem100 keep100
  have f100 : Filled m a 10 s100.mem := progress f92 he (by decide) (by rw [mem100,mem96])
  have dst100 : s100.reg 7 = addr (dst a) := by rw [keep100,dst96]
  have ptr100 : s100.reg 15 + (32#12).signExtend 64 = addr (src a 8) := by
    have arg : e.cpu.reg 15 = addr a.record := ha.2.1.argRegs 5 (by simp [argsList])
    rw [h100.saved 15 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (32#12).signExtend 64 = addr 32 by rfl,← BitVec.ofNat_add];rfl
  have src100 := he.source (i := 8) (by decide)
  refine putStep ha h100 (readAt 5 15 32) (by decide) (by decide) (by decide)
    (decode100 m100 h100.board) rfl 5 (by decide) _ _
    (loadField ha h100 5 15 32 (src a 8) ptr100 src100.1.fit src100.1.aligned
      (ha.2.2.2.2 8 (by decide)) src100.2 (value m a 10) (f100.read he (by decide : 8 < 14))) _ ?_
  intro m104 s104 h104 mem104 val104 keep104
  have dst104 : s104.reg 7 = addr (dst a) := by rw [keep104 _ (by decide),dst100]
  refine storeStep ha h104 5 7 80 (by decide) (by decide) (by decide) (decode104 m104 h104.board)
    (dst a+10*8) (by rw [dst104];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 10 < 16))
    (he.wordAligned 10) (outputWindow ha 10 (by decide))
    (fun _ h => offsetWrite (by decide : 10 < 16) h) _ val104 _ ?_
  intro m108 s108 h108 mem108 keep108
  have f108 : Filled m a 11 s108.mem := progress f100 he (by decide) (by rw [mem108,mem104])
  have dst108 : s108.reg 7 = addr (dst a) := by rw [keep108,dst104]
  have ptr108 : s108.reg 15 + (40#12).signExtend 64 = addr (src a 9) := by
    have arg : e.cpu.reg 15 = addr a.record := ha.2.1.argRegs 5 (by simp [argsList])
    rw [h108.saved 15 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (40#12).signExtend 64 = addr 40 by rfl,← BitVec.ofNat_add];rfl
  have src108 := he.source (i := 9) (by decide)
  refine putStep ha h108 (readAt 5 15 40) (by decide) (by decide) (by decide)
    (decode108 m108 h108.board) rfl 5 (by decide) _ _
    (loadField ha h108 5 15 40 (src a 9) ptr108 src108.1.fit src108.1.aligned
      (ha.2.2.2.2 9 (by decide)) src108.2 (value m a 11) (f108.read he (by decide : 9 < 14))) _ ?_
  intro m112 s112 h112 mem112 val112 keep112
  have dst112 : s112.reg 7 = addr (dst a) := by rw [keep112 _ (by decide),dst108]
  refine storeStep ha h112 5 7 88 (by decide) (by decide) (by decide) (decode112 m112 h112.board)
    (dst a+11*8) (by rw [dst112];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 11 < 16))
    (he.wordAligned 11) (outputWindow ha 11 (by decide))
    (fun _ h => offsetWrite (by decide : 11 < 16) h) _ val112 _ ?_
  intro m116 s116 h116 mem116 keep116
  have f116 : Filled m a 12 s116.mem := progress f108 he (by decide) (by rw [mem116,mem112])
  have dst116 : s116.reg 7 = addr (dst a) := by rw [keep116,dst112]
  have ptr116 : s116.reg 15 + (48#12).signExtend 64 = addr (src a 10) := by
    have arg : e.cpu.reg 15 = addr a.record := ha.2.1.argRegs 5 (by simp [argsList])
    rw [h116.saved 15 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (48#12).signExtend 64 = addr 48 by rfl,← BitVec.ofNat_add];rfl
  have src116 := he.source (i := 10) (by decide)
  refine putStep ha h116 (readAt 5 15 48) (by decide) (by decide) (by decide)
    (decode116 m116 h116.board) rfl 5 (by decide) _ _
    (loadField ha h116 5 15 48 (src a 10) ptr116 src116.1.fit src116.1.aligned
      (ha.2.2.2.2 10 (by decide)) src116.2 (value m a 12) (f116.read he (by decide : 10 < 14))) _ ?_
  intro m120 s120 h120 mem120 val120 keep120
  have dst120 : s120.reg 7 = addr (dst a) := by rw [keep120 _ (by decide),dst116]
  refine storeStep ha h120 5 7 96 (by decide) (by decide) (by decide) (decode120 m120 h120.board)
    (dst a+12*8) (by rw [dst120];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 12 < 16))
    (he.wordAligned 12) (outputWindow ha 12 (by decide))
    (fun _ h => offsetWrite (by decide : 12 < 16) h) _ val120 _ ?_
  intro m124 s124 h124 mem124 keep124
  have f124 : Filled m a 13 s124.mem := progress f116 he (by decide) (by rw [mem124,mem120])
  have dst124 : s124.reg 7 = addr (dst a) := by rw [keep124,dst120]
  have ptr124 : s124.reg 15 + (56#12).signExtend 64 = addr (src a 11) := by
    have arg : e.cpu.reg 15 = addr a.record := ha.2.1.argRegs 5 (by simp [argsList])
    rw [h124.saved 15 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (56#12).signExtend 64 = addr 56 by rfl,← BitVec.ofNat_add];rfl
  have src124 := he.source (i := 11) (by decide)
  refine putStep ha h124 (readAt 5 15 56) (by decide) (by decide) (by decide)
    (decode124 m124 h124.board) rfl 5 (by decide) _ _
    (loadField ha h124 5 15 56 (src a 11) ptr124 src124.1.fit src124.1.aligned
      (ha.2.2.2.2 11 (by decide)) src124.2 (value m a 13) (f124.read he (by decide : 11 < 14))) _ ?_
  intro m128 s128 h128 mem128 val128 keep128
  have dst128 : s128.reg 7 = addr (dst a) := by rw [keep128 _ (by decide),dst124]
  refine storeStep ha h128 5 7 104 (by decide) (by decide) (by decide) (decode128 m128 h128.board)
    (dst a+13*8) (by rw [dst128];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 13 < 16))
    (he.wordAligned 13) (outputWindow ha 13 (by decide))
    (fun _ h => offsetWrite (by decide : 13 < 16) h) _ val128 _ ?_
  intro m132 s132 h132 mem132 keep132
  have f132 : Filled m a 14 s132.mem := progress f124 he (by decide) (by rw [mem132,mem128])
  have dst132 : s132.reg 7 = addr (dst a) := by rw [keep132,dst128]
  have ptr132 : s132.reg 15 + (64#12).signExtend 64 = addr (src a 12) := by
    have arg : e.cpu.reg 15 = addr a.record := ha.2.1.argRegs 5 (by simp [argsList])
    rw [h132.saved 15 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (64#12).signExtend 64 = addr 64 by rfl,← BitVec.ofNat_add];rfl
  have src132 := he.source (i := 12) (by decide)
  refine putStep ha h132 (readAt 5 15 64) (by decide) (by decide) (by decide)
    (decode132 m132 h132.board) rfl 5 (by decide) _ _
    (loadField ha h132 5 15 64 (src a 12) ptr132 src132.1.fit src132.1.aligned
      (ha.2.2.2.2 12 (by decide)) src132.2 (value m a 14) (f132.read he (by decide : 12 < 14))) _ ?_
  intro m136 s136 h136 mem136 val136 keep136
  have dst136 : s136.reg 7 = addr (dst a) := by rw [keep136 _ (by decide),dst132]
  refine storeStep ha h136 5 7 112 (by decide) (by decide) (by decide) (decode136 m136 h136.board)
    (dst a+14*8) (by rw [dst136];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 14 < 16))
    (he.wordAligned 14) (outputWindow ha 14 (by decide))
    (fun _ h => offsetWrite (by decide : 14 < 16) h) _ val136 _ ?_
  intro m140 s140 h140 mem140 keep140
  have f140 : Filled m a 15 s140.mem := progress f132 he (by decide) (by rw [mem140,mem136])
  have dst140 : s140.reg 7 = addr (dst a) := by rw [keep140,dst136]
  have ptr140 : s140.reg 15 + (72#12).signExtend 64 = addr (src a 13) := by
    have arg : e.cpu.reg 15 = addr a.record := ha.2.1.argRegs 5 (by simp [argsList])
    rw [h140.saved 15 (by decide) (by decide) (by decide) (by decide) (by decide),arg,
      show (72#12).signExtend 64 = addr 72 by rfl,← BitVec.ofNat_add];rfl
  have src140 := he.source (i := 13) (by decide)
  refine putStep ha h140 (readAt 5 15 72) (by decide) (by decide) (by decide)
    (decode140 m140 h140.board) rfl 5 (by decide) _ _
    (loadField ha h140 5 15 72 (src a 13) ptr140 src140.1.fit src140.1.aligned
      (ha.2.2.2.2 13 (by decide)) src140.2 (value m a 15) (f140.read he (by decide : 13 < 14))) _ ?_
  intro m144 s144 h144 mem144 val144 keep144
  have dst144 : s144.reg 7 = addr (dst a) := by rw [keep144 _ (by decide),dst140]
  refine storeStep ha h144 5 7 120 (by decide) (by decide) (by decide) (decode144 m144 h144.board)
    (dst a+15*8) (by rw [dst144];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 15 < 16))
    (he.wordAligned 15) (outputWindow ha 15 (by decide))
    (fun _ h => offsetWrite (by decide : 15 < 16) h) _ val144 _ ?_
  intro m148 s148 h148 mem148 keep148
  have f148 : Filled m a 16 s148.mem := progress f140 he (by decide) (by rw [mem148,mem144])
  exact finish0 ha h148 (f148.finish he)
private theorem Ready.narrow {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat} {u u' : SailMachine} {s : CPU} (h : Ready e m a j u s)
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 28 ∨ r = 10)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 2) r v)) (bd : ScalarBoard u') :
    Ready e m a (j+2) u' (cpuPut (cpuAdvance s 2) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 2,by rw [cpuPut_mem];exact h.frame,?_,ag,bd⟩
  intro k x y z w t
  exact (putOther s 2 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t)

private theorem putShort {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 152) (align : i%2 = 0)
    (wide : isRVC (half i) = true) (decode : Dec16 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 10)
    (v : Addr) (data : List DataAccess)
    (exec : ∃ w, (retireScalar 2 ins).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w (cpuPut (cpuAdvance s 2) rd v) ∧ SystemRegistersAgree u w ∧
      cpuStep s ins = cpuPut (cpuAdvance s 2) rd v ∧ accesses s ins = data)
    (log : List Event)
    (next : ∀ w t, Ready e m a (i+2) w t → t.mem = s.mem → t.reg rd = v →
      (∀ k, k ≠ rd → t.reg k = s.reg k) → Runs e m a w t log) :
    Runs e m a u s (⟨pcAt e i,e.cpu.reg 2,data,none⟩ :: log) := by
  have code : Placed e.canRead e.base s.mem := h.code ha
  obtain ⟨w,rt,bd,ag,sys,cpu,acc⟩ := exec
  have step := step16 h.agree h.board code i align (by omega) h.pc (.inl room) ins wide decode rt
  let t := cpuPut (cpuAdvance s 2) rd v
  have obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ⟨pcAt e i,e.cpu.reg 2,data,none⟩ := by
    rw [h.pc,h.sp,acc]
  have ready : Ready e m a (i+2) w t := h.narrow rd v (by rcases dst with rfl|rfl|rfl|rfl|rfl <;> decide) ag bd
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t ready (by unfold t;rw [cpuPut_mem];rfl) (putSelf s 2 rd v hn) (fun k => putOther s 2 rd k v)
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩


theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.list := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by
    have listWin (j : Nat) (lim : j+8 ≤ 24) : RAMWindow (addr (a.list+j)) 8 := by
      rw [show addr (a.list+j) = addr a.list + addr j from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset lim
    refine putStep ha H0 (readAt 5 10 8) (by decide) (by decide) (by decide)
      (decode0 m0 H0.board) rfl 5 (by decide) _ _
      (loadField ha H0 5 10 8 (a.list+8) (by rw [input];exact (BitVec.ofNat_add ..).symm)
        he.startFit (by have := he.listAligned;omega) (listWin 8 (by decide))
        (fun _ hp => .inl (by unfold Within at *;omega)) a.start (by rw [mem0,he.startEq])) _ ?_
    intro m4 s4 H4 mem4 val4 keep4
    have arg4 : s4.reg 10 = addr a.list := by rw [keep4 _ (by decide),input]
    refine putStep ha H4 (readAt 6 10 16) (by decide) (by decide) (by decide)
      (decode4 m4 H4.board) rfl 6 (by decide) _ _
      (loadField ha H4 6 10 16 (countPtr a) (by rw [arg4];exact (BitVec.ofNat_add ..).symm)
        he.countFit (by have := he.listAligned;unfold countPtr;omega) (listWin 16 (by decide))
        (fun _ hp => .inl (by unfold Within countPtr at *;omega)) a.used (by rw [mem4,mem0,he.countEq])) _ ?_
    intro m8 s8 H8 mem8 val8 keep8
    refine putStep ha H8 (alu 7 10 5 .ADD) (by decide) (by decide) (by decide)
      (decode8 m8 H8.board) rfl 7 (by decide) (s8.reg 10+s8.reg 5) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m8 s8 H8.agree H8.board 7 10 5
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m12 s12 H12 mem12 val12 keep12
    refine putShort ha H12 _ (by decide) (by decide) (by decide)
      (decode12 m12 H12.board) rfl 7 (by decide) (s12.reg 7+s12.reg 6) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := PtcVote.retireGprExpanded H12.agree H12.board 2
        (.Make_instruction_C (.C_ADD (.Regidx 7,.Regidx 6))) (alu 7 7 6 .ADD) 7 _ rfl
        (exec_RTYPE _ s12 (H12.agree.regs.next _) 6 7 7 .ADD)
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m14 s14 H14 mem14 val14 keep14
    have dst14 : s14.reg 7 = addr (dst a) := by
      rw [val14,val12,keep12 6 (by decide),val8,keep8 10 (by decide),keep8 5 (by decide),val4,arg4,
        ← BitVec.ofNat_add,← BitVec.ofNat_add]
    refine putStep ha H14 (addi 6 6 128) (by decide) (by decide) (by decide)
      (decode14 m14 H14.board) rfl 6 (by decide) (s14.reg 6 + 128) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m14 s14 H14.agree H14.board 6 6 128
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m18 s18 H18 mem18 val18 keep18
    have count18 : s18.reg 6 = addr (a.used+128) := by
      rw [val18,keep14 _ (by decide),keep12 _ (by decide),val8];exact (BitVec.ofNat_add ..).symm
    have ptr18 : s18.reg 10 = addr a.list := by
      rw [keep18 _ (by decide),keep14 _ (by decide),keep12 _ (by decide),keep8 _ (by decide),arg4]
    refine storeStep ha H18 6 10 16 (by decide) (by decide) (by decide) (decode18 m18 H18.board)
      (countPtr a) (by rw [ptr18];exact (BitVec.ofNat_add ..).symm) he.countFit
      (by have := he.listAligned;unfold countPtr;omega) (listWin 16 (by decide)) (fun _ hp => .inl hp) _ count18 _ ?_
    intro m22 s22 H22 mem22 keep22
    have f22 : Filled m a 0 s22.mem := by
      rw [mem22,mem18,mem14,mem12,mem8,mem4,mem0]
      exact initial (m':=m) (fun _ => rfl)
        ⟨he.usedLt,(u64At_store64Mem m _ _ he.countFit).trans (Nat.mod_eq_of_lt he.usedLt)⟩
        (store64Mem_outside m _ _ he.countFit)
    refine putStep ha H22 (addi 5 0 128) (by decide) (by decide) (by decide)
      (decode22 m22 H22.board) rfl 5 (by decide) (s22.reg 0+128) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m22 s22 H22.agree H22.board 5 0 128
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m26 s26 H26 mem26 val26 keep26
    have dst26 : s26.reg 7 = addr (dst a) := by rw [keep26 _ (by decide),keep22,keep18 _ (by decide),dst14]
    have size26 : s26.reg 5 = addr 128 := by rw [val26];simp [CPU.reg,addr]
    refine storeStep ha H26 5 7 0 (by decide) (by decide) (by decide) (decode26 m26 H26.board)
      (dst a+0*8) (by rw [dst26];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 0 < 16))
      (he.wordAligned 0) (outputWindow ha 0 (by decide)) (fun _ hp => offsetWrite (by decide : 0 < 16) hp)
      _ size26 _ ?_
    intro m30 s30 H30 mem30 keep30
    have f30 : Filled m a 1 s30.mem := progress f22 he (by decide) (by rw [mem30,mem26];rfl)
    refine putShort ha H30 _ (by decide) (by decide) (by decide) (decode30 m30 H30.board)
      rfl 5 (by decide) (addr 9) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := PtcVote.retireGprExpanded H30.agree H30.board 2
        (.Make_instruction_C (.C_LI (9,.Regidx 5))) (addi 5 0 9) 5 _ rfl
        (exec_ITYPE _ s30 (H30.agree.regs.next _) 9 0 5 .ADDI)
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m32 s32 H32 mem32 val32 keep32
    have dst32 : s32.reg 7 = addr (dst a) := by rw [keep32 _ (by decide),keep30,dst26]
    refine storeStep ha H32 5 7 8 (by decide) (by decide) (by decide) (decode32 m32 H32.board)
      (dst a+1*8) (by rw [dst32];exact (BitVec.ofNat_add ..).symm) (he.wordFit (by decide : 1 < 16))
      (he.wordAligned 1) (outputWindow ha 1 (by decide)) (fun _ hp => offsetWrite (by decide : 1 < 16) hp)
      _ val32 _ ?_
    intro m36 s36 H36 mem36 keep36
    have f36 : Filled m a 2 s36.mem := progress f30 he (by decide) (by rw [mem36,mem32];rfl)
    exact rows ha he H36 f36 (by rw [keep36,dst32])
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.NodeDbAppend
