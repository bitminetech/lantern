import LanternProofs.RISCV64.SeenAddRoot.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.SeenAddRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenAddRoot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSll)
open lantern_store_size (accesses alu retireAdd)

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

def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  [rd e 0 (a.seen+104), rd e 4 (a.seen+96),
    quiet e 8, quiet e 12,
    quiet e 16, rd e 20 (a.row+0), wr e 24 (dst a+0),
    rd e 28 (a.row+8), wr e 32 (dst a+8), rd e 36 (a.row+16), wr e 40 (dst a+16),
    rd e 44 (a.row+24), wr e 48 (dst a+24), rd e 52 (a.row+32), wr e 56 (dst a+32),
    rd e 60 (a.row+40), wr e 64 (dst a+40), rd e 68 (a.row+48), wr e 72 (dst a+48),
    rd e 76 (a.row+56), wr e 80 (dst a+56), rd e 84 (a.row+64), wr e 88 (dst a+64),
    rd e 92 (a.row+72), wr e 96 (dst a+72), rd e 100 (a.row+80), wr e 104 (dst a+80),
    rd e 108 (a.row+88), wr e 112 (dst a+88), rd e 116 (a.row+96), wr e 120 (dst a+96),
    rd e 124 (a.row+104), wr e 128 (dst a+104), rd e 132 (a.row+112), wr e 136 (dst a+112),
    rd e 140 (a.row+120), wr e 144 (dst a+120), quiet e 148,
    wr e 152 (countPtr a), quiet e 156,
    quiet e 158]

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 12 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 13 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (input : s.reg 10 = addr a.seen) (mem : s.mem = m)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ 112) (choices : off = 96 ∨ off = 104) (align : off % 8 = 0) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd 10 imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (a.seen + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (a.seen + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases choices with rfl|rfl <;> rfl
  have ptr : s.reg 10 + imm.signExtend 64 = addr (a.seen + off) := by
    rw [input, immEq, ← BitVec.ofNat_add]
  have fit : Fits (a.seen + off) 8 := by
    have hf := he.nodeFits
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg 10 + imm.signExtend 64) 8 := by
    rw [input, immEq]
    exact ha.2.2.1.offset ok
  have hal : (s.reg 10 + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.seen + off < 2^64)]
    have := he.seenAligned
    omega
  have hr : canReadSpan e.canRead (s.reg 10 + imm.signExtend 64) 8 = true := by
    rw [ptr]

    have header : Fits (a.seen+96) 16 := by
      have := he.nodeFits
      unfold Fits at this ⊢
      omega
    rcases choices with rfl|rfl
    · exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (Or.inl
        (addr_within_sub header (by decide : 0+8 ≤ 16) hj)))
    · exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (Or.inl
        (addr_within_sub header (by decide : 8+8 ≤ 16) hj)))
  obtain ⟨v, rt, bv, av, sys⟩ := NodeForkLimit.retire_load_8 u s ag bd 4 10 rd imm win hal hr
  have val : read64Mem s.mem (s.reg 10 + imm.signExtend 64) = addr (u64At m (a.seen + off)) := by
    rw [ptr, mem, read64Mem_eq_ofNat_u64At m _ fit]
  refine ⟨v, rt, bv, ?_, sys, ?_, ?_⟩
  · unfold dest
    rw [← val]
    exact av
  · unfold dest
    rw [← val]
    rfl
  · exact congrArg (fun p => [DataAccess.mk false p 8]) ptr

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  copied : Copied m a n s.mem
  saved : ∀ r, r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 10 → r ≠ 15 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {m : Lantern.Reference.Memory} {a : Args} {n i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e m a n i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide)

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (log : List Event) : Prop :=
  ∃ f : Final, SailWalk e.canRead u s f.sail f.cpu log ∧ Returned e f ∧
    SystemRegistersAgree u f.sail ∧ spec.result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    (∀ q, ¬spec.writable m a q → f.cpu.mem q = m q)

private theorem Ready.code {e : Env} {m : Lantern.Reference.Memory} {a : Args} {n i : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e m a n i u s) (ha : admitted e m a) :
    Placed e.canRead e.base s.mem := by
  apply keepCode ha (ha.1.placed ▸ ha.2.1.placed)
  intro q hq
  exact (h.copied.frame q hq).trans (ha.2.1.memory q).symm

private theorem Ready.update {e : Env} {m : Lantern.Reference.Memory} {a : Args} {n j : Nat} {u u' : SailMachine} {s : CPU} (h : Ready e m a n j u s)
    (r : Reg) (v : Addr) (ok : r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 10)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e m a n (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.copied,?_,ag,bd⟩
  intro k x y z w t
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t)

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {n i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a n i u s)
    (ins : instruction) (room : i+4 ≤ 160) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 12 ∨ rd = 13 ∨ rd = 14 ∨ rd = 15 ∨ rd = 10)
    (v : Addr) (data : List DataAccess)
    (exec : ∃ w, (retireScalar 4 ins).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w (cpuPut (cpuAdvance s 4) rd v) ∧ SystemRegistersAgree u w ∧
      cpuStep s ins = cpuPut (cpuAdvance s 4) rd v ∧ accesses s ins = data)
    (log : List Event)
    (next : ∀ w t, Ready e m a n (i+4) w t → t.mem = s.mem → t.reg rd = v →
      (∀ k, k ≠ rd → t.reg k = s.reg k) → Runs e m a w t log) :
    Runs e m a u s (⟨pcAt e i,e.cpu.reg 2,data,none⟩ :: log) := by
  have code : Placed e.canRead e.base s.mem := h.code ha
  obtain ⟨w,rt,bd,ag,sys,cpu,acc⟩ := exec
  have step := step32 h.agree h.board code i align room h.pc ins wide decode rt
  let t := cpuPut (cpuAdvance s 4) rd v
  have obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ⟨pcAt e i,e.cpu.reg 2,data,none⟩ := by
    rw [h.pc,h.sp,acc]
  have ready : Ready e m a n (i+4) w t := h.update rd v (by rcases dst with rfl|rfl|rfl|rfl|rfl <;> decide) ag bd
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t ready (by unfold t;rw [cpuPut_mem];rfl) (putSelf s 4 rd v hn) (fun k => putOther s 4 rd k v)
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩


private theorem wordStep {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (hn : n < 16) (hi : i+8 ≤ 160) (al : i%2 = 0)
    (imm : BitVec 12) (ext : imm.signExtend 64 = addr (n*8))
    (wide : isRVC (half i) = false) (wide' : isRVC (half (i+4)) = false)
    (dec : ∀ u, ScalarBoard u → Dec32 u i (readAt 15 11 imm))
    (dec' : ∀ u, ScalarBoard u → Dec32 u (i+4) (publish 15 12 imm))
    {u : SailMachine} {s : CPU} (h : Ready e m a n i u s)
    (out : s.reg 12 = addr (dst a)) (count : s.reg 13 = addr a.count) (input : s.reg 10 = addr a.seen)
    (log : List Event)
    (next : ∀ v t, Ready e m a (n+1) (i+8) v t → t.reg 12 = addr (dst a) →
      t.reg 13 = addr a.count → t.reg 10 = addr a.seen → Runs e m a v t log) :
    Runs e m a u s (rd e i (a.row+n*8)::wr e (i+4) (dst a+n*8)::log) := by
  let value := addr (u64At m (a.row+n*8))
  have limit : n*8+8 ≤ 128 := by omega
  refine putStep ha h (readAt 15 11 imm) (by omega) al wide (dec u h.board) rfl 15 (by decide)
    value [⟨false,addr (a.row+n*8),8⟩] ?_ _ ?_
  · have row : s.reg 11 = addr a.row :=
      (h.saved _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (ha.2.1.argRegs 1 (by simp [argsList]))
    have ptr : s.reg 11 + imm.signExtend 64 = addr (a.row+n*8) := by
      rw [row,ext,← BitVec.ofNat_add]
    have fit : Fits (a.row+n*8) 8 := by have := he.rowFit;unfold Fits at this ⊢;omega
    have win : RAMWindow (s.reg 11 + imm.signExtend 64) 8 := by
      rw [row,ext]
      exact ha.2.2.2.1.offset limit
    have hal : (s.reg 11 + imm.signExtend 64).toNat % 8 = 0 := by
      unfold Fits at fit
      rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.row+n*8 < 2^64)]
      have := he.rowAligned
      omega
    have hr : canReadSpan e.canRead (s.reg 11 + imm.signExtend 64) 8 = true := by
      rw [ptr]
      exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (Or.inr (addr_within_sub he.rowFit limit hj)))
    obtain ⟨v,rt,bv,av,sys⟩ := NodeForkLimit.retire_load_8 u s h.agree h.board 4 11 15 imm win hal hr
    have val : read64Mem s.mem (s.reg 11 + imm.signExtend 64) = value := by
      rw [ptr,read64Mem_eq_ofNat_u64At s.mem _ fit,h.copied.read he limit]
    refine ⟨v,rt,bv,?_,sys,?_,congrArg (fun p => [DataAccess.mk false p 8]) ptr⟩
    · rw [← val];exact av
    · rw [← val];rfl
  intro v b B _ val keep
  have dest : b.reg 12 = addr (dst a) := (keep 12 (by decide)).trans out
  have ptr : b.reg 12 + imm.signExtend 64 = addr (dst a+n*8) := by
    rw [dest,ext,← BitVec.ofNat_add]
  have win : RAMWindow (b.reg 12 + imm.signExtend 64) 8 := by
    rw [dest,ext]
    exact ha.2.2.2.2.offset limit
  have fit := he.wordFits limit
  have hal : (b.reg 12 + imm.signExtend 64).toNat % 8 = 0 := by
    have := he.dstAligned
    unfold Fits at fit
    rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : dst a+n*8 < 2^64)]
    omega
  obtain ⟨w,rt,bw,aw,sys⟩ := NodeForkLimit.retire_store_8 v b B.agree B.board 4 15 12 imm win hal
  have step := step32 B.agree B.board (B.code ha) (i+4) (by omega) hi B.pc
    (publish 15 12 imm) wide' (dec' v B.board) rt
  let post := store64Mem b.mem (addr (dst a+n*8)) value
  let c := { cpuAdvance b 4 with mem := post }
  have cpu : cpuStep b (publish 15 12 imm) = c := by
    change { cpuAdvance b 4 with mem := store64Mem b.mem (b.reg 12 + imm.signExtend 64) (b.reg 15) } = _
    rw [ptr,val]
  change StateAgrees e.canRead w (cpuStep b (publish 15 12 imm)) at aw
  rw [cpu] at aw
  have C : Ready e m a (n+1) (i+8) w c := by
    refine ⟨advanceAt (s := b) B.pc 4,?_,B.saved,aw,bw⟩
    exact B.copied.next (m'' := post) he hn
      ⟨SeenSize.u64At_lt _ _,(u64At_store64Mem b.mem _ value fit).trans
        (Nat.mod_eq_of_lt (SeenSize.u64At_lt m _))⟩ (store64Mem_outside b.mem _ _ fit)
  have obs : (⟨b.pc,b.reg 2,accesses b (publish 15 12 imm),none⟩ : Event) = wr e (i+4) (dst a+n*8) :=
    Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  obtain ⟨f,wk,abi,sys',rest⟩ := next w c C dest ((keep 13 (by decide)).trans count)
    ((keep 10 (by decide)).trans input)
  exact ⟨f,toNext (e := e) step aw cpu rfl obs wk,abi,sys.trans sys',rest⟩


private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {u : SailMachine} {s : CPU} (init : Ready e m a 16 152 u s)
    (len : s.reg 13 = addr (a.count+1)) (input : s.reg 10 = addr a.seen) :
    Runs e m a u s [wr e 152 (countPtr a),quiet e 156,quiet e 158] := by
  have h := ha.2.1
  let val := addr (a.count+1)
  have agL := init.agree
  have bdL := init.board
  have pcL := init.pc
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15) : s.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2

  have spL := init.sp
  let post := store64Mem s.mem (addr (countPtr a)) val
  let s1 := { cpuAdvance s 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have ok := init.copied.finish (m'' := post) he
    ⟨he.bound,(u64At_store64Mem s.mem _ val he.countFits).trans (Nat.mod_eq_of_lt he.bound)⟩
    (store64Mem_outside s.mem _ _ he.countFits)
  have updated : Placed e.canRead e.base post :=
    keepCode ha (ha.1.placed ▸ h.placed) (fun q hq => (ok.2 q hq).trans (h.memory q).symm)
  have ptr : s.reg 10 + (104#12).signExtend 64 = addr (countPtr a) := by
    rw [input]
    exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 10 + (104#12).signExtend 64) 8 := by
    rw [input]
    exact ha.2.2.1.offset (by decide : 104+8 ≤ 112)
  have align : (s.reg 10 + (104#12).signExtend 64).toNat % 8 = 0 := by
    have fit := he.countFits
    have align := he.seenAligned
    unfold Fits countPtr at fit
    rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold countPtr;omega : countPtr a < 2^64)]
    unfold countPtr;omega
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := NodeForkLimit.retire_store_8 u s agL bdL 4 13 10 104 win align
  have step0 := step32 agL bdL (init.code ha) 152 (by decide) (by decide) pcL
    (publish 13 10 104) (by decide) (decode152 u bdL) rt0
  have cpu0 : cpuStep s (publish 13 10 104) = s1 := by
    change { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 10 + (104#12).signExtend 64) (s.reg 13) } = _
    rw [ptr,len]
  change StateAgrees e.canRead _ (cpuStep s (publish 13 10 104)) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 156 := advanceAt (s := s) (i := 152) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 156 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decodeStatus m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 158 := advanceAt (s := s1) (i := 156) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 158 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨s.pc, s.reg 2, accesses s (publish 13 10 104), none⟩ : Event) = ⟨pcAt e 152,e.cpu.reg 2,[⟨true,addr (countPtr a),8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 156 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 158 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 158] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  refine ⟨final,tail,⟨?_,?_⟩,sys0.trans (sys1.trans sys2),?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]
    exact ok

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.seen := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory

  have H0 : Ready e m a 0 0 m0 s0 :=
    ⟨pc0,initial a h.memory,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by
    refine putStep ha H0 (readAt 13 10 104) (by decide) (by decide) (by decide)
      (decode0 m0 bd0) rfl 13 (by decide) _ _
      (loadField ha he ag0 bd0 input mem0 13 104 (by decide) (by decide) (by decide)) _ ?_
    intro m1 s1 H1 mem1 count keep1
    have cnt : s1.reg 13 = addr a.count := count.trans (congrArg addr he.countEq)
    refine putStep ha H1 (readAt 12 10 96) (by decide) (by decide) (by decide)
      (decode4 m1 H1.board) rfl 12 (by decide) _ _
      (loadField ha he H1.agree H1.board ((keep1 10 (by decide)).trans input)
        (mem1.trans mem0) 12 96 (by decide) (by decide) (by decide)) _ ?_
    intro m2 s2 H2 _ roots keep2
    have base : s2.reg 12 = addr a.roots := roots.trans (congrArg addr he.rootsEq)
    refine putStep ha H2 (alu 12 10 12 .ADD) (by decide) (by decide) (by decide)
      (decode8 m2 H2.board) rfl 12 (by decide) (s2.reg 10 + s2.reg 12) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m2 s2 H2.agree H2.board 12 10 12
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m3 s3 H3 _ val3 keep3
    refine putStep ha H3 (shift 14 13 7 .SLLI) (by decide) (by decide) (by decide)
      (decode12 m3 H3.board) rfl 14 (by decide) (s3.reg 13 <<< 7) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireSll m3 s3 H3.agree H3.board 14 13 7
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m4 s4 H4 _ val4 keep4
    refine putStep ha H4 (alu 12 12 14 .ADD) (by decide) (by decide) (by decide)
      (decode16 m4 H4.board) rfl 12 (by decide) (s4.reg 12 + s4.reg 14) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAdd m4 s4 H4.agree H4.board 12 12 14
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m5 s5 H5 _ val5 keep5

    have input5 : s5.reg 10 = addr a.seen := by
      rw [keep5 10 (by decide),keep4 10 (by decide),keep3 10 (by decide),keep2 10 (by decide),
        keep1 10 (by decide),input]
    have cnt5 : s5.reg 13 = addr a.count := by
      rw [keep5 13 (by decide),keep4 13 (by decide),keep3 13 (by decide),keep2 13 (by decide),cnt]
    have dst5 : s5.reg 12 = addr (dst a) := by
      rw [val5,keep4 12 (by decide),val3,val4,keep3 13 (by decide),keep2 13 (by decide),
        cnt,base,keep2 10 (by decide),keep1 10 (by decide),input,dst_eq]
    refine wordStep he ha 0 20 (by decide) (by decide) (by decide) 0 rfl
      (by decide) (by decide) decode20 decode24 H5 dst5 cnt5 input5 _ ?_
    intro m6 s6 H6 dst6 cnt6 input6
    refine wordStep he ha 1 28 (by decide) (by decide) (by decide) 8 rfl
      (by decide) (by decide) decode28 decode32 H6 dst6 cnt6 input6 _ ?_
    intro m7 s7 H7 dst7 cnt7 input7
    refine wordStep he ha 2 36 (by decide) (by decide) (by decide) 16 rfl
      (by decide) (by decide) decode36 decode40 H7 dst7 cnt7 input7 _ ?_
    intro m8 s8 H8 dst8 cnt8 input8
    refine wordStep he ha 3 44 (by decide) (by decide) (by decide) 24 rfl
      (by decide) (by decide) decode44 decode48 H8 dst8 cnt8 input8 _ ?_
    intro m9 s9 H9 dst9 cnt9 input9
    refine wordStep he ha 4 52 (by decide) (by decide) (by decide) 32 rfl
      (by decide) (by decide) decode52 decode56 H9 dst9 cnt9 input9 _ ?_
    intro m10 s10 H10 dst10 cnt10 input10
    refine wordStep he ha 5 60 (by decide) (by decide) (by decide) 40 rfl
      (by decide) (by decide) decode60 decode64 H10 dst10 cnt10 input10 _ ?_
    intro m11 s11 H11 dst11 cnt11 input11
    refine wordStep he ha 6 68 (by decide) (by decide) (by decide) 48 rfl
      (by decide) (by decide) decode68 decode72 H11 dst11 cnt11 input11 _ ?_
    intro m12 s12 H12 dst12 cnt12 input12
    refine wordStep he ha 7 76 (by decide) (by decide) (by decide) 56 rfl
      (by decide) (by decide) decode76 decode80 H12 dst12 cnt12 input12 _ ?_
    intro m13 s13 H13 dst13 cnt13 input13
    refine wordStep he ha 8 84 (by decide) (by decide) (by decide) 64 rfl
      (by decide) (by decide) decode84 decode88 H13 dst13 cnt13 input13 _ ?_
    intro m14 s14 H14 dst14 cnt14 input14
    refine wordStep he ha 9 92 (by decide) (by decide) (by decide) 72 rfl
      (by decide) (by decide) decode92 decode96 H14 dst14 cnt14 input14 _ ?_
    intro m15 s15 H15 dst15 cnt15 input15
    refine wordStep he ha 10 100 (by decide) (by decide) (by decide) 80 rfl
      (by decide) (by decide) decode100 decode104 H15 dst15 cnt15 input15 _ ?_
    intro m16 s16 H16 dst16 cnt16 input16
    refine wordStep he ha 11 108 (by decide) (by decide) (by decide) 88 rfl
      (by decide) (by decide) decode108 decode112 H16 dst16 cnt16 input16 _ ?_
    intro m17 s17 H17 dst17 cnt17 input17
    refine wordStep he ha 12 116 (by decide) (by decide) (by decide) 96 rfl
      (by decide) (by decide) decode116 decode120 H17 dst17 cnt17 input17 _ ?_
    intro m18 s18 H18 dst18 cnt18 input18
    refine wordStep he ha 13 124 (by decide) (by decide) (by decide) 104 rfl
      (by decide) (by decide) decode124 decode128 H18 dst18 cnt18 input18 _ ?_
    intro m19 s19 H19 dst19 cnt19 input19
    refine wordStep he ha 14 132 (by decide) (by decide) (by decide) 112 rfl
      (by decide) (by decide) decode132 decode136 H19 dst19 cnt19 input19 _ ?_
    intro m20 s20 H20 dst20 cnt20 input20
    refine wordStep he ha 15 140 (by decide) (by decide) (by decide) 120 rfl
      (by decide) (by decide) decode140 decode144 H20 dst20 cnt20 input20 _ ?_
    intro m21 s21 H21 dst21 cnt21 input21
    refine putStep ha H21 (addi 13 13 1) (by decide) (by decide) (by decide)
      (decode148 m21 H21.board) rfl 13 (by decide) (s21.reg 13 + 1) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m21 s21 H21.agree H21.board 13 13 1
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m22 s22 H22 _ val22 keep22

    exact finish he ha H22 (val22.trans (by rw [cnt21];exact (BitVec.ofNat_add ..).symm))
      ((keep22 10 (by decide)).trans input21)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.SeenAddRoot
