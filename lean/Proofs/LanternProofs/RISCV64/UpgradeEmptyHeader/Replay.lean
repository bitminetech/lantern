import LanternProofs.RISCV64.UpgradeEmptyHeader.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.UpgradeEmptyHeader

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeEmptyHeader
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
def wr (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨true,addr p,8⟩],none⟩

def writes (base sp : Addr) (a : Args) : Nat → Nat → List Event
  | _, 0 => [⟨base+addr 288,sp,[],none⟩,⟨base+addr 290,sp,[],none⟩]
  | n, k+1 => ⟨base+addr (8+4*n),sp,[⟨true,addr (dst a+n*8),8⟩],none⟩ :: writes base sp a (n+1) k

def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 4 :: writes e.base (e.cpu.reg 2) a 0 70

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 14 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 15 := by decide

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  copied : Copied m a n s.mem
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 14 → r ≠ 10 → r ≠ 15 → s.reg r = e.cpu.reg r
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
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 14 ∨ r = 15 ∨ r = 10)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e m a n (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.copied,?_,ag,bd⟩
  intro k x y z w t
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z w t)

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {n i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a n i u s)
    (ins : instruction) (room : i+4 ≤ 292) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 14 ∨ rd = 15 ∨ rd = 10)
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


private def src (j : Nat) : Reg := if j = 0 ∨ j = 56 then 5 else 6

private theorem wordStep {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (hn : n < 70) (hi : i+4 ≤ 292) (al : i%2 = 0)
    (imm : BitVec 12) (ext : imm.signExtend 64 = addr (n*8))
    (wide : isRVC (half i) = false)
    (dec : ∀ u, ScalarBoard u → Dec32 u i (publish (src n) 10 imm))
    {v : SailMachine} {b : CPU} (B : Ready e m a n i v b)
    (dest : b.reg 10 = addr (dst a)) (size : b.reg 5 = addr 560) (zero : b.reg 6 = addr 0)
    (log : List Event)
    (next : ∀ w c, Ready e m a (n+1) (i+4) w c → c.reg 10 = addr (dst a) →
      c.reg 5 = addr 560 → c.reg 6 = addr 0 → Runs e m a w c log) :
    Runs e m a v b (wr e i (dst a+n*8)::log) := by
  let value := addr (field n)
  have val : b.reg (src n) = value := by
    unfold src value field
    split
    · exact size
    · exact zero
  have limit : n*8+8 ≤ 560 := by omega
  have ptr : b.reg 10 + imm.signExtend 64 = addr (dst a+n*8) := by
    rw [dest,ext,← BitVec.ofNat_add]
  have win : RAMWindow (b.reg 10 + imm.signExtend 64) 8 := by
    rw [dest,ext]
    exact ha.2.2.offset limit
  have fit := he.wordFits limit
  have hal : (b.reg 10 + imm.signExtend 64).toNat % 8 = 0 := by
    have : dst a % 8 = 0 := he.dstAligned
    change Fits (dst a+n*8) 8 at fit
    unfold Fits at fit
    rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : dst a+n*8 < 2^64)]
    omega
  obtain ⟨w,rt,bw,aw,sys⟩ := NodeForkLimit.retire_store_8 v b B.agree B.board 4 (src n) 10 imm win hal
  have step := step32 B.agree B.board (B.code ha) i al hi B.pc
    (publish (src n) 10 imm) wide (dec v B.board) rt
  let post := store64Mem b.mem (addr (dst a+n*8)) value
  let c := { cpuAdvance b 4 with mem := post }
  have cpu : cpuStep b (publish (src n) 10 imm) = c := by
    change { cpuAdvance b 4 with mem := store64Mem b.mem (b.reg 10 + imm.signExtend 64) (b.reg (src n)) } = _
    rw [ptr,val]
  change StateAgrees e.canRead w (cpuStep b (publish (src n) 10 imm)) at aw
  rw [cpu] at aw
  have C : Ready e m a (n+1) (i+4) w c := by
    refine ⟨advanceAt (s := b) B.pc 4,?_,B.saved,aw,bw⟩
    exact B.copied.next (m'' := post) he hn
      ⟨field_lt n,(u64At_store64Mem b.mem _ value fit).trans
        (Nat.mod_eq_of_lt (field_lt n))⟩ (store64Mem_outside b.mem _ _ fit)
  have obs : (⟨b.pc,b.reg 2,accesses b (publish (src n) 10 imm),none⟩ : Event) = wr e i (dst a+n*8) :=
    Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  obtain ⟨f,wk,abi,sys',rest⟩ := next w c C dest size zero
  exact ⟨f,toNext (e := e) step aw cpu rfl obs wk,abi,sys.trans sys',rest⟩

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 70 288 m1 s1) :
    Runs e m a m1 s1 [quiet e 288,quiet e 290] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have ok := init.copied.finish
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 14 ∧ r ≠ 15) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.1 hr.2.2.2.2

  have spL := init.sp
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 288 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decodeStatus m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 290 := advanceAt (s := s1) (i := 288) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 14 ∧ r ≠ 15) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 290 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 288 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 290 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 290] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step1 ag2 cpu1 rfl obs1 last
  refine ⟨final,tail,⟨?_,?_⟩,sys1.trans sys2,?_⟩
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
  have input : s0.reg 10 = addr (dst a) := h.argRegs 0 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory

  have H0 : Ready e m a 0 0 m0 s0 :=
    ⟨pc0,initial a h.memory,fun _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by
    refine putStep ha H0 (addi 5 0 560) (by decide) (by decide) (by decide)
      (decode0 m0 bd0) rfl 5 (by decide) (addr 560) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m0 s0 ag0 bd0 5 0 560
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m1 s1 H1 _ size keep1
    refine putStep ha H1 (addi 6 0 0) (by decide) (by decide) (by decide)
      (decode4 m1 H1.board) rfl 6 (by decide) (addr 0) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi m1 s1 H1.agree H1.board 6 0 0
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro m2 s2 H2 _ zero keep2
    have dest := (keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans input)
    have fixed := (keep2 5 (by decide)).trans size
    change Runs e m a m2 s2 (writes e.base (e.cpu.reg 2) a 0 70)
    refine wordStep he ha 0 8 (by decide) (by decide) (by decide) 0 rfl
      (by decide) decode8 H2 dest fixed zero _ ?_
    intro m3 s3 H3 dest fixed zero
    refine wordStep he ha 1 12 (by decide) (by decide) (by decide) 8 rfl
      (by decide) decode12 H3 dest fixed zero _ ?_
    intro m4 s4 H4 dest fixed zero
    refine wordStep he ha 2 16 (by decide) (by decide) (by decide) 16 rfl
      (by decide) decode16 H4 dest fixed zero _ ?_
    intro m5 s5 H5 dest fixed zero
    refine wordStep he ha 3 20 (by decide) (by decide) (by decide) 24 rfl
      (by decide) decode20 H5 dest fixed zero _ ?_
    intro m6 s6 H6 dest fixed zero
    refine wordStep he ha 4 24 (by decide) (by decide) (by decide) 32 rfl
      (by decide) decode24 H6 dest fixed zero _ ?_
    intro m7 s7 H7 dest fixed zero
    refine wordStep he ha 5 28 (by decide) (by decide) (by decide) 40 rfl
      (by decide) decode28 H7 dest fixed zero _ ?_
    intro m8 s8 H8 dest fixed zero
    refine wordStep he ha 6 32 (by decide) (by decide) (by decide) 48 rfl
      (by decide) decode32 H8 dest fixed zero _ ?_
    intro m9 s9 H9 dest fixed zero
    refine wordStep he ha 7 36 (by decide) (by decide) (by decide) 56 rfl
      (by decide) decode36 H9 dest fixed zero _ ?_
    intro m10 s10 H10 dest fixed zero
    refine wordStep he ha 8 40 (by decide) (by decide) (by decide) 64 rfl
      (by decide) decode40 H10 dest fixed zero _ ?_
    intro m11 s11 H11 dest fixed zero
    refine wordStep he ha 9 44 (by decide) (by decide) (by decide) 72 rfl
      (by decide) decode44 H11 dest fixed zero _ ?_
    intro m12 s12 H12 dest fixed zero
    refine wordStep he ha 10 48 (by decide) (by decide) (by decide) 80 rfl
      (by decide) decode48 H12 dest fixed zero _ ?_
    intro m13 s13 H13 dest fixed zero
    refine wordStep he ha 11 52 (by decide) (by decide) (by decide) 88 rfl
      (by decide) decode52 H13 dest fixed zero _ ?_
    intro m14 s14 H14 dest fixed zero
    refine wordStep he ha 12 56 (by decide) (by decide) (by decide) 96 rfl
      (by decide) decode56 H14 dest fixed zero _ ?_
    intro m15 s15 H15 dest fixed zero
    refine wordStep he ha 13 60 (by decide) (by decide) (by decide) 104 rfl
      (by decide) decode60 H15 dest fixed zero _ ?_
    intro m16 s16 H16 dest fixed zero
    refine wordStep he ha 14 64 (by decide) (by decide) (by decide) 112 rfl
      (by decide) decode64 H16 dest fixed zero _ ?_
    intro m17 s17 H17 dest fixed zero
    refine wordStep he ha 15 68 (by decide) (by decide) (by decide) 120 rfl
      (by decide) decode68 H17 dest fixed zero _ ?_
    intro m18 s18 H18 dest fixed zero
    refine wordStep he ha 16 72 (by decide) (by decide) (by decide) 128 rfl
      (by decide) decode72 H18 dest fixed zero _ ?_
    intro m19 s19 H19 dest fixed zero
    refine wordStep he ha 17 76 (by decide) (by decide) (by decide) 136 rfl
      (by decide) decode76 H19 dest fixed zero _ ?_
    intro m20 s20 H20 dest fixed zero
    refine wordStep he ha 18 80 (by decide) (by decide) (by decide) 144 rfl
      (by decide) decode80 H20 dest fixed zero _ ?_
    intro m21 s21 H21 dest fixed zero
    refine wordStep he ha 19 84 (by decide) (by decide) (by decide) 152 rfl
      (by decide) decode84 H21 dest fixed zero _ ?_
    intro m22 s22 H22 dest fixed zero
    refine wordStep he ha 20 88 (by decide) (by decide) (by decide) 160 rfl
      (by decide) decode88 H22 dest fixed zero _ ?_
    intro m23 s23 H23 dest fixed zero
    refine wordStep he ha 21 92 (by decide) (by decide) (by decide) 168 rfl
      (by decide) decode92 H23 dest fixed zero _ ?_
    intro m24 s24 H24 dest fixed zero
    refine wordStep he ha 22 96 (by decide) (by decide) (by decide) 176 rfl
      (by decide) decode96 H24 dest fixed zero _ ?_
    intro m25 s25 H25 dest fixed zero
    refine wordStep he ha 23 100 (by decide) (by decide) (by decide) 184 rfl
      (by decide) decode100 H25 dest fixed zero _ ?_
    intro m26 s26 H26 dest fixed zero
    refine wordStep he ha 24 104 (by decide) (by decide) (by decide) 192 rfl
      (by decide) decode104 H26 dest fixed zero _ ?_
    intro m27 s27 H27 dest fixed zero
    refine wordStep he ha 25 108 (by decide) (by decide) (by decide) 200 rfl
      (by decide) decode108 H27 dest fixed zero _ ?_
    intro m28 s28 H28 dest fixed zero
    refine wordStep he ha 26 112 (by decide) (by decide) (by decide) 208 rfl
      (by decide) decode112 H28 dest fixed zero _ ?_
    intro m29 s29 H29 dest fixed zero
    refine wordStep he ha 27 116 (by decide) (by decide) (by decide) 216 rfl
      (by decide) decode116 H29 dest fixed zero _ ?_
    intro m30 s30 H30 dest fixed zero
    refine wordStep he ha 28 120 (by decide) (by decide) (by decide) 224 rfl
      (by decide) decode120 H30 dest fixed zero _ ?_
    intro m31 s31 H31 dest fixed zero
    refine wordStep he ha 29 124 (by decide) (by decide) (by decide) 232 rfl
      (by decide) decode124 H31 dest fixed zero _ ?_
    intro m32 s32 H32 dest fixed zero
    refine wordStep he ha 30 128 (by decide) (by decide) (by decide) 240 rfl
      (by decide) decode128 H32 dest fixed zero _ ?_
    intro m33 s33 H33 dest fixed zero
    refine wordStep he ha 31 132 (by decide) (by decide) (by decide) 248 rfl
      (by decide) decode132 H33 dest fixed zero _ ?_
    intro m34 s34 H34 dest fixed zero
    refine wordStep he ha 32 136 (by decide) (by decide) (by decide) 256 rfl
      (by decide) decode136 H34 dest fixed zero _ ?_
    intro m35 s35 H35 dest fixed zero
    refine wordStep he ha 33 140 (by decide) (by decide) (by decide) 264 rfl
      (by decide) decode140 H35 dest fixed zero _ ?_
    intro m36 s36 H36 dest fixed zero
    refine wordStep he ha 34 144 (by decide) (by decide) (by decide) 272 rfl
      (by decide) decode144 H36 dest fixed zero _ ?_
    intro m37 s37 H37 dest fixed zero
    refine wordStep he ha 35 148 (by decide) (by decide) (by decide) 280 rfl
      (by decide) decode148 H37 dest fixed zero _ ?_
    intro m38 s38 H38 dest fixed zero
    refine wordStep he ha 36 152 (by decide) (by decide) (by decide) 288 rfl
      (by decide) decode152 H38 dest fixed zero _ ?_
    intro m39 s39 H39 dest fixed zero
    refine wordStep he ha 37 156 (by decide) (by decide) (by decide) 296 rfl
      (by decide) decode156 H39 dest fixed zero _ ?_
    intro m40 s40 H40 dest fixed zero
    refine wordStep he ha 38 160 (by decide) (by decide) (by decide) 304 rfl
      (by decide) decode160 H40 dest fixed zero _ ?_
    intro m41 s41 H41 dest fixed zero
    refine wordStep he ha 39 164 (by decide) (by decide) (by decide) 312 rfl
      (by decide) decode164 H41 dest fixed zero _ ?_
    intro m42 s42 H42 dest fixed zero
    refine wordStep he ha 40 168 (by decide) (by decide) (by decide) 320 rfl
      (by decide) decode168 H42 dest fixed zero _ ?_
    intro m43 s43 H43 dest fixed zero
    refine wordStep he ha 41 172 (by decide) (by decide) (by decide) 328 rfl
      (by decide) decode172 H43 dest fixed zero _ ?_
    intro m44 s44 H44 dest fixed zero
    refine wordStep he ha 42 176 (by decide) (by decide) (by decide) 336 rfl
      (by decide) decode176 H44 dest fixed zero _ ?_
    intro m45 s45 H45 dest fixed zero
    refine wordStep he ha 43 180 (by decide) (by decide) (by decide) 344 rfl
      (by decide) decode180 H45 dest fixed zero _ ?_
    intro m46 s46 H46 dest fixed zero
    refine wordStep he ha 44 184 (by decide) (by decide) (by decide) 352 rfl
      (by decide) decode184 H46 dest fixed zero _ ?_
    intro m47 s47 H47 dest fixed zero
    refine wordStep he ha 45 188 (by decide) (by decide) (by decide) 360 rfl
      (by decide) decode188 H47 dest fixed zero _ ?_
    intro m48 s48 H48 dest fixed zero
    refine wordStep he ha 46 192 (by decide) (by decide) (by decide) 368 rfl
      (by decide) decode192 H48 dest fixed zero _ ?_
    intro m49 s49 H49 dest fixed zero
    refine wordStep he ha 47 196 (by decide) (by decide) (by decide) 376 rfl
      (by decide) decode196 H49 dest fixed zero _ ?_
    intro m50 s50 H50 dest fixed zero
    refine wordStep he ha 48 200 (by decide) (by decide) (by decide) 384 rfl
      (by decide) decode200 H50 dest fixed zero _ ?_
    intro m51 s51 H51 dest fixed zero
    refine wordStep he ha 49 204 (by decide) (by decide) (by decide) 392 rfl
      (by decide) decode204 H51 dest fixed zero _ ?_
    intro m52 s52 H52 dest fixed zero
    refine wordStep he ha 50 208 (by decide) (by decide) (by decide) 400 rfl
      (by decide) decode208 H52 dest fixed zero _ ?_
    intro m53 s53 H53 dest fixed zero
    refine wordStep he ha 51 212 (by decide) (by decide) (by decide) 408 rfl
      (by decide) decode212 H53 dest fixed zero _ ?_
    intro m54 s54 H54 dest fixed zero
    refine wordStep he ha 52 216 (by decide) (by decide) (by decide) 416 rfl
      (by decide) decode216 H54 dest fixed zero _ ?_
    intro m55 s55 H55 dest fixed zero
    refine wordStep he ha 53 220 (by decide) (by decide) (by decide) 424 rfl
      (by decide) decode220 H55 dest fixed zero _ ?_
    intro m56 s56 H56 dest fixed zero
    refine wordStep he ha 54 224 (by decide) (by decide) (by decide) 432 rfl
      (by decide) decode224 H56 dest fixed zero _ ?_
    intro m57 s57 H57 dest fixed zero
    refine wordStep he ha 55 228 (by decide) (by decide) (by decide) 440 rfl
      (by decide) decode228 H57 dest fixed zero _ ?_
    intro m58 s58 H58 dest fixed zero
    refine wordStep he ha 56 232 (by decide) (by decide) (by decide) 448 rfl
      (by decide) decode232 H58 dest fixed zero _ ?_
    intro m59 s59 H59 dest fixed zero
    refine wordStep he ha 57 236 (by decide) (by decide) (by decide) 456 rfl
      (by decide) decode236 H59 dest fixed zero _ ?_
    intro m60 s60 H60 dest fixed zero
    refine wordStep he ha 58 240 (by decide) (by decide) (by decide) 464 rfl
      (by decide) decode240 H60 dest fixed zero _ ?_
    intro m61 s61 H61 dest fixed zero
    refine wordStep he ha 59 244 (by decide) (by decide) (by decide) 472 rfl
      (by decide) decode244 H61 dest fixed zero _ ?_
    intro m62 s62 H62 dest fixed zero
    refine wordStep he ha 60 248 (by decide) (by decide) (by decide) 480 rfl
      (by decide) decode248 H62 dest fixed zero _ ?_
    intro m63 s63 H63 dest fixed zero
    refine wordStep he ha 61 252 (by decide) (by decide) (by decide) 488 rfl
      (by decide) decode252 H63 dest fixed zero _ ?_
    intro m64 s64 H64 dest fixed zero
    refine wordStep he ha 62 256 (by decide) (by decide) (by decide) 496 rfl
      (by decide) decode256 H64 dest fixed zero _ ?_
    intro m65 s65 H65 dest fixed zero
    refine wordStep he ha 63 260 (by decide) (by decide) (by decide) 504 rfl
      (by decide) decode260 H65 dest fixed zero _ ?_
    intro m66 s66 H66 dest fixed zero
    refine wordStep he ha 64 264 (by decide) (by decide) (by decide) 512 rfl
      (by decide) decode264 H66 dest fixed zero _ ?_
    intro m67 s67 H67 dest fixed zero
    refine wordStep he ha 65 268 (by decide) (by decide) (by decide) 520 rfl
      (by decide) decode268 H67 dest fixed zero _ ?_
    intro m68 s68 H68 dest fixed zero
    refine wordStep he ha 66 272 (by decide) (by decide) (by decide) 528 rfl
      (by decide) decode272 H68 dest fixed zero _ ?_
    intro m69 s69 H69 dest fixed zero
    refine wordStep he ha 67 276 (by decide) (by decide) (by decide) 536 rfl
      (by decide) decode276 H69 dest fixed zero _ ?_
    intro m70 s70 H70 dest fixed zero
    refine wordStep he ha 68 280 (by decide) (by decide) (by decide) 544 rfl
      (by decide) decode280 H70 dest fixed zero _ ?_
    intro m71 s71 H71 dest fixed zero
    refine wordStep he ha 69 284 (by decide) (by decide) (by decide) 552 rfl
      (by decide) decode284 H71 dest fixed zero _ ?_
    intro m72 s72 H72 dest fixed zero
    exact finish ha H72
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.UpgradeEmptyHeader
