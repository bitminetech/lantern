import LanternProofs.ProduceChoiceWords
import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_produce_choice.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_produce_choice

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceChoice
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad)
open lantern_store_size (alu)
open Lantern.Proofs.ProduceChoice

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

private def stable (r : Reg) := r ∉ ([10, 5, 6, 7, 12, 13, 14, 15, 16, 28, 29, 30, 31] : List Reg)
private instance (r : Reg) : Decidable (stable r) := by unfold stable;infer_instance

private theorem avoid : ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
    stable (BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val]) := by decide

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = pcAt e i
  frame : ∀ p, ¬Writable a p → s.mem p = m p
  saved : ∀ r, stable r → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e m a i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide)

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
    (r : Reg) (v : Addr) (ok : ¬stable r ∧ r ≠ 0)
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e m a (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.frame,?_,ag,bd⟩
  intro k hk
  exact (putOther s 4 r k v (by intro eq;subst k;exact ok.1 hk)).trans (h.saved k hk)

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 444) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : ¬stable rd ∧ rd ≠ 0)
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
  have ready : Ready e m a (i+4) w t := h.update rd v dst ag bd
  have hn : rd ≠ 0 := dst.2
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 444) (align : i%2 = 0)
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

private theorem progress {m mem mem' : Lantern.Reference.Memory} {a : Args} {n : Nat}
    (h : Filled m a n mem) (he : Entry m a) (hn : n < 1)
    (eq : mem' = store64Mem mem (addr (cell a n)) (addr (value m a n))) :
    Filled m a (n+1) mem' := by
  subst mem'
  exact h.next he hn
    ⟨valueLt m a n,(u64At_store64Mem mem _ _ (he.wordFit hn)).trans (Nat.mod_eq_of_lt (valueLt m a n))⟩
    (store64Mem_outside mem _ _ (he.wordFit hn))

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 436 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 436,quiet e 440] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 4) 10 0
  have keep (r : Reg) (hr : stable r) : s1.reg r = e.cpu.reg r :=
    init.saved r hr
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 0
  have step1 := step32 ag1 bd1 updated 436 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode436 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 440 := advanceAt (s := s1) (i := 436) pc1 4
  have saved (r : Reg) (hr : stable r) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 (by intro h;subst r;exact (by decide : ¬stable 10) hr)).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 440 (by decide) (by decide) pc2
    wideRet (by decide) (decode440 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 436 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 440 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 440] := by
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
  [quiet e 0, quiet e 4, rd e 8 (a.view+24), quiet e 12,
   quiet e 16, quiet e 20, quiet e 24, quiet e 28,
   quiet e 32, quiet e 36, quiet e 40, quiet e 44,
   quiet e 48, quiet e 52, quiet e 56, quiet e 60,
   quiet e 64, quiet e 68, rd e 72 (a.view+16), quiet e 76,
   quiet e 80, quiet e 84, quiet e 88, quiet e 92,
   quiet e 96, quiet e 100, quiet e 104, quiet e 108,
   quiet e 112, quiet e 116, quiet e 120, quiet e 124,
   quiet e 128, quiet e 132, rd e 136 (a.view+8), quiet e 140,
   quiet e 144, quiet e 148, quiet e 152, quiet e 156,
   quiet e 160, quiet e 164, quiet e 168, quiet e 172,
   quiet e 176, quiet e 180, quiet e 184, quiet e 188,
   quiet e 192, quiet e 196, rd e 200 (a.view+0), quiet e 204,
   quiet e 208, quiet e 212, quiet e 216, quiet e 220,
   quiet e 224, quiet e 228, quiet e 232, quiet e 236,
   quiet e 240, quiet e 244, quiet e 248, quiet e 252,
   quiet e 256, quiet e 260, rd e 264 (a.view+64), quiet e 268,
   quiet e 272, quiet e 276, quiet e 280, quiet e 284,
   quiet e 288, quiet e 292, quiet e 296, quiet e 300,
   quiet e 304, quiet e 308, quiet e 312, quiet e 316,
   quiet e 320, quiet e 324, quiet e 328, quiet e 332,
   quiet e 336, quiet e 340, quiet e 344, rd e 348 (a.view+32),
   quiet e 352, quiet e 356, quiet e 360, rd e 364 (a.view+40),
   quiet e 368, quiet e 372, quiet e 376, quiet e 380,
   quiet e 384, rd e 388 (a.view+48), quiet e 392, quiet e 396,
   quiet e 400, quiet e 404, quiet e 408, rd e 412 (a.view+56),
   quiet e 416, quiet e 420, quiet e 424, quiet e 428,
   wr e 432 a.out, quiet e 436, quiet e 440]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q




private theorem aluStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 444) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : ¬stable rd ∧ rd ≠ 0)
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

private theorem lowMul (x y : Addr) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low = x*y := by
  rw [mult_signed_low]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_mod]

private theorem divide100 (x : Addr) :
    (if (100 : Addr) = 0#64 then (-1 : Addr) else addr (x.toNat / (100 : Addr).toNat)) = halfQ x := by
  rw [ite_eq_right (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [halfQNat,BitVec.toNat_ofNat,show (100 : Addr).toNat = 100 by rfl,Nat.mod_eq_of_lt (by omega)]

private abbrev bidRest0 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 0) (remainder (word m a 8) (remainder (word m a 16) (remainder (word m a 24) 0))))
private abbrev bidRest1 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 8) (remainder (word m a 16) (remainder (word m a 24) 0)))
private abbrev bidRest2 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 16) (remainder (word m a 24) 0))
private abbrev bidRest3 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 24) 0)
private abbrev bidDigit0 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 0) (bidRest1 m a))
private abbrev bidDigit1 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 8) (bidRest2 m a))
private abbrev bidDigit2 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 16) (bidRest3 m a))
private abbrev bidDigit3 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 24) 0)
private abbrev bidCarry0 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit0 m a) (word m a 64) 0)
private abbrev bidCarry1 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit1 m a) (word m a 64) (bidCarry0 m a))
private abbrev bidCarry2 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit2 m a) (word m a 64) (bidCarry1 m a))
private abbrev bidCarry3 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit3 m a) (word m a 64) (bidCarry2 m a))
private abbrev bidLimb0 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit0 m a) (word m a 64) 0)
private abbrev bidLimb1 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit1 m a) (word m a 64) (bidCarry0 m a))
private abbrev bidLimb2 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit2 m a) (word m a 64) (bidCarry1 m a))
private abbrev bidLimb3 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit3 m a) (word m a 64) (bidCarry2 m a))
private abbrev bidThreshold0 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb0 m a))
private abbrev bidThreshold1 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb1 m a))
private abbrev bidThreshold2 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb2 m a))
private abbrev bidThreshold3 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb3 m a))
private abbrev bidBorrow0 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 32) (bidThreshold0 m a) false)
private abbrev bidBorrow1 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 40) (bidThreshold1 m a) (bidBorrow0 m a))
private abbrev bidBorrow2 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 48) (bidThreshold2 m a) (bidBorrow1 m a))
private abbrev bidBorrow3 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 56) (bidThreshold3 m a) (bidBorrow2 m a))

private theorem part96 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m96 : SailMachine} {s96 : CPU}
    (H96 : Ready e m a 384 m96 s96) (mem96 : s96.mem = m)
    (R96_7 : s96.reg 7 = (bidLimb2 m a))
    (R96_10 : s96.reg 10 = addr a.view)
    (R96_14 : s96.reg 14 = (flag (bidBorrow1 m a)))
    (R96_28 : s96.reg 28 = (bidLimb3 m a))
    (R96_30 : s96.reg 30 = (0 - ltWord 0 (bidCarry3 m a)))
    : Runs e m a m96 s96
      ([quiet e 384, rd e 388 (a.view+48), quiet e 392, quiet e 396,
   quiet e 400, quiet e 404, quiet e 408, rd e 412 (a.view+56),
   quiet e 416, quiet e 420, quiet e 424, quiet e 428,
   wr e 432 a.out, quiet e 436, quiet e 440]) := by
    have win (off : Nat) (bound : off+8 ≤ 72) : RAMWindow (addr (a.view+off)) 8 := by
      rw [show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset bound
    refine aluStep ha H96 (alu 7 7 30 .OR) (by decide) (by decide) (by decide)
      (decode384 _ H96.board) rfl 7 (by decide) ((bidThreshold2 m a))
      (retireOR _ s96 H96.agree H96.board 7 7 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s96 4) 7 (s96.reg 7 ||| s96.reg 30) = _
      apply congrArg (cpuPut (cpuAdvance s96 4) 7)
      rw [R96_7,R96_30]
      exact maskEq ..
    intro m97 s97 H97 M97 R97_7 keep97
    have mem97 := M97.trans mem96
    have R97_10 := (keep97 10 (by decide)).trans R96_10
    have R97_14 := (keep97 14 (by decide)).trans R96_14
    have R97_28 := (keep97 28 (by decide)).trans R96_28
    have R97_30 := (keep97 30 (by decide)).trans R96_30
    refine putStep ha H97 (readAt 12 10 48) (by decide) (by decide) (by decide)
      (decode388 _ H97.board) rfl 12 (by decide) _ _
      (loadField ha H97 12 10 48 (a.view+48) (by rw [R97_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 6 < 9)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+48)) (by rw [mem97])) _ ?_
    intro m98 s98 H98 M98 R98_12 keep98
    have mem98 := M98.trans mem97
    have R98_7 := (keep98 7 (by decide)).trans R97_7
    have R98_10 := (keep98 10 (by decide)).trans R97_10
    have R98_14 := (keep98 14 (by decide)).trans R97_14
    have R98_28 := (keep98 28 (by decide)).trans R97_28
    have R98_30 := (keep98 30 (by decide)).trans R97_30
    refine aluStep ha H98 (alu 13 12 7 .SLTU) (by decide) (by decide) (by decide)
      (decode392 _ H98.board) rfl 13 (by decide) ((ltWord (word m a 48) (bidThreshold2 m a)))
      (retireSLTU _ s98 H98.agree H98.board 13 12 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s98 4) 13 (if (s98.reg 12).toNat < (s98.reg 7).toNat then 1 else 0) = _
      apply congrArg (cpuPut (cpuAdvance s98 4) 13)
      rw [R98_7,R98_12] <;> rfl
    intro m99 s99 H99 M99 R99_13 keep99
    have mem99 := M99.trans mem98
    have R99_7 := (keep99 7 (by decide)).trans R98_7
    have R99_10 := (keep99 10 (by decide)).trans R98_10
    have R99_12 := (keep99 12 (by decide)).trans R98_12
    have R99_14 := (keep99 14 (by decide)).trans R98_14
    have R99_28 := (keep99 28 (by decide)).trans R98_28
    have R99_30 := (keep99 30 (by decide)).trans R98_30
    refine aluStep ha H99 (alu 12 12 7 .SUB) (by decide) (by decide) (by decide)
      (decode396 _ H99.board) rfl 12 (by decide) (((word m a 48) - (bidThreshold2 m a)))
      (retireSUB _ s99 H99.agree H99.board 12 12 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s99 4) 12 (s99.reg 12 - s99.reg 7) = _
      apply congrArg (cpuPut (cpuAdvance s99 4) 12)
      rw [R99_7,R99_12] <;> rfl
    intro m100 s100 H100 M100 R100_12 keep100
    have mem100 := M100.trans mem99
    have R100_10 := (keep100 10 (by decide)).trans R99_10
    have R100_13 := (keep100 13 (by decide)).trans R99_13
    have R100_14 := (keep100 14 (by decide)).trans R99_14
    have R100_28 := (keep100 28 (by decide)).trans R99_28
    have R100_30 := (keep100 30 (by decide)).trans R99_30
    refine aluStep ha H100 (alu 12 12 14 .SLTU) (by decide) (by decide) (by decide)
      (decode400 _ H100.board) rfl 12 (by decide) ((ltWord ((word m a 48) - (bidThreshold2 m a)) (flag (bidBorrow1 m a))))
      (retireSLTU _ s100 H100.agree H100.board 12 12 14) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s100 4) 12 (if (s100.reg 12).toNat < (s100.reg 14).toNat then 1 else 0) = _
      apply congrArg (cpuPut (cpuAdvance s100 4) 12)
      rw [R100_12,R100_14] <;> rfl
    intro m101 s101 H101 M101 R101_12 keep101
    have mem101 := M101.trans mem100
    have R101_10 := (keep101 10 (by decide)).trans R100_10
    have R101_13 := (keep101 13 (by decide)).trans R100_13
    have R101_28 := (keep101 28 (by decide)).trans R100_28
    have R101_30 := (keep101 30 (by decide)).trans R100_30
    refine aluStep ha H101 (alu 14 13 12 .OR) (by decide) (by decide) (by decide)
      (decode404 _ H101.board) rfl 14 (by decide) ((flag (bidBorrow2 m a)))
      (retireOR _ s101 H101.agree H101.board 14 13 12) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s101 4) 14 (s101.reg 13 ||| s101.reg 12) = _
      apply congrArg (cpuPut (cpuAdvance s101 4) 14)
      rw [R101_12,R101_13]
      exact rvBorrow ..
    intro m102 s102 H102 M102 R102_14 keep102
    have mem102 := M102.trans mem101
    have R102_10 := (keep102 10 (by decide)).trans R101_10
    have R102_28 := (keep102 28 (by decide)).trans R101_28
    have R102_30 := (keep102 30 (by decide)).trans R101_30
    refine aluStep ha H102 (alu 28 28 30 .OR) (by decide) (by decide) (by decide)
      (decode408 _ H102.board) rfl 28 (by decide) ((bidThreshold3 m a))
      (retireOR _ s102 H102.agree H102.board 28 28 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s102 4) 28 (s102.reg 28 ||| s102.reg 30) = _
      apply congrArg (cpuPut (cpuAdvance s102 4) 28)
      rw [R102_28,R102_30]
      exact maskEq ..
    intro m103 s103 H103 M103 R103_28 keep103
    have mem103 := M103.trans mem102
    have R103_10 := (keep103 10 (by decide)).trans R102_10
    have R103_14 := (keep103 14 (by decide)).trans R102_14
    refine putStep ha H103 (readAt 12 10 56) (by decide) (by decide) (by decide)
      (decode412 _ H103.board) rfl 12 (by decide) _ _
      (loadField ha H103 12 10 56 (a.view+56) (by rw [R103_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 7 < 9)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+56)) (by rw [mem103])) _ ?_
    intro m104 s104 H104 M104 R104_12 keep104
    have mem104 := M104.trans mem103
    have R104_14 := (keep104 14 (by decide)).trans R103_14
    have R104_28 := (keep104 28 (by decide)).trans R103_28
    refine aluStep ha H104 (alu 13 12 28 .SLTU) (by decide) (by decide) (by decide)
      (decode416 _ H104.board) rfl 13 (by decide) ((ltWord (word m a 56) (bidThreshold3 m a)))
      (retireSLTU _ s104 H104.agree H104.board 13 12 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s104 4) 13 (if (s104.reg 12).toNat < (s104.reg 28).toNat then 1 else 0) = _
      apply congrArg (cpuPut (cpuAdvance s104 4) 13)
      rw [R104_12,R104_28] <;> rfl
    intro m105 s105 H105 M105 R105_13 keep105
    have mem105 := M105.trans mem104
    have R105_12 := (keep105 12 (by decide)).trans R104_12
    have R105_14 := (keep105 14 (by decide)).trans R104_14
    have R105_28 := (keep105 28 (by decide)).trans R104_28
    refine aluStep ha H105 (alu 12 12 28 .SUB) (by decide) (by decide) (by decide)
      (decode420 _ H105.board) rfl 12 (by decide) (((word m a 56) - (bidThreshold3 m a)))
      (retireSUB _ s105 H105.agree H105.board 12 12 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s105 4) 12 (s105.reg 12 - s105.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s105 4) 12)
      rw [R105_12,R105_28] <;> rfl
    intro m106 s106 H106 M106 R106_12 keep106
    have mem106 := M106.trans mem105
    have R106_13 := (keep106 13 (by decide)).trans R105_13
    have R106_14 := (keep106 14 (by decide)).trans R105_14
    refine aluStep ha H106 (alu 12 12 14 .SLTU) (by decide) (by decide) (by decide)
      (decode424 _ H106.board) rfl 12 (by decide) ((ltWord ((word m a 56) - (bidThreshold3 m a)) (flag (bidBorrow2 m a))))
      (retireSLTU _ s106 H106.agree H106.board 12 12 14) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s106 4) 12 (if (s106.reg 12).toNat < (s106.reg 14).toNat then 1 else 0) = _
      apply congrArg (cpuPut (cpuAdvance s106 4) 12)
      rw [R106_12,R106_14] <;> rfl
    intro m107 s107 H107 M107 R107_12 keep107
    have mem107 := M107.trans mem106
    have R107_13 := (keep107 13 (by decide)).trans R106_13
    refine aluStep ha H107 (alu 14 13 12 .OR) (by decide) (by decide) (by decide)
      (decode428 _ H107.board) rfl 14 (by decide) ((flag (bidBorrow3 m a)))
      (retireOR _ s107 H107.agree H107.board 14 13 12) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s107 4) 14 (s107.reg 13 ||| s107.reg 12) = _
      apply congrArg (cpuPut (cpuAdvance s107 4) 14)
      rw [R107_12,R107_13]
      exact rvBorrow ..
    intro m108 s108 H108 M108 R108_14 keep108
    have mem108 := M108.trans mem107
    have out : e.cpu.reg 11 = addr a.out := ha.2.1.argRegs 1 (by simp [argsList])
    have stateEq : flag (bidBorrow3 m a) = addr (value m a 0) := congrArg addr (choice_eq m a)
    have ptr : s108.reg 11 = addr a.out :=
      (H108.saved 11 (by decide)).trans out
    have dst (off : Nat) (bound : off+8 ≤ 8) : RAMWindow (addr (a.out+off)) 8 := by
      rw [show addr (a.out+off) = addr a.out + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.2.offset bound
    refine storeStep ha H108 14 11 0 (by decide) (by decide) (by decide) (decode432 _ H108.board)
      a.out (by rw [ptr];exact BitVec.add_zero _) (he.wordFit (by decide : 0 < 1)) he.outAligned
      (dst 0 (by decide)) (fun _ hp => offsetWrite (by decide : 0 < 1) hp) _ (R108_14.trans stateEq) _ ?_
    intro m109 s109 H109 M109 keep109
    have f109 := progress (show Filled m a 0 s108.mem by rw [mem108];exact empty ..) he (by decide) M109
    exact finish0 ha H109 (f109.finish he)

private theorem part84 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m84 : SailMachine} {s84 : CPU}
    (H84 : Ready e m a 336 m84 s84) (mem84 : s84.mem = m)
    (R84_5 : s84.reg 5 = (bidLimb0 m a))
    (R84_6 : s84.reg 6 = (bidLimb1 m a))
    (R84_7 : s84.reg 7 = (bidLimb2 m a))
    (R84_10 : s84.reg 10 = addr a.view)
    (R84_28 : s84.reg 28 = (bidLimb3 m a))
    (R84_30 : s84.reg 30 = (bidCarry3 m a))
    : Runs e m a m84 s84
      ([quiet e 336, quiet e 340, quiet e 344, rd e 348 (a.view+32),
   quiet e 352, quiet e 356, quiet e 360, rd e 364 (a.view+40),
   quiet e 368, quiet e 372, quiet e 376, quiet e 380,
   quiet e 384, rd e 388 (a.view+48), quiet e 392, quiet e 396,
   quiet e 400, quiet e 404, quiet e 408, rd e 412 (a.view+56),
   quiet e 416, quiet e 420, quiet e 424, quiet e 428,
   wr e 432 a.out, quiet e 436, quiet e 440]) := by
    have win (off : Nat) (bound : off+8 ≤ 72) : RAMWindow (addr (a.view+off)) 8 := by
      rw [show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset bound
    refine aluStep ha H84 (alu 30 0 30 .SLTU) (by decide) (by decide) (by decide)
      (decode336 _ H84.board) rfl 30 (by decide) ((ltWord 0 (bidCarry3 m a)))
      (retireSLTU _ s84 H84.agree H84.board 30 0 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s84 4) 30 (if ((0 : Addr)).toNat < (s84.reg 30).toNat then 1 else 0) = _
      apply congrArg (cpuPut (cpuAdvance s84 4) 30)
      rw [R84_30] <;> rfl
    intro m85 s85 H85 M85 R85_30 keep85
    have mem85 := M85.trans mem84
    have R85_5 := (keep85 5 (by decide)).trans R84_5
    have R85_6 := (keep85 6 (by decide)).trans R84_6
    have R85_7 := (keep85 7 (by decide)).trans R84_7
    have R85_10 := (keep85 10 (by decide)).trans R84_10
    have R85_28 := (keep85 28 (by decide)).trans R84_28
    refine aluStep ha H85 (alu 30 0 30 .SUB) (by decide) (by decide) (by decide)
      (decode340 _ H85.board) rfl 30 (by decide) ((0 - ltWord 0 (bidCarry3 m a)))
      (retireSUB _ s85 H85.agree H85.board 30 0 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s85 4) 30 ((0 : Addr) - s85.reg 30) = _
      apply congrArg (cpuPut (cpuAdvance s85 4) 30)
      rw [R85_30] <;> rfl
    intro m86 s86 H86 M86 R86_30 keep86
    have mem86 := M86.trans mem85
    have R86_5 := (keep86 5 (by decide)).trans R85_5
    have R86_6 := (keep86 6 (by decide)).trans R85_6
    have R86_7 := (keep86 7 (by decide)).trans R85_7
    have R86_10 := (keep86 10 (by decide)).trans R85_10
    have R86_28 := (keep86 28 (by decide)).trans R85_28
    refine aluStep ha H86 (alu 5 5 30 .OR) (by decide) (by decide) (by decide)
      (decode344 _ H86.board) rfl 5 (by decide) ((bidThreshold0 m a))
      (retireOR _ s86 H86.agree H86.board 5 5 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s86 4) 5 (s86.reg 5 ||| s86.reg 30) = _
      apply congrArg (cpuPut (cpuAdvance s86 4) 5)
      rw [R86_5,R86_30]
      exact maskEq ..
    intro m87 s87 H87 M87 R87_5 keep87
    have mem87 := M87.trans mem86
    have R87_6 := (keep87 6 (by decide)).trans R86_6
    have R87_7 := (keep87 7 (by decide)).trans R86_7
    have R87_10 := (keep87 10 (by decide)).trans R86_10
    have R87_28 := (keep87 28 (by decide)).trans R86_28
    have R87_30 := (keep87 30 (by decide)).trans R86_30
    refine putStep ha H87 (readAt 12 10 32) (by decide) (by decide) (by decide)
      (decode348 _ H87.board) rfl 12 (by decide) _ _
      (loadField ha H87 12 10 32 (a.view+32) (by rw [R87_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 4 < 9)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+32)) (by rw [mem87])) _ ?_
    intro m88 s88 H88 M88 R88_12 keep88
    have mem88 := M88.trans mem87
    have R88_5 := (keep88 5 (by decide)).trans R87_5
    have R88_6 := (keep88 6 (by decide)).trans R87_6
    have R88_7 := (keep88 7 (by decide)).trans R87_7
    have R88_10 := (keep88 10 (by decide)).trans R87_10
    have R88_28 := (keep88 28 (by decide)).trans R87_28
    have R88_30 := (keep88 30 (by decide)).trans R87_30
    refine aluStep ha H88 (alu 13 12 5 .SLTU) (by decide) (by decide) (by decide)
      (decode352 _ H88.board) rfl 13 (by decide) ((flag (bidBorrow0 m a)))
      (retireSLTU _ s88 H88.agree H88.board 13 12 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s88 4) 13 (if (s88.reg 12).toNat < (s88.reg 5).toNat then 1 else 0) = _
      apply congrArg (cpuPut (cpuAdvance s88 4) 13)
      rw [R88_5,R88_12]
      exact rvFirst ..
    intro m89 s89 H89 M89 R89_13 keep89
    have mem89 := M89.trans mem88
    have R89_6 := (keep89 6 (by decide)).trans R88_6
    have R89_7 := (keep89 7 (by decide)).trans R88_7
    have R89_10 := (keep89 10 (by decide)).trans R88_10
    have R89_28 := (keep89 28 (by decide)).trans R88_28
    have R89_30 := (keep89 30 (by decide)).trans R88_30
    refine aluStep ha H89 (addi 14 13 0) (by decide) (by decide) (by decide)
      (decode356 _ H89.board) rfl 14 (by decide) ((flag (bidBorrow0 m a)))
      (retireAddi _ s89 H89.agree H89.board 14 13 0) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s89 4) 14 (s89.reg 13 + 0#64) = _
      apply congrArg (cpuPut (cpuAdvance s89 4) 14)
      rw [R89_13]
      rw [BitVec.add_zero]
    intro m90 s90 H90 M90 R90_14 keep90
    have mem90 := M90.trans mem89
    have R90_6 := (keep90 6 (by decide)).trans R89_6
    have R90_7 := (keep90 7 (by decide)).trans R89_7
    have R90_10 := (keep90 10 (by decide)).trans R89_10
    have R90_28 := (keep90 28 (by decide)).trans R89_28
    have R90_30 := (keep90 30 (by decide)).trans R89_30
    refine aluStep ha H90 (alu 6 6 30 .OR) (by decide) (by decide) (by decide)
      (decode360 _ H90.board) rfl 6 (by decide) ((bidThreshold1 m a))
      (retireOR _ s90 H90.agree H90.board 6 6 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s90 4) 6 (s90.reg 6 ||| s90.reg 30) = _
      apply congrArg (cpuPut (cpuAdvance s90 4) 6)
      rw [R90_6,R90_30]
      exact maskEq ..
    intro m91 s91 H91 M91 R91_6 keep91
    have mem91 := M91.trans mem90
    have R91_7 := (keep91 7 (by decide)).trans R90_7
    have R91_10 := (keep91 10 (by decide)).trans R90_10
    have R91_14 := (keep91 14 (by decide)).trans R90_14
    have R91_28 := (keep91 28 (by decide)).trans R90_28
    have R91_30 := (keep91 30 (by decide)).trans R90_30
    refine putStep ha H91 (readAt 12 10 40) (by decide) (by decide) (by decide)
      (decode364 _ H91.board) rfl 12 (by decide) _ _
      (loadField ha H91 12 10 40 (a.view+40) (by rw [R91_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 5 < 9)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+40)) (by rw [mem91])) _ ?_
    intro m92 s92 H92 M92 R92_12 keep92
    have mem92 := M92.trans mem91
    have R92_6 := (keep92 6 (by decide)).trans R91_6
    have R92_7 := (keep92 7 (by decide)).trans R91_7
    have R92_10 := (keep92 10 (by decide)).trans R91_10
    have R92_14 := (keep92 14 (by decide)).trans R91_14
    have R92_28 := (keep92 28 (by decide)).trans R91_28
    have R92_30 := (keep92 30 (by decide)).trans R91_30
    refine aluStep ha H92 (alu 13 12 6 .SLTU) (by decide) (by decide) (by decide)
      (decode368 _ H92.board) rfl 13 (by decide) ((ltWord (word m a 40) (bidThreshold1 m a)))
      (retireSLTU _ s92 H92.agree H92.board 13 12 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s92 4) 13 (if (s92.reg 12).toNat < (s92.reg 6).toNat then 1 else 0) = _
      apply congrArg (cpuPut (cpuAdvance s92 4) 13)
      rw [R92_6,R92_12] <;> rfl
    intro m93 s93 H93 M93 R93_13 keep93
    have mem93 := M93.trans mem92
    have R93_6 := (keep93 6 (by decide)).trans R92_6
    have R93_7 := (keep93 7 (by decide)).trans R92_7
    have R93_10 := (keep93 10 (by decide)).trans R92_10
    have R93_12 := (keep93 12 (by decide)).trans R92_12
    have R93_14 := (keep93 14 (by decide)).trans R92_14
    have R93_28 := (keep93 28 (by decide)).trans R92_28
    have R93_30 := (keep93 30 (by decide)).trans R92_30
    refine aluStep ha H93 (alu 12 12 6 .SUB) (by decide) (by decide) (by decide)
      (decode372 _ H93.board) rfl 12 (by decide) (((word m a 40) - (bidThreshold1 m a)))
      (retireSUB _ s93 H93.agree H93.board 12 12 6) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s93 4) 12 (s93.reg 12 - s93.reg 6) = _
      apply congrArg (cpuPut (cpuAdvance s93 4) 12)
      rw [R93_6,R93_12] <;> rfl
    intro m94 s94 H94 M94 R94_12 keep94
    have mem94 := M94.trans mem93
    have R94_7 := (keep94 7 (by decide)).trans R93_7
    have R94_10 := (keep94 10 (by decide)).trans R93_10
    have R94_13 := (keep94 13 (by decide)).trans R93_13
    have R94_14 := (keep94 14 (by decide)).trans R93_14
    have R94_28 := (keep94 28 (by decide)).trans R93_28
    have R94_30 := (keep94 30 (by decide)).trans R93_30
    refine aluStep ha H94 (alu 12 12 14 .SLTU) (by decide) (by decide) (by decide)
      (decode376 _ H94.board) rfl 12 (by decide) ((ltWord ((word m a 40) - (bidThreshold1 m a)) (flag (bidBorrow0 m a))))
      (retireSLTU _ s94 H94.agree H94.board 12 12 14) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s94 4) 12 (if (s94.reg 12).toNat < (s94.reg 14).toNat then 1 else 0) = _
      apply congrArg (cpuPut (cpuAdvance s94 4) 12)
      rw [R94_12,R94_14] <;> rfl
    intro m95 s95 H95 M95 R95_12 keep95
    have mem95 := M95.trans mem94
    have R95_7 := (keep95 7 (by decide)).trans R94_7
    have R95_10 := (keep95 10 (by decide)).trans R94_10
    have R95_13 := (keep95 13 (by decide)).trans R94_13
    have R95_28 := (keep95 28 (by decide)).trans R94_28
    have R95_30 := (keep95 30 (by decide)).trans R94_30
    refine aluStep ha H95 (alu 14 13 12 .OR) (by decide) (by decide) (by decide)
      (decode380 _ H95.board) rfl 14 (by decide) ((flag (bidBorrow1 m a)))
      (retireOR _ s95 H95.agree H95.board 14 13 12) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s95 4) 14 (s95.reg 13 ||| s95.reg 12) = _
      apply congrArg (cpuPut (cpuAdvance s95 4) 14)
      rw [R95_12,R95_13]
      exact rvBorrow ..
    intro m96 s96 H96 M96 R96_14 keep96
    have mem96 := M96.trans mem95
    have R96_7 := (keep96 7 (by decide)).trans R95_7
    have R96_10 := (keep96 10 (by decide)).trans R95_10
    have R96_28 := (keep96 28 (by decide)).trans R95_28
    have R96_30 := (keep96 30 (by decide)).trans R95_30
    exact part96 ha he H96 mem96 R96_7 R96_10 R96_14 R96_28 R96_30

private theorem part66 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m66 : SailMachine} {s66 : CPU}
    (H66 : Ready e m a 264 m66 s66) (mem66 : s66.mem = m)
    (R66_10 : s66.reg 10 = addr a.view)
    (R66_12 : s66.reg 12 = (bidDigit0 m a))
    (R66_13 : s66.reg 13 = (bidDigit1 m a))
    (R66_14 : s66.reg 14 = (bidDigit2 m a))
    (R66_15 : s66.reg 15 = (bidDigit3 m a))
    : Runs e m a m66 s66
      ([rd e 264 (a.view+64), quiet e 268, quiet e 272, quiet e 276,
   quiet e 280, quiet e 284, quiet e 288, quiet e 292,
   quiet e 296, quiet e 300, quiet e 304, quiet e 308,
   quiet e 312, quiet e 316, quiet e 320, quiet e 324,
   quiet e 328, quiet e 332, quiet e 336, quiet e 340,
   quiet e 344, rd e 348 (a.view+32), quiet e 352, quiet e 356,
   quiet e 360, rd e 364 (a.view+40), quiet e 368, quiet e 372,
   quiet e 376, quiet e 380, quiet e 384, rd e 388 (a.view+48),
   quiet e 392, quiet e 396, quiet e 400, quiet e 404,
   quiet e 408, rd e 412 (a.view+56), quiet e 416, quiet e 420,
   quiet e 424, quiet e 428, wr e 432 a.out, quiet e 436,
   quiet e 440]) := by
    have win (off : Nat) (bound : off+8 ≤ 72) : RAMWindow (addr (a.view+off)) 8 := by
      rw [show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset bound
    refine putStep ha H66 (readAt 16 10 64) (by decide) (by decide) (by decide)
      (decode264 _ H66.board) rfl 16 (by decide) _ _
      (loadField ha H66 16 10 64 (a.view+64) (by rw [R66_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 8 < 9)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+64)) (by rw [mem66])) _ ?_
    intro m67 s67 H67 M67 R67_16 keep67
    have mem67 := M67.trans mem66
    have R67_10 := (keep67 10 (by decide)).trans R66_10
    have R67_12 := (keep67 12 (by decide)).trans R66_12
    have R67_13 := (keep67 13 (by decide)).trans R66_13
    have R67_14 := (keep67 14 (by decide)).trans R66_14
    have R67_15 := (keep67 15 (by decide)).trans R66_15
    refine aluStep ha H67 (times 5 12 16 lowOp) (by decide) (by decide) (by decide)
      (decode268 _ H67.board) rfl 5 (by decide) ((bidLimb0 m a))
      (retireTimes _ s67 H67.agree H67.board 5 12 16 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s67 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed (s67.reg 12) (s67.reg 16) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s67 4) 5)
      rw [R67_12,R67_16]
      rw [lowMul,low0] <;> rfl
    intro m68 s68 H68 M68 R68_5 keep68
    have mem68 := M68.trans mem67
    have R68_10 := (keep68 10 (by decide)).trans R67_10
    have R68_12 := (keep68 12 (by decide)).trans R67_12
    have R68_13 := (keep68 13 (by decide)).trans R67_13
    have R68_14 := (keep68 14 (by decide)).trans R67_14
    have R68_15 := (keep68 15 (by decide)).trans R67_15
    have R68_16 := (keep68 16 (by decide)).trans R67_16
    refine aluStep ha H68 (times 30 12 16 topOp) (by decide) (by decide) (by decide)
      (decode272 _ H68.board) rfl 30 (by decide) ((bidCarry0 m a))
      (retireTimes _ s68 H68.agree H68.board 30 12 16 topOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s68 4) 30 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s68.reg 12) (s68.reg 16) .High) = _
      apply congrArg (cpuPut (cpuAdvance s68 4) 30)
      rw [R68_12,R68_16]
      rw [mult_unsigned_high];exact high0 ..
    intro m69 s69 H69 M69 R69_30 keep69
    have mem69 := M69.trans mem68
    have R69_5 := (keep69 5 (by decide)).trans R68_5
    have R69_10 := (keep69 10 (by decide)).trans R68_10
    have R69_13 := (keep69 13 (by decide)).trans R68_13
    have R69_14 := (keep69 14 (by decide)).trans R68_14
    have R69_15 := (keep69 15 (by decide)).trans R68_15
    have R69_16 := (keep69 16 (by decide)).trans R68_16
    refine aluStep ha H69 (times 6 13 16 lowOp) (by decide) (by decide) (by decide)
      (decode276 _ H69.board) rfl 6 (by decide) ((mulLo (bidDigit1 m a) (word m a 64)))
      (retireTimes _ s69 H69.agree H69.board 6 13 16 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s69 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s69.reg 13) (s69.reg 16) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s69 4) 6)
      rw [R69_13,R69_16]
      rw [lowMul] <;> rfl
    intro m70 s70 H70 M70 R70_6 keep70
    have mem70 := M70.trans mem69
    have R70_5 := (keep70 5 (by decide)).trans R69_5
    have R70_10 := (keep70 10 (by decide)).trans R69_10
    have R70_13 := (keep70 13 (by decide)).trans R69_13
    have R70_14 := (keep70 14 (by decide)).trans R69_14
    have R70_15 := (keep70 15 (by decide)).trans R69_15
    have R70_16 := (keep70 16 (by decide)).trans R69_16
    have R70_30 := (keep70 30 (by decide)).trans R69_30
    refine aluStep ha H70 (times 31 13 16 topOp) (by decide) (by decide) (by decide)
      (decode280 _ H70.board) rfl 31 (by decide) ((mulHi (bidDigit1 m a) (word m a 64)))
      (retireTimes _ s70 H70.agree H70.board 31 13 16 topOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s70 4) 31 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s70.reg 13) (s70.reg 16) .High) = _
      apply congrArg (cpuPut (cpuAdvance s70 4) 31)
      rw [R70_13,R70_16]
      rw [mult_unsigned_high] <;> rfl
    intro m71 s71 H71 M71 R71_31 keep71
    have mem71 := M71.trans mem70
    have R71_5 := (keep71 5 (by decide)).trans R70_5
    have R71_6 := (keep71 6 (by decide)).trans R70_6
    have R71_10 := (keep71 10 (by decide)).trans R70_10
    have R71_14 := (keep71 14 (by decide)).trans R70_14
    have R71_15 := (keep71 15 (by decide)).trans R70_15
    have R71_16 := (keep71 16 (by decide)).trans R70_16
    have R71_30 := (keep71 30 (by decide)).trans R70_30
    refine aluStep ha H71 (alu 6 6 30 .ADD) (by decide) (by decide) (by decide)
      (decode284 _ H71.board) rfl 6 (by decide) ((bidLimb1 m a))
      (retireAdd _ s71 H71.agree H71.board 6 6 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s71 4) 6 (s71.reg 6 + s71.reg 30) = _
      apply congrArg (cpuPut (cpuAdvance s71 4) 6)
      rw [R71_6,R71_30]
      exact lowEq ..
    intro m72 s72 H72 M72 R72_6 keep72
    have mem72 := M72.trans mem71
    have R72_5 := (keep72 5 (by decide)).trans R71_5
    have R72_10 := (keep72 10 (by decide)).trans R71_10
    have R72_14 := (keep72 14 (by decide)).trans R71_14
    have R72_15 := (keep72 15 (by decide)).trans R71_15
    have R72_16 := (keep72 16 (by decide)).trans R71_16
    have R72_30 := (keep72 30 (by decide)).trans R71_30
    have R72_31 := (keep72 31 (by decide)).trans R71_31
    refine aluStep ha H72 (alu 30 6 30 .SLTU) (by decide) (by decide) (by decide)
      (decode288 _ H72.board) rfl 30 (by decide) ((ltWord (bidLimb1 m a) (bidCarry0 m a)))
      (retireSLTU _ s72 H72.agree H72.board 30 6 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s72 4) 30 (if (s72.reg 6).toNat < (s72.reg 30).toNat then 1 else 0) = _
      apply congrArg (cpuPut (cpuAdvance s72 4) 30)
      rw [R72_6,R72_30] <;> rfl
    intro m73 s73 H73 M73 R73_30 keep73
    have mem73 := M73.trans mem72
    have R73_5 := (keep73 5 (by decide)).trans R72_5
    have R73_6 := (keep73 6 (by decide)).trans R72_6
    have R73_10 := (keep73 10 (by decide)).trans R72_10
    have R73_14 := (keep73 14 (by decide)).trans R72_14
    have R73_15 := (keep73 15 (by decide)).trans R72_15
    have R73_16 := (keep73 16 (by decide)).trans R72_16
    have R73_31 := (keep73 31 (by decide)).trans R72_31
    refine aluStep ha H73 (alu 30 31 30 .ADD) (by decide) (by decide) (by decide)
      (decode292 _ H73.board) rfl 30 (by decide) ((bidCarry1 m a))
      (retireAdd _ s73 H73.agree H73.board 30 31 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s73 4) 30 (s73.reg 31 + s73.reg 30) = _
      apply congrArg (cpuPut (cpuAdvance s73 4) 30)
      rw [R73_30,R73_31]
      exact rvCarry ..
    intro m74 s74 H74 M74 R74_30 keep74
    have mem74 := M74.trans mem73
    have R74_5 := (keep74 5 (by decide)).trans R73_5
    have R74_6 := (keep74 6 (by decide)).trans R73_6
    have R74_10 := (keep74 10 (by decide)).trans R73_10
    have R74_14 := (keep74 14 (by decide)).trans R73_14
    have R74_15 := (keep74 15 (by decide)).trans R73_15
    have R74_16 := (keep74 16 (by decide)).trans R73_16
    refine aluStep ha H74 (times 7 14 16 lowOp) (by decide) (by decide) (by decide)
      (decode296 _ H74.board) rfl 7 (by decide) ((mulLo (bidDigit2 m a) (word m a 64)))
      (retireTimes _ s74 H74.agree H74.board 7 14 16 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s74 4) 7 (mult_to_bits_half (l := 64) .Signed .Signed (s74.reg 14) (s74.reg 16) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s74 4) 7)
      rw [R74_14,R74_16]
      rw [lowMul] <;> rfl
    intro m75 s75 H75 M75 R75_7 keep75
    have mem75 := M75.trans mem74
    have R75_5 := (keep75 5 (by decide)).trans R74_5
    have R75_6 := (keep75 6 (by decide)).trans R74_6
    have R75_10 := (keep75 10 (by decide)).trans R74_10
    have R75_14 := (keep75 14 (by decide)).trans R74_14
    have R75_15 := (keep75 15 (by decide)).trans R74_15
    have R75_16 := (keep75 16 (by decide)).trans R74_16
    have R75_30 := (keep75 30 (by decide)).trans R74_30
    refine aluStep ha H75 (times 31 14 16 topOp) (by decide) (by decide) (by decide)
      (decode300 _ H75.board) rfl 31 (by decide) ((mulHi (bidDigit2 m a) (word m a 64)))
      (retireTimes _ s75 H75.agree H75.board 31 14 16 topOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s75 4) 31 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s75.reg 14) (s75.reg 16) .High) = _
      apply congrArg (cpuPut (cpuAdvance s75 4) 31)
      rw [R75_14,R75_16]
      rw [mult_unsigned_high] <;> rfl
    intro m76 s76 H76 M76 R76_31 keep76
    have mem76 := M76.trans mem75
    have R76_5 := (keep76 5 (by decide)).trans R75_5
    have R76_6 := (keep76 6 (by decide)).trans R75_6
    have R76_7 := (keep76 7 (by decide)).trans R75_7
    have R76_10 := (keep76 10 (by decide)).trans R75_10
    have R76_15 := (keep76 15 (by decide)).trans R75_15
    have R76_16 := (keep76 16 (by decide)).trans R75_16
    have R76_30 := (keep76 30 (by decide)).trans R75_30
    refine aluStep ha H76 (alu 7 7 30 .ADD) (by decide) (by decide) (by decide)
      (decode304 _ H76.board) rfl 7 (by decide) ((bidLimb2 m a))
      (retireAdd _ s76 H76.agree H76.board 7 7 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s76 4) 7 (s76.reg 7 + s76.reg 30) = _
      apply congrArg (cpuPut (cpuAdvance s76 4) 7)
      rw [R76_7,R76_30]
      exact lowEq ..
    intro m77 s77 H77 M77 R77_7 keep77
    have mem77 := M77.trans mem76
    have R77_5 := (keep77 5 (by decide)).trans R76_5
    have R77_6 := (keep77 6 (by decide)).trans R76_6
    have R77_10 := (keep77 10 (by decide)).trans R76_10
    have R77_15 := (keep77 15 (by decide)).trans R76_15
    have R77_16 := (keep77 16 (by decide)).trans R76_16
    have R77_30 := (keep77 30 (by decide)).trans R76_30
    have R77_31 := (keep77 31 (by decide)).trans R76_31
    refine aluStep ha H77 (alu 30 7 30 .SLTU) (by decide) (by decide) (by decide)
      (decode308 _ H77.board) rfl 30 (by decide) ((ltWord (bidLimb2 m a) (bidCarry1 m a)))
      (retireSLTU _ s77 H77.agree H77.board 30 7 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s77 4) 30 (if (s77.reg 7).toNat < (s77.reg 30).toNat then 1 else 0) = _
      apply congrArg (cpuPut (cpuAdvance s77 4) 30)
      rw [R77_7,R77_30] <;> rfl
    intro m78 s78 H78 M78 R78_30 keep78
    have mem78 := M78.trans mem77
    have R78_5 := (keep78 5 (by decide)).trans R77_5
    have R78_6 := (keep78 6 (by decide)).trans R77_6
    have R78_7 := (keep78 7 (by decide)).trans R77_7
    have R78_10 := (keep78 10 (by decide)).trans R77_10
    have R78_15 := (keep78 15 (by decide)).trans R77_15
    have R78_16 := (keep78 16 (by decide)).trans R77_16
    have R78_31 := (keep78 31 (by decide)).trans R77_31
    refine aluStep ha H78 (alu 30 31 30 .ADD) (by decide) (by decide) (by decide)
      (decode312 _ H78.board) rfl 30 (by decide) ((bidCarry2 m a))
      (retireAdd _ s78 H78.agree H78.board 30 31 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s78 4) 30 (s78.reg 31 + s78.reg 30) = _
      apply congrArg (cpuPut (cpuAdvance s78 4) 30)
      rw [R78_30,R78_31]
      exact rvCarry ..
    intro m79 s79 H79 M79 R79_30 keep79
    have mem79 := M79.trans mem78
    have R79_5 := (keep79 5 (by decide)).trans R78_5
    have R79_6 := (keep79 6 (by decide)).trans R78_6
    have R79_7 := (keep79 7 (by decide)).trans R78_7
    have R79_10 := (keep79 10 (by decide)).trans R78_10
    have R79_15 := (keep79 15 (by decide)).trans R78_15
    have R79_16 := (keep79 16 (by decide)).trans R78_16
    refine aluStep ha H79 (times 28 15 16 lowOp) (by decide) (by decide) (by decide)
      (decode316 _ H79.board) rfl 28 (by decide) ((mulLo (bidDigit3 m a) (word m a 64)))
      (retireTimes _ s79 H79.agree H79.board 28 15 16 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s79 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s79.reg 15) (s79.reg 16) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s79 4) 28)
      rw [R79_15,R79_16]
      rw [lowMul] <;> rfl
    intro m80 s80 H80 M80 R80_28 keep80
    have mem80 := M80.trans mem79
    have R80_5 := (keep80 5 (by decide)).trans R79_5
    have R80_6 := (keep80 6 (by decide)).trans R79_6
    have R80_7 := (keep80 7 (by decide)).trans R79_7
    have R80_10 := (keep80 10 (by decide)).trans R79_10
    have R80_15 := (keep80 15 (by decide)).trans R79_15
    have R80_16 := (keep80 16 (by decide)).trans R79_16
    have R80_30 := (keep80 30 (by decide)).trans R79_30
    refine aluStep ha H80 (times 31 15 16 topOp) (by decide) (by decide) (by decide)
      (decode320 _ H80.board) rfl 31 (by decide) ((mulHi (bidDigit3 m a) (word m a 64)))
      (retireTimes _ s80 H80.agree H80.board 31 15 16 topOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s80 4) 31 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s80.reg 15) (s80.reg 16) .High) = _
      apply congrArg (cpuPut (cpuAdvance s80 4) 31)
      rw [R80_15,R80_16]
      rw [mult_unsigned_high] <;> rfl
    intro m81 s81 H81 M81 R81_31 keep81
    have mem81 := M81.trans mem80
    have R81_5 := (keep81 5 (by decide)).trans R80_5
    have R81_6 := (keep81 6 (by decide)).trans R80_6
    have R81_7 := (keep81 7 (by decide)).trans R80_7
    have R81_10 := (keep81 10 (by decide)).trans R80_10
    have R81_28 := (keep81 28 (by decide)).trans R80_28
    have R81_30 := (keep81 30 (by decide)).trans R80_30
    refine aluStep ha H81 (alu 28 28 30 .ADD) (by decide) (by decide) (by decide)
      (decode324 _ H81.board) rfl 28 (by decide) ((bidLimb3 m a))
      (retireAdd _ s81 H81.agree H81.board 28 28 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s81 4) 28 (s81.reg 28 + s81.reg 30) = _
      apply congrArg (cpuPut (cpuAdvance s81 4) 28)
      rw [R81_28,R81_30]
      exact lowEq ..
    intro m82 s82 H82 M82 R82_28 keep82
    have mem82 := M82.trans mem81
    have R82_5 := (keep82 5 (by decide)).trans R81_5
    have R82_6 := (keep82 6 (by decide)).trans R81_6
    have R82_7 := (keep82 7 (by decide)).trans R81_7
    have R82_10 := (keep82 10 (by decide)).trans R81_10
    have R82_30 := (keep82 30 (by decide)).trans R81_30
    have R82_31 := (keep82 31 (by decide)).trans R81_31
    refine aluStep ha H82 (alu 30 28 30 .SLTU) (by decide) (by decide) (by decide)
      (decode328 _ H82.board) rfl 30 (by decide) ((ltWord (bidLimb3 m a) (bidCarry2 m a)))
      (retireSLTU _ s82 H82.agree H82.board 30 28 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s82 4) 30 (if (s82.reg 28).toNat < (s82.reg 30).toNat then 1 else 0) = _
      apply congrArg (cpuPut (cpuAdvance s82 4) 30)
      rw [R82_28,R82_30] <;> rfl
    intro m83 s83 H83 M83 R83_30 keep83
    have mem83 := M83.trans mem82
    have R83_5 := (keep83 5 (by decide)).trans R82_5
    have R83_6 := (keep83 6 (by decide)).trans R82_6
    have R83_7 := (keep83 7 (by decide)).trans R82_7
    have R83_10 := (keep83 10 (by decide)).trans R82_10
    have R83_28 := (keep83 28 (by decide)).trans R82_28
    have R83_31 := (keep83 31 (by decide)).trans R82_31
    refine aluStep ha H83 (alu 30 31 30 .ADD) (by decide) (by decide) (by decide)
      (decode332 _ H83.board) rfl 30 (by decide) ((bidCarry3 m a))
      (retireAdd _ s83 H83.agree H83.board 30 31 30) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s83 4) 30 (s83.reg 31 + s83.reg 30) = _
      apply congrArg (cpuPut (cpuAdvance s83 4) 30)
      rw [R83_30,R83_31]
      exact rvCarry ..
    intro m84 s84 H84 M84 R84_30 keep84
    have mem84 := M84.trans mem83
    have R84_5 := (keep84 5 (by decide)).trans R83_5
    have R84_6 := (keep84 6 (by decide)).trans R83_6
    have R84_7 := (keep84 7 (by decide)).trans R83_7
    have R84_10 := (keep84 10 (by decide)).trans R83_10
    have R84_28 := (keep84 28 (by decide)).trans R83_28
    exact part84 ha he H84 mem84 R84_5 R84_6 R84_7 R84_10 R84_28 R84_30

private theorem part50 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m50 : SailMachine} {s50 : CPU}
    (H50 : Ready e m a 200 m50 s50) (mem50 : s50.mem = m)
    (R50_10 : s50.reg 10 = addr a.view)
    (R50_13 : s50.reg 13 = (bidDigit1 m a))
    (R50_14 : s50.reg 14 = (bidDigit2 m a))
    (R50_15 : s50.reg 15 = (bidDigit3 m a))
    (R50_28 : s50.reg 28 = (bidRest1 m a))
    (R50_29 : s50.reg 29 = 100)
    : Runs e m a m50 s50
      ([rd e 200 (a.view+0), quiet e 204, quiet e 208, quiet e 212,
   quiet e 216, quiet e 220, quiet e 224, quiet e 228,
   quiet e 232, quiet e 236, quiet e 240, quiet e 244,
   quiet e 248, quiet e 252, quiet e 256, quiet e 260,
   rd e 264 (a.view+64), quiet e 268, quiet e 272, quiet e 276,
   quiet e 280, quiet e 284, quiet e 288, quiet e 292,
   quiet e 296, quiet e 300, quiet e 304, quiet e 308,
   quiet e 312, quiet e 316, quiet e 320, quiet e 324,
   quiet e 328, quiet e 332, quiet e 336, quiet e 340,
   quiet e 344, rd e 348 (a.view+32), quiet e 352, quiet e 356,
   quiet e 360, rd e 364 (a.view+40), quiet e 368, quiet e 372,
   quiet e 376, quiet e 380, quiet e 384, rd e 388 (a.view+48),
   quiet e 392, quiet e 396, quiet e 400, quiet e 404,
   quiet e 408, rd e 412 (a.view+56), quiet e 416, quiet e 420,
   quiet e 424, quiet e 428, wr e 432 a.out, quiet e 436,
   quiet e 440]) := by
    have win (off : Nat) (bound : off+8 ≤ 72) : RAMWindow (addr (a.view+off)) 8 := by
      rw [show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset bound
    refine putStep ha H50 (readAt 5 10 0) (by decide) (by decide) (by decide)
      (decode200 _ H50.board) rfl 5 (by decide) _ _
      (loadField ha H50 5 10 0 (a.view+0) (by rw [R50_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 0 < 9)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+0)) (by rw [mem50])) _ ?_
    intro m51 s51 H51 M51 R51_5 keep51
    have mem51 := M51.trans mem50
    have R51_10 := (keep51 10 (by decide)).trans R50_10
    have R51_13 := (keep51 13 (by decide)).trans R50_13
    have R51_14 := (keep51 14 (by decide)).trans R50_14
    have R51_15 := (keep51 15 (by decide)).trans R50_15
    have R51_28 := (keep51 28 (by decide)).trans R50_28
    have R51_29 := (keep51 29 (by decide)).trans R50_29
    refine aluStep ha H51 (shift 6 5 32 .SRLI) (by decide) (by decide) (by decide)
      (decode204 _ H51.board) rfl 6 (by decide) ((highHalf (word m a 0)))
      (retireSrl _ s51 H51.agree H51.board 6 5 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s51 4) 6 (s51.reg 5 >>> (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s51 4) 6)
      rw [R51_5] <;> rfl
    intro m52 s52 H52 M52 R52_6 keep52
    have mem52 := M52.trans mem51
    have R52_5 := (keep52 5 (by decide)).trans R51_5
    have R52_10 := (keep52 10 (by decide)).trans R51_10
    have R52_13 := (keep52 13 (by decide)).trans R51_13
    have R52_14 := (keep52 14 (by decide)).trans R51_14
    have R52_15 := (keep52 15 (by decide)).trans R51_15
    have R52_28 := (keep52 28 (by decide)).trans R51_28
    have R52_29 := (keep52 29 (by decide)).trans R51_29
    refine aluStep ha H52 (shift 28 28 32 .SLLI) (by decide) (by decide) (by decide)
      (decode208 _ H52.board) rfl 28 (by decide) (((bidRest1 m a) <<< (32 : Nat)))
      (retireSll _ s52 H52.agree H52.board 28 28 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s52 4) 28 (s52.reg 28 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s52 4) 28)
      rw [R52_28] <;> rfl
    intro m53 s53 H53 M53 R53_28 keep53
    have mem53 := M53.trans mem52
    have R53_5 := (keep53 5 (by decide)).trans R52_5
    have R53_6 := (keep53 6 (by decide)).trans R52_6
    have R53_10 := (keep53 10 (by decide)).trans R52_10
    have R53_13 := (keep53 13 (by decide)).trans R52_13
    have R53_14 := (keep53 14 (by decide)).trans R52_14
    have R53_15 := (keep53 15 (by decide)).trans R52_15
    have R53_29 := (keep53 29 (by decide)).trans R52_29
    refine aluStep ha H53 (alu 6 6 28 .ADD) (by decide) (by decide) (by decide)
      (decode212 _ H53.board) rfl 6 (by decide) ((upper (word m a 0) (bidRest1 m a)))
      (retireAdd _ s53 H53.agree H53.board 6 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s53 4) 6 (s53.reg 6 + s53.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s53 4) 6)
      rw [R53_6,R53_28] <;> rfl
    intro m54 s54 H54 M54 R54_6 keep54
    have mem54 := M54.trans mem53
    have R54_5 := (keep54 5 (by decide)).trans R53_5
    have R54_10 := (keep54 10 (by decide)).trans R53_10
    have R54_13 := (keep54 13 (by decide)).trans R53_13
    have R54_14 := (keep54 14 (by decide)).trans R53_14
    have R54_15 := (keep54 15 (by decide)).trans R53_15
    have R54_29 := (keep54 29 (by decide)).trans R53_29
    refine aluStep ha H54 (divide 7 6 29) (by decide) (by decide) (by decide)
      (decode216 _ H54.board) rfl 7 (by decide) ((halfQ (upper (word m a 0) (bidRest1 m a))))
      (retireDiv _ s54 H54.agree H54.board 7 6 29 (by rw [R54_29];decide)) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s54 4) 7 (if s54.reg 29 = 0#64 then -1 else addr ((s54.reg 6).toNat / (s54.reg 29).toNat)) = _
      apply congrArg (cpuPut (cpuAdvance s54 4) 7)
      rw [R54_6,R54_29]
      rw [divide100] <;> rfl
    intro m55 s55 H55 M55 R55_7 keep55
    have mem55 := M55.trans mem54
    have R55_5 := (keep55 5 (by decide)).trans R54_5
    have R55_6 := (keep55 6 (by decide)).trans R54_6
    have R55_10 := (keep55 10 (by decide)).trans R54_10
    have R55_13 := (keep55 13 (by decide)).trans R54_13
    have R55_14 := (keep55 14 (by decide)).trans R54_14
    have R55_15 := (keep55 15 (by decide)).trans R54_15
    have R55_29 := (keep55 29 (by decide)).trans R54_29
    refine aluStep ha H55 (times 28 7 29 lowOp) (by decide) (by decide) (by decide)
      (decode220 _ H55.board) rfl 28 (by decide) ((halfQ (upper (word m a 0) (bidRest1 m a)) * 100))
      (retireTimes _ s55 H55.agree H55.board 28 7 29 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s55 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s55.reg 7) (s55.reg 29) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s55 4) 28)
      rw [R55_7,R55_29]
      rw [lowMul] <;> rfl
    intro m56 s56 H56 M56 R56_28 keep56
    have mem56 := M56.trans mem55
    have R56_5 := (keep56 5 (by decide)).trans R55_5
    have R56_6 := (keep56 6 (by decide)).trans R55_6
    have R56_7 := (keep56 7 (by decide)).trans R55_7
    have R56_10 := (keep56 10 (by decide)).trans R55_10
    have R56_13 := (keep56 13 (by decide)).trans R55_13
    have R56_14 := (keep56 14 (by decide)).trans R55_14
    have R56_15 := (keep56 15 (by decide)).trans R55_15
    have R56_29 := (keep56 29 (by decide)).trans R55_29
    refine aluStep ha H56 (alu 28 6 28 .SUB) (by decide) (by decide) (by decide)
      (decode224 _ H56.board) rfl 28 (by decide) ((halfR (upper (word m a 0) (bidRest1 m a))))
      (retireSUB _ s56 H56.agree H56.board 28 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s56 4) 28 (s56.reg 6 - s56.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s56 4) 28)
      rw [R56_6,R56_28] <;> rfl
    intro m57 s57 H57 M57 R57_28 keep57
    have mem57 := M57.trans mem56
    have R57_5 := (keep57 5 (by decide)).trans R56_5
    have R57_7 := (keep57 7 (by decide)).trans R56_7
    have R57_10 := (keep57 10 (by decide)).trans R56_10
    have R57_13 := (keep57 13 (by decide)).trans R56_13
    have R57_14 := (keep57 14 (by decide)).trans R56_14
    have R57_15 := (keep57 15 (by decide)).trans R56_15
    have R57_29 := (keep57 29 (by decide)).trans R56_29
    refine aluStep ha H57 (shift 6 5 32 .SLLI) (by decide) (by decide) (by decide)
      (decode228 _ H57.board) rfl 6 (by decide) (((word m a 0) <<< (32 : Nat)))
      (retireSll _ s57 H57.agree H57.board 6 5 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s57 4) 6 (s57.reg 5 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s57 4) 6)
      rw [R57_5] <;> rfl
    intro m58 s58 H58 M58 R58_6 keep58
    have mem58 := M58.trans mem57
    have R58_7 := (keep58 7 (by decide)).trans R57_7
    have R58_10 := (keep58 10 (by decide)).trans R57_10
    have R58_13 := (keep58 13 (by decide)).trans R57_13
    have R58_14 := (keep58 14 (by decide)).trans R57_14
    have R58_15 := (keep58 15 (by decide)).trans R57_15
    have R58_28 := (keep58 28 (by decide)).trans R57_28
    have R58_29 := (keep58 29 (by decide)).trans R57_29
    refine aluStep ha H58 (shift 6 6 32 .SRLI) (by decide) (by decide) (by decide)
      (decode232 _ H58.board) rfl 6 (by decide) ((lowHalf (word m a 0)))
      (retireSrl _ s58 H58.agree H58.board 6 6 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s58 4) 6 (s58.reg 6 >>> (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s58 4) 6)
      rw [R58_6] <;> rfl
    intro m59 s59 H59 M59 R59_6 keep59
    have mem59 := M59.trans mem58
    have R59_7 := (keep59 7 (by decide)).trans R58_7
    have R59_10 := (keep59 10 (by decide)).trans R58_10
    have R59_13 := (keep59 13 (by decide)).trans R58_13
    have R59_14 := (keep59 14 (by decide)).trans R58_14
    have R59_15 := (keep59 15 (by decide)).trans R58_15
    have R59_28 := (keep59 28 (by decide)).trans R58_28
    have R59_29 := (keep59 29 (by decide)).trans R58_29
    refine aluStep ha H59 (shift 28 28 32 .SLLI) (by decide) (by decide) (by decide)
      (decode236 _ H59.board) rfl 28 (by decide) ((halfR (upper (word m a 0) (bidRest1 m a)) <<< (32 : Nat)))
      (retireSll _ s59 H59.agree H59.board 28 28 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s59 4) 28 (s59.reg 28 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s59 4) 28)
      rw [R59_28] <;> rfl
    intro m60 s60 H60 M60 R60_28 keep60
    have mem60 := M60.trans mem59
    have R60_6 := (keep60 6 (by decide)).trans R59_6
    have R60_7 := (keep60 7 (by decide)).trans R59_7
    have R60_10 := (keep60 10 (by decide)).trans R59_10
    have R60_13 := (keep60 13 (by decide)).trans R59_13
    have R60_14 := (keep60 14 (by decide)).trans R59_14
    have R60_15 := (keep60 15 (by decide)).trans R59_15
    have R60_29 := (keep60 29 (by decide)).trans R59_29
    refine aluStep ha H60 (alu 6 6 28 .ADD) (by decide) (by decide) (by decide)
      (decode240 _ H60.board) rfl 6 (by decide) ((lower (word m a 0) (bidRest1 m a)))
      (retireAdd _ s60 H60.agree H60.board 6 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s60 4) 6 (s60.reg 6 + s60.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s60 4) 6)
      rw [R60_6,R60_28] <;> rfl
    intro m61 s61 H61 M61 R61_6 keep61
    have mem61 := M61.trans mem60
    have R61_7 := (keep61 7 (by decide)).trans R60_7
    have R61_10 := (keep61 10 (by decide)).trans R60_10
    have R61_13 := (keep61 13 (by decide)).trans R60_13
    have R61_14 := (keep61 14 (by decide)).trans R60_14
    have R61_15 := (keep61 15 (by decide)).trans R60_15
    have R61_29 := (keep61 29 (by decide)).trans R60_29
    refine aluStep ha H61 (divide 16 6 29) (by decide) (by decide) (by decide)
      (decode244 _ H61.board) rfl 16 (by decide) ((halfQ (lower (word m a 0) (bidRest1 m a))))
      (retireDiv _ s61 H61.agree H61.board 16 6 29 (by rw [R61_29];decide)) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s61 4) 16 (if s61.reg 29 = 0#64 then -1 else addr ((s61.reg 6).toNat / (s61.reg 29).toNat)) = _
      apply congrArg (cpuPut (cpuAdvance s61 4) 16)
      rw [R61_6,R61_29]
      rw [divide100] <;> rfl
    intro m62 s62 H62 M62 R62_16 keep62
    have mem62 := M62.trans mem61
    have R62_6 := (keep62 6 (by decide)).trans R61_6
    have R62_7 := (keep62 7 (by decide)).trans R61_7
    have R62_10 := (keep62 10 (by decide)).trans R61_10
    have R62_13 := (keep62 13 (by decide)).trans R61_13
    have R62_14 := (keep62 14 (by decide)).trans R61_14
    have R62_15 := (keep62 15 (by decide)).trans R61_15
    have R62_29 := (keep62 29 (by decide)).trans R61_29
    refine aluStep ha H62 (times 28 16 29 lowOp) (by decide) (by decide) (by decide)
      (decode248 _ H62.board) rfl 28 (by decide) ((halfQ (lower (word m a 0) (bidRest1 m a)) * 100))
      (retireTimes _ s62 H62.agree H62.board 28 16 29 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s62 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s62.reg 16) (s62.reg 29) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s62 4) 28)
      rw [R62_16,R62_29]
      rw [lowMul] <;> rfl
    intro m63 s63 H63 M63 R63_28 keep63
    have mem63 := M63.trans mem62
    have R63_6 := (keep63 6 (by decide)).trans R62_6
    have R63_7 := (keep63 7 (by decide)).trans R62_7
    have R63_10 := (keep63 10 (by decide)).trans R62_10
    have R63_13 := (keep63 13 (by decide)).trans R62_13
    have R63_14 := (keep63 14 (by decide)).trans R62_14
    have R63_15 := (keep63 15 (by decide)).trans R62_15
    have R63_16 := (keep63 16 (by decide)).trans R62_16
    refine aluStep ha H63 (alu 28 6 28 .SUB) (by decide) (by decide) (by decide)
      (decode252 _ H63.board) rfl 28 (by decide) ((bidRest0 m a))
      (retireSUB _ s63 H63.agree H63.board 28 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s63 4) 28 (s63.reg 6 - s63.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s63 4) 28)
      rw [R63_6,R63_28]
      exact (longDivision (word m a 0) (bidRest1 m a) (remLt ..)).2
    intro m64 s64 H64 M64 R64_28 keep64
    have mem64 := M64.trans mem63
    have R64_7 := (keep64 7 (by decide)).trans R63_7
    have R64_10 := (keep64 10 (by decide)).trans R63_10
    have R64_13 := (keep64 13 (by decide)).trans R63_13
    have R64_14 := (keep64 14 (by decide)).trans R63_14
    have R64_15 := (keep64 15 (by decide)).trans R63_15
    have R64_16 := (keep64 16 (by decide)).trans R63_16
    refine aluStep ha H64 (shift 7 7 32 .SLLI) (by decide) (by decide) (by decide)
      (decode256 _ H64.board) rfl 7 (by decide) ((halfQ (upper (word m a 0) (bidRest1 m a)) <<< (32 : Nat)))
      (retireSll _ s64 H64.agree H64.board 7 7 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s64 4) 7 (s64.reg 7 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s64 4) 7)
      rw [R64_7] <;> rfl
    intro m65 s65 H65 M65 R65_7 keep65
    have mem65 := M65.trans mem64
    have R65_10 := (keep65 10 (by decide)).trans R64_10
    have R65_13 := (keep65 13 (by decide)).trans R64_13
    have R65_14 := (keep65 14 (by decide)).trans R64_14
    have R65_15 := (keep65 15 (by decide)).trans R64_15
    have R65_16 := (keep65 16 (by decide)).trans R64_16
    refine aluStep ha H65 (alu 12 16 7 .ADD) (by decide) (by decide) (by decide)
      (decode260 _ H65.board) rfl 12 (by decide) ((bidDigit0 m a))
      (retireAdd _ s65 H65.agree H65.board 12 16 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s65 4) 12 (s65.reg 16 + s65.reg 7) = _
      apply congrArg (cpuPut (cpuAdvance s65 4) 12)
      rw [R65_7,R65_16]
      exact (longDivision (word m a 0) (bidRest1 m a) (remLt ..)).1
    intro m66 s66 H66 M66 R66_12 keep66
    have mem66 := M66.trans mem65
    have R66_10 := (keep66 10 (by decide)).trans R65_10
    have R66_13 := (keep66 13 (by decide)).trans R65_13
    have R66_14 := (keep66 14 (by decide)).trans R65_14
    have R66_15 := (keep66 15 (by decide)).trans R65_15
    exact part66 ha he H66 mem66 R66_10 R66_12 R66_13 R66_14 R66_15

private theorem part34 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m34 : SailMachine} {s34 : CPU}
    (H34 : Ready e m a 136 m34 s34) (mem34 : s34.mem = m)
    (R34_10 : s34.reg 10 = addr a.view)
    (R34_14 : s34.reg 14 = (bidDigit2 m a))
    (R34_15 : s34.reg 15 = (bidDigit3 m a))
    (R34_28 : s34.reg 28 = (bidRest2 m a))
    (R34_29 : s34.reg 29 = 100)
    : Runs e m a m34 s34
      ([rd e 136 (a.view+8), quiet e 140, quiet e 144, quiet e 148,
   quiet e 152, quiet e 156, quiet e 160, quiet e 164,
   quiet e 168, quiet e 172, quiet e 176, quiet e 180,
   quiet e 184, quiet e 188, quiet e 192, quiet e 196,
   rd e 200 (a.view+0), quiet e 204, quiet e 208, quiet e 212,
   quiet e 216, quiet e 220, quiet e 224, quiet e 228,
   quiet e 232, quiet e 236, quiet e 240, quiet e 244,
   quiet e 248, quiet e 252, quiet e 256, quiet e 260,
   rd e 264 (a.view+64), quiet e 268, quiet e 272, quiet e 276,
   quiet e 280, quiet e 284, quiet e 288, quiet e 292,
   quiet e 296, quiet e 300, quiet e 304, quiet e 308,
   quiet e 312, quiet e 316, quiet e 320, quiet e 324,
   quiet e 328, quiet e 332, quiet e 336, quiet e 340,
   quiet e 344, rd e 348 (a.view+32), quiet e 352, quiet e 356,
   quiet e 360, rd e 364 (a.view+40), quiet e 368, quiet e 372,
   quiet e 376, quiet e 380, quiet e 384, rd e 388 (a.view+48),
   quiet e 392, quiet e 396, quiet e 400, quiet e 404,
   quiet e 408, rd e 412 (a.view+56), quiet e 416, quiet e 420,
   quiet e 424, quiet e 428, wr e 432 a.out, quiet e 436,
   quiet e 440]) := by
    have win (off : Nat) (bound : off+8 ≤ 72) : RAMWindow (addr (a.view+off)) 8 := by
      rw [show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset bound
    refine putStep ha H34 (readAt 5 10 8) (by decide) (by decide) (by decide)
      (decode136 _ H34.board) rfl 5 (by decide) _ _
      (loadField ha H34 5 10 8 (a.view+8) (by rw [R34_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 1 < 9)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+8)) (by rw [mem34])) _ ?_
    intro m35 s35 H35 M35 R35_5 keep35
    have mem35 := M35.trans mem34
    have R35_10 := (keep35 10 (by decide)).trans R34_10
    have R35_14 := (keep35 14 (by decide)).trans R34_14
    have R35_15 := (keep35 15 (by decide)).trans R34_15
    have R35_28 := (keep35 28 (by decide)).trans R34_28
    have R35_29 := (keep35 29 (by decide)).trans R34_29
    refine aluStep ha H35 (shift 6 5 32 .SRLI) (by decide) (by decide) (by decide)
      (decode140 _ H35.board) rfl 6 (by decide) ((highHalf (word m a 8)))
      (retireSrl _ s35 H35.agree H35.board 6 5 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s35 4) 6 (s35.reg 5 >>> (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s35 4) 6)
      rw [R35_5] <;> rfl
    intro m36 s36 H36 M36 R36_6 keep36
    have mem36 := M36.trans mem35
    have R36_5 := (keep36 5 (by decide)).trans R35_5
    have R36_10 := (keep36 10 (by decide)).trans R35_10
    have R36_14 := (keep36 14 (by decide)).trans R35_14
    have R36_15 := (keep36 15 (by decide)).trans R35_15
    have R36_28 := (keep36 28 (by decide)).trans R35_28
    have R36_29 := (keep36 29 (by decide)).trans R35_29
    refine aluStep ha H36 (shift 28 28 32 .SLLI) (by decide) (by decide) (by decide)
      (decode144 _ H36.board) rfl 28 (by decide) (((bidRest2 m a) <<< (32 : Nat)))
      (retireSll _ s36 H36.agree H36.board 28 28 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s36 4) 28 (s36.reg 28 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s36 4) 28)
      rw [R36_28] <;> rfl
    intro m37 s37 H37 M37 R37_28 keep37
    have mem37 := M37.trans mem36
    have R37_5 := (keep37 5 (by decide)).trans R36_5
    have R37_6 := (keep37 6 (by decide)).trans R36_6
    have R37_10 := (keep37 10 (by decide)).trans R36_10
    have R37_14 := (keep37 14 (by decide)).trans R36_14
    have R37_15 := (keep37 15 (by decide)).trans R36_15
    have R37_29 := (keep37 29 (by decide)).trans R36_29
    refine aluStep ha H37 (alu 6 6 28 .ADD) (by decide) (by decide) (by decide)
      (decode148 _ H37.board) rfl 6 (by decide) ((upper (word m a 8) (bidRest2 m a)))
      (retireAdd _ s37 H37.agree H37.board 6 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s37 4) 6 (s37.reg 6 + s37.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s37 4) 6)
      rw [R37_6,R37_28] <;> rfl
    intro m38 s38 H38 M38 R38_6 keep38
    have mem38 := M38.trans mem37
    have R38_5 := (keep38 5 (by decide)).trans R37_5
    have R38_10 := (keep38 10 (by decide)).trans R37_10
    have R38_14 := (keep38 14 (by decide)).trans R37_14
    have R38_15 := (keep38 15 (by decide)).trans R37_15
    have R38_29 := (keep38 29 (by decide)).trans R37_29
    refine aluStep ha H38 (divide 7 6 29) (by decide) (by decide) (by decide)
      (decode152 _ H38.board) rfl 7 (by decide) ((halfQ (upper (word m a 8) (bidRest2 m a))))
      (retireDiv _ s38 H38.agree H38.board 7 6 29 (by rw [R38_29];decide)) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s38 4) 7 (if s38.reg 29 = 0#64 then -1 else addr ((s38.reg 6).toNat / (s38.reg 29).toNat)) = _
      apply congrArg (cpuPut (cpuAdvance s38 4) 7)
      rw [R38_6,R38_29]
      rw [divide100] <;> rfl
    intro m39 s39 H39 M39 R39_7 keep39
    have mem39 := M39.trans mem38
    have R39_5 := (keep39 5 (by decide)).trans R38_5
    have R39_6 := (keep39 6 (by decide)).trans R38_6
    have R39_10 := (keep39 10 (by decide)).trans R38_10
    have R39_14 := (keep39 14 (by decide)).trans R38_14
    have R39_15 := (keep39 15 (by decide)).trans R38_15
    have R39_29 := (keep39 29 (by decide)).trans R38_29
    refine aluStep ha H39 (times 28 7 29 lowOp) (by decide) (by decide) (by decide)
      (decode156 _ H39.board) rfl 28 (by decide) ((halfQ (upper (word m a 8) (bidRest2 m a)) * 100))
      (retireTimes _ s39 H39.agree H39.board 28 7 29 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s39 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s39.reg 7) (s39.reg 29) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s39 4) 28)
      rw [R39_7,R39_29]
      rw [lowMul] <;> rfl
    intro m40 s40 H40 M40 R40_28 keep40
    have mem40 := M40.trans mem39
    have R40_5 := (keep40 5 (by decide)).trans R39_5
    have R40_6 := (keep40 6 (by decide)).trans R39_6
    have R40_7 := (keep40 7 (by decide)).trans R39_7
    have R40_10 := (keep40 10 (by decide)).trans R39_10
    have R40_14 := (keep40 14 (by decide)).trans R39_14
    have R40_15 := (keep40 15 (by decide)).trans R39_15
    have R40_29 := (keep40 29 (by decide)).trans R39_29
    refine aluStep ha H40 (alu 28 6 28 .SUB) (by decide) (by decide) (by decide)
      (decode160 _ H40.board) rfl 28 (by decide) ((halfR (upper (word m a 8) (bidRest2 m a))))
      (retireSUB _ s40 H40.agree H40.board 28 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s40 4) 28 (s40.reg 6 - s40.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s40 4) 28)
      rw [R40_6,R40_28] <;> rfl
    intro m41 s41 H41 M41 R41_28 keep41
    have mem41 := M41.trans mem40
    have R41_5 := (keep41 5 (by decide)).trans R40_5
    have R41_7 := (keep41 7 (by decide)).trans R40_7
    have R41_10 := (keep41 10 (by decide)).trans R40_10
    have R41_14 := (keep41 14 (by decide)).trans R40_14
    have R41_15 := (keep41 15 (by decide)).trans R40_15
    have R41_29 := (keep41 29 (by decide)).trans R40_29
    refine aluStep ha H41 (shift 6 5 32 .SLLI) (by decide) (by decide) (by decide)
      (decode164 _ H41.board) rfl 6 (by decide) (((word m a 8) <<< (32 : Nat)))
      (retireSll _ s41 H41.agree H41.board 6 5 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s41 4) 6 (s41.reg 5 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s41 4) 6)
      rw [R41_5] <;> rfl
    intro m42 s42 H42 M42 R42_6 keep42
    have mem42 := M42.trans mem41
    have R42_7 := (keep42 7 (by decide)).trans R41_7
    have R42_10 := (keep42 10 (by decide)).trans R41_10
    have R42_14 := (keep42 14 (by decide)).trans R41_14
    have R42_15 := (keep42 15 (by decide)).trans R41_15
    have R42_28 := (keep42 28 (by decide)).trans R41_28
    have R42_29 := (keep42 29 (by decide)).trans R41_29
    refine aluStep ha H42 (shift 6 6 32 .SRLI) (by decide) (by decide) (by decide)
      (decode168 _ H42.board) rfl 6 (by decide) ((lowHalf (word m a 8)))
      (retireSrl _ s42 H42.agree H42.board 6 6 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s42 4) 6 (s42.reg 6 >>> (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s42 4) 6)
      rw [R42_6] <;> rfl
    intro m43 s43 H43 M43 R43_6 keep43
    have mem43 := M43.trans mem42
    have R43_7 := (keep43 7 (by decide)).trans R42_7
    have R43_10 := (keep43 10 (by decide)).trans R42_10
    have R43_14 := (keep43 14 (by decide)).trans R42_14
    have R43_15 := (keep43 15 (by decide)).trans R42_15
    have R43_28 := (keep43 28 (by decide)).trans R42_28
    have R43_29 := (keep43 29 (by decide)).trans R42_29
    refine aluStep ha H43 (shift 28 28 32 .SLLI) (by decide) (by decide) (by decide)
      (decode172 _ H43.board) rfl 28 (by decide) ((halfR (upper (word m a 8) (bidRest2 m a)) <<< (32 : Nat)))
      (retireSll _ s43 H43.agree H43.board 28 28 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s43 4) 28 (s43.reg 28 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s43 4) 28)
      rw [R43_28] <;> rfl
    intro m44 s44 H44 M44 R44_28 keep44
    have mem44 := M44.trans mem43
    have R44_6 := (keep44 6 (by decide)).trans R43_6
    have R44_7 := (keep44 7 (by decide)).trans R43_7
    have R44_10 := (keep44 10 (by decide)).trans R43_10
    have R44_14 := (keep44 14 (by decide)).trans R43_14
    have R44_15 := (keep44 15 (by decide)).trans R43_15
    have R44_29 := (keep44 29 (by decide)).trans R43_29
    refine aluStep ha H44 (alu 6 6 28 .ADD) (by decide) (by decide) (by decide)
      (decode176 _ H44.board) rfl 6 (by decide) ((lower (word m a 8) (bidRest2 m a)))
      (retireAdd _ s44 H44.agree H44.board 6 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s44 4) 6 (s44.reg 6 + s44.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s44 4) 6)
      rw [R44_6,R44_28] <;> rfl
    intro m45 s45 H45 M45 R45_6 keep45
    have mem45 := M45.trans mem44
    have R45_7 := (keep45 7 (by decide)).trans R44_7
    have R45_10 := (keep45 10 (by decide)).trans R44_10
    have R45_14 := (keep45 14 (by decide)).trans R44_14
    have R45_15 := (keep45 15 (by decide)).trans R44_15
    have R45_29 := (keep45 29 (by decide)).trans R44_29
    refine aluStep ha H45 (divide 16 6 29) (by decide) (by decide) (by decide)
      (decode180 _ H45.board) rfl 16 (by decide) ((halfQ (lower (word m a 8) (bidRest2 m a))))
      (retireDiv _ s45 H45.agree H45.board 16 6 29 (by rw [R45_29];decide)) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s45 4) 16 (if s45.reg 29 = 0#64 then -1 else addr ((s45.reg 6).toNat / (s45.reg 29).toNat)) = _
      apply congrArg (cpuPut (cpuAdvance s45 4) 16)
      rw [R45_6,R45_29]
      rw [divide100] <;> rfl
    intro m46 s46 H46 M46 R46_16 keep46
    have mem46 := M46.trans mem45
    have R46_6 := (keep46 6 (by decide)).trans R45_6
    have R46_7 := (keep46 7 (by decide)).trans R45_7
    have R46_10 := (keep46 10 (by decide)).trans R45_10
    have R46_14 := (keep46 14 (by decide)).trans R45_14
    have R46_15 := (keep46 15 (by decide)).trans R45_15
    have R46_29 := (keep46 29 (by decide)).trans R45_29
    refine aluStep ha H46 (times 28 16 29 lowOp) (by decide) (by decide) (by decide)
      (decode184 _ H46.board) rfl 28 (by decide) ((halfQ (lower (word m a 8) (bidRest2 m a)) * 100))
      (retireTimes _ s46 H46.agree H46.board 28 16 29 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s46 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s46.reg 16) (s46.reg 29) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s46 4) 28)
      rw [R46_16,R46_29]
      rw [lowMul] <;> rfl
    intro m47 s47 H47 M47 R47_28 keep47
    have mem47 := M47.trans mem46
    have R47_6 := (keep47 6 (by decide)).trans R46_6
    have R47_7 := (keep47 7 (by decide)).trans R46_7
    have R47_10 := (keep47 10 (by decide)).trans R46_10
    have R47_14 := (keep47 14 (by decide)).trans R46_14
    have R47_15 := (keep47 15 (by decide)).trans R46_15
    have R47_16 := (keep47 16 (by decide)).trans R46_16
    have R47_29 := (keep47 29 (by decide)).trans R46_29
    refine aluStep ha H47 (alu 28 6 28 .SUB) (by decide) (by decide) (by decide)
      (decode188 _ H47.board) rfl 28 (by decide) ((bidRest1 m a))
      (retireSUB _ s47 H47.agree H47.board 28 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s47 4) 28 (s47.reg 6 - s47.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s47 4) 28)
      rw [R47_6,R47_28]
      exact (longDivision (word m a 8) (bidRest2 m a) (remLt ..)).2
    intro m48 s48 H48 M48 R48_28 keep48
    have mem48 := M48.trans mem47
    have R48_7 := (keep48 7 (by decide)).trans R47_7
    have R48_10 := (keep48 10 (by decide)).trans R47_10
    have R48_14 := (keep48 14 (by decide)).trans R47_14
    have R48_15 := (keep48 15 (by decide)).trans R47_15
    have R48_16 := (keep48 16 (by decide)).trans R47_16
    have R48_29 := (keep48 29 (by decide)).trans R47_29
    refine aluStep ha H48 (shift 7 7 32 .SLLI) (by decide) (by decide) (by decide)
      (decode192 _ H48.board) rfl 7 (by decide) ((halfQ (upper (word m a 8) (bidRest2 m a)) <<< (32 : Nat)))
      (retireSll _ s48 H48.agree H48.board 7 7 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s48 4) 7 (s48.reg 7 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s48 4) 7)
      rw [R48_7] <;> rfl
    intro m49 s49 H49 M49 R49_7 keep49
    have mem49 := M49.trans mem48
    have R49_10 := (keep49 10 (by decide)).trans R48_10
    have R49_14 := (keep49 14 (by decide)).trans R48_14
    have R49_15 := (keep49 15 (by decide)).trans R48_15
    have R49_16 := (keep49 16 (by decide)).trans R48_16
    have R49_28 := (keep49 28 (by decide)).trans R48_28
    have R49_29 := (keep49 29 (by decide)).trans R48_29
    refine aluStep ha H49 (alu 13 16 7 .ADD) (by decide) (by decide) (by decide)
      (decode196 _ H49.board) rfl 13 (by decide) ((bidDigit1 m a))
      (retireAdd _ s49 H49.agree H49.board 13 16 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s49 4) 13 (s49.reg 16 + s49.reg 7) = _
      apply congrArg (cpuPut (cpuAdvance s49 4) 13)
      rw [R49_7,R49_16]
      exact (longDivision (word m a 8) (bidRest2 m a) (remLt ..)).1
    intro m50 s50 H50 M50 R50_13 keep50
    have mem50 := M50.trans mem49
    have R50_10 := (keep50 10 (by decide)).trans R49_10
    have R50_14 := (keep50 14 (by decide)).trans R49_14
    have R50_15 := (keep50 15 (by decide)).trans R49_15
    have R50_28 := (keep50 28 (by decide)).trans R49_28
    have R50_29 := (keep50 29 (by decide)).trans R49_29
    exact part50 ha he H50 mem50 R50_10 R50_13 R50_14 R50_15 R50_28 R50_29

private theorem part18 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m18 : SailMachine} {s18 : CPU}
    (H18 : Ready e m a 72 m18 s18) (mem18 : s18.mem = m)
    (R18_10 : s18.reg 10 = addr a.view)
    (R18_15 : s18.reg 15 = (bidDigit3 m a))
    (R18_28 : s18.reg 28 = (bidRest3 m a))
    (R18_29 : s18.reg 29 = 100)
    : Runs e m a m18 s18
      ([rd e 72 (a.view+16), quiet e 76, quiet e 80, quiet e 84,
   quiet e 88, quiet e 92, quiet e 96, quiet e 100,
   quiet e 104, quiet e 108, quiet e 112, quiet e 116,
   quiet e 120, quiet e 124, quiet e 128, quiet e 132,
   rd e 136 (a.view+8), quiet e 140, quiet e 144, quiet e 148,
   quiet e 152, quiet e 156, quiet e 160, quiet e 164,
   quiet e 168, quiet e 172, quiet e 176, quiet e 180,
   quiet e 184, quiet e 188, quiet e 192, quiet e 196,
   rd e 200 (a.view+0), quiet e 204, quiet e 208, quiet e 212,
   quiet e 216, quiet e 220, quiet e 224, quiet e 228,
   quiet e 232, quiet e 236, quiet e 240, quiet e 244,
   quiet e 248, quiet e 252, quiet e 256, quiet e 260,
   rd e 264 (a.view+64), quiet e 268, quiet e 272, quiet e 276,
   quiet e 280, quiet e 284, quiet e 288, quiet e 292,
   quiet e 296, quiet e 300, quiet e 304, quiet e 308,
   quiet e 312, quiet e 316, quiet e 320, quiet e 324,
   quiet e 328, quiet e 332, quiet e 336, quiet e 340,
   quiet e 344, rd e 348 (a.view+32), quiet e 352, quiet e 356,
   quiet e 360, rd e 364 (a.view+40), quiet e 368, quiet e 372,
   quiet e 376, quiet e 380, quiet e 384, rd e 388 (a.view+48),
   quiet e 392, quiet e 396, quiet e 400, quiet e 404,
   quiet e 408, rd e 412 (a.view+56), quiet e 416, quiet e 420,
   quiet e 424, quiet e 428, wr e 432 a.out, quiet e 436,
   quiet e 440]) := by
    have win (off : Nat) (bound : off+8 ≤ 72) : RAMWindow (addr (a.view+off)) 8 := by
      rw [show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset bound
    refine putStep ha H18 (readAt 5 10 16) (by decide) (by decide) (by decide)
      (decode72 _ H18.board) rfl 5 (by decide) _ _
      (loadField ha H18 5 10 16 (a.view+16) (by rw [R18_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 2 < 9)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+16)) (by rw [mem18])) _ ?_
    intro m19 s19 H19 M19 R19_5 keep19
    have mem19 := M19.trans mem18
    have R19_10 := (keep19 10 (by decide)).trans R18_10
    have R19_15 := (keep19 15 (by decide)).trans R18_15
    have R19_28 := (keep19 28 (by decide)).trans R18_28
    have R19_29 := (keep19 29 (by decide)).trans R18_29
    refine aluStep ha H19 (shift 6 5 32 .SRLI) (by decide) (by decide) (by decide)
      (decode76 _ H19.board) rfl 6 (by decide) ((highHalf (word m a 16)))
      (retireSrl _ s19 H19.agree H19.board 6 5 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s19 4) 6 (s19.reg 5 >>> (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s19 4) 6)
      rw [R19_5] <;> rfl
    intro m20 s20 H20 M20 R20_6 keep20
    have mem20 := M20.trans mem19
    have R20_5 := (keep20 5 (by decide)).trans R19_5
    have R20_10 := (keep20 10 (by decide)).trans R19_10
    have R20_15 := (keep20 15 (by decide)).trans R19_15
    have R20_28 := (keep20 28 (by decide)).trans R19_28
    have R20_29 := (keep20 29 (by decide)).trans R19_29
    refine aluStep ha H20 (shift 28 28 32 .SLLI) (by decide) (by decide) (by decide)
      (decode80 _ H20.board) rfl 28 (by decide) (((bidRest3 m a) <<< (32 : Nat)))
      (retireSll _ s20 H20.agree H20.board 28 28 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s20 4) 28 (s20.reg 28 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s20 4) 28)
      rw [R20_28] <;> rfl
    intro m21 s21 H21 M21 R21_28 keep21
    have mem21 := M21.trans mem20
    have R21_5 := (keep21 5 (by decide)).trans R20_5
    have R21_6 := (keep21 6 (by decide)).trans R20_6
    have R21_10 := (keep21 10 (by decide)).trans R20_10
    have R21_15 := (keep21 15 (by decide)).trans R20_15
    have R21_29 := (keep21 29 (by decide)).trans R20_29
    refine aluStep ha H21 (alu 6 6 28 .ADD) (by decide) (by decide) (by decide)
      (decode84 _ H21.board) rfl 6 (by decide) ((upper (word m a 16) (bidRest3 m a)))
      (retireAdd _ s21 H21.agree H21.board 6 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s21 4) 6 (s21.reg 6 + s21.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s21 4) 6)
      rw [R21_6,R21_28] <;> rfl
    intro m22 s22 H22 M22 R22_6 keep22
    have mem22 := M22.trans mem21
    have R22_5 := (keep22 5 (by decide)).trans R21_5
    have R22_10 := (keep22 10 (by decide)).trans R21_10
    have R22_15 := (keep22 15 (by decide)).trans R21_15
    have R22_29 := (keep22 29 (by decide)).trans R21_29
    refine aluStep ha H22 (divide 7 6 29) (by decide) (by decide) (by decide)
      (decode88 _ H22.board) rfl 7 (by decide) ((halfQ (upper (word m a 16) (bidRest3 m a))))
      (retireDiv _ s22 H22.agree H22.board 7 6 29 (by rw [R22_29];decide)) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s22 4) 7 (if s22.reg 29 = 0#64 then -1 else addr ((s22.reg 6).toNat / (s22.reg 29).toNat)) = _
      apply congrArg (cpuPut (cpuAdvance s22 4) 7)
      rw [R22_6,R22_29]
      rw [divide100] <;> rfl
    intro m23 s23 H23 M23 R23_7 keep23
    have mem23 := M23.trans mem22
    have R23_5 := (keep23 5 (by decide)).trans R22_5
    have R23_6 := (keep23 6 (by decide)).trans R22_6
    have R23_10 := (keep23 10 (by decide)).trans R22_10
    have R23_15 := (keep23 15 (by decide)).trans R22_15
    have R23_29 := (keep23 29 (by decide)).trans R22_29
    refine aluStep ha H23 (times 28 7 29 lowOp) (by decide) (by decide) (by decide)
      (decode92 _ H23.board) rfl 28 (by decide) ((halfQ (upper (word m a 16) (bidRest3 m a)) * 100))
      (retireTimes _ s23 H23.agree H23.board 28 7 29 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s23 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s23.reg 7) (s23.reg 29) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s23 4) 28)
      rw [R23_7,R23_29]
      rw [lowMul] <;> rfl
    intro m24 s24 H24 M24 R24_28 keep24
    have mem24 := M24.trans mem23
    have R24_5 := (keep24 5 (by decide)).trans R23_5
    have R24_6 := (keep24 6 (by decide)).trans R23_6
    have R24_7 := (keep24 7 (by decide)).trans R23_7
    have R24_10 := (keep24 10 (by decide)).trans R23_10
    have R24_15 := (keep24 15 (by decide)).trans R23_15
    have R24_29 := (keep24 29 (by decide)).trans R23_29
    refine aluStep ha H24 (alu 28 6 28 .SUB) (by decide) (by decide) (by decide)
      (decode96 _ H24.board) rfl 28 (by decide) ((halfR (upper (word m a 16) (bidRest3 m a))))
      (retireSUB _ s24 H24.agree H24.board 28 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s24 4) 28 (s24.reg 6 - s24.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s24 4) 28)
      rw [R24_6,R24_28] <;> rfl
    intro m25 s25 H25 M25 R25_28 keep25
    have mem25 := M25.trans mem24
    have R25_5 := (keep25 5 (by decide)).trans R24_5
    have R25_7 := (keep25 7 (by decide)).trans R24_7
    have R25_10 := (keep25 10 (by decide)).trans R24_10
    have R25_15 := (keep25 15 (by decide)).trans R24_15
    have R25_29 := (keep25 29 (by decide)).trans R24_29
    refine aluStep ha H25 (shift 6 5 32 .SLLI) (by decide) (by decide) (by decide)
      (decode100 _ H25.board) rfl 6 (by decide) (((word m a 16) <<< (32 : Nat)))
      (retireSll _ s25 H25.agree H25.board 6 5 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s25 4) 6 (s25.reg 5 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s25 4) 6)
      rw [R25_5] <;> rfl
    intro m26 s26 H26 M26 R26_6 keep26
    have mem26 := M26.trans mem25
    have R26_7 := (keep26 7 (by decide)).trans R25_7
    have R26_10 := (keep26 10 (by decide)).trans R25_10
    have R26_15 := (keep26 15 (by decide)).trans R25_15
    have R26_28 := (keep26 28 (by decide)).trans R25_28
    have R26_29 := (keep26 29 (by decide)).trans R25_29
    refine aluStep ha H26 (shift 6 6 32 .SRLI) (by decide) (by decide) (by decide)
      (decode104 _ H26.board) rfl 6 (by decide) ((lowHalf (word m a 16)))
      (retireSrl _ s26 H26.agree H26.board 6 6 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s26 4) 6 (s26.reg 6 >>> (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s26 4) 6)
      rw [R26_6] <;> rfl
    intro m27 s27 H27 M27 R27_6 keep27
    have mem27 := M27.trans mem26
    have R27_7 := (keep27 7 (by decide)).trans R26_7
    have R27_10 := (keep27 10 (by decide)).trans R26_10
    have R27_15 := (keep27 15 (by decide)).trans R26_15
    have R27_28 := (keep27 28 (by decide)).trans R26_28
    have R27_29 := (keep27 29 (by decide)).trans R26_29
    refine aluStep ha H27 (shift 28 28 32 .SLLI) (by decide) (by decide) (by decide)
      (decode108 _ H27.board) rfl 28 (by decide) ((halfR (upper (word m a 16) (bidRest3 m a)) <<< (32 : Nat)))
      (retireSll _ s27 H27.agree H27.board 28 28 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s27 4) 28 (s27.reg 28 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s27 4) 28)
      rw [R27_28] <;> rfl
    intro m28 s28 H28 M28 R28_28 keep28
    have mem28 := M28.trans mem27
    have R28_6 := (keep28 6 (by decide)).trans R27_6
    have R28_7 := (keep28 7 (by decide)).trans R27_7
    have R28_10 := (keep28 10 (by decide)).trans R27_10
    have R28_15 := (keep28 15 (by decide)).trans R27_15
    have R28_29 := (keep28 29 (by decide)).trans R27_29
    refine aluStep ha H28 (alu 6 6 28 .ADD) (by decide) (by decide) (by decide)
      (decode112 _ H28.board) rfl 6 (by decide) ((lower (word m a 16) (bidRest3 m a)))
      (retireAdd _ s28 H28.agree H28.board 6 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s28 4) 6 (s28.reg 6 + s28.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s28 4) 6)
      rw [R28_6,R28_28] <;> rfl
    intro m29 s29 H29 M29 R29_6 keep29
    have mem29 := M29.trans mem28
    have R29_7 := (keep29 7 (by decide)).trans R28_7
    have R29_10 := (keep29 10 (by decide)).trans R28_10
    have R29_15 := (keep29 15 (by decide)).trans R28_15
    have R29_29 := (keep29 29 (by decide)).trans R28_29
    refine aluStep ha H29 (divide 16 6 29) (by decide) (by decide) (by decide)
      (decode116 _ H29.board) rfl 16 (by decide) ((halfQ (lower (word m a 16) (bidRest3 m a))))
      (retireDiv _ s29 H29.agree H29.board 16 6 29 (by rw [R29_29];decide)) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s29 4) 16 (if s29.reg 29 = 0#64 then -1 else addr ((s29.reg 6).toNat / (s29.reg 29).toNat)) = _
      apply congrArg (cpuPut (cpuAdvance s29 4) 16)
      rw [R29_6,R29_29]
      rw [divide100] <;> rfl
    intro m30 s30 H30 M30 R30_16 keep30
    have mem30 := M30.trans mem29
    have R30_6 := (keep30 6 (by decide)).trans R29_6
    have R30_7 := (keep30 7 (by decide)).trans R29_7
    have R30_10 := (keep30 10 (by decide)).trans R29_10
    have R30_15 := (keep30 15 (by decide)).trans R29_15
    have R30_29 := (keep30 29 (by decide)).trans R29_29
    refine aluStep ha H30 (times 28 16 29 lowOp) (by decide) (by decide) (by decide)
      (decode120 _ H30.board) rfl 28 (by decide) ((halfQ (lower (word m a 16) (bidRest3 m a)) * 100))
      (retireTimes _ s30 H30.agree H30.board 28 16 29 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s30 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s30.reg 16) (s30.reg 29) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s30 4) 28)
      rw [R30_16,R30_29]
      rw [lowMul] <;> rfl
    intro m31 s31 H31 M31 R31_28 keep31
    have mem31 := M31.trans mem30
    have R31_6 := (keep31 6 (by decide)).trans R30_6
    have R31_7 := (keep31 7 (by decide)).trans R30_7
    have R31_10 := (keep31 10 (by decide)).trans R30_10
    have R31_15 := (keep31 15 (by decide)).trans R30_15
    have R31_16 := (keep31 16 (by decide)).trans R30_16
    have R31_29 := (keep31 29 (by decide)).trans R30_29
    refine aluStep ha H31 (alu 28 6 28 .SUB) (by decide) (by decide) (by decide)
      (decode124 _ H31.board) rfl 28 (by decide) ((bidRest2 m a))
      (retireSUB _ s31 H31.agree H31.board 28 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s31 4) 28 (s31.reg 6 - s31.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s31 4) 28)
      rw [R31_6,R31_28]
      exact (longDivision (word m a 16) (bidRest3 m a) (remLt ..)).2
    intro m32 s32 H32 M32 R32_28 keep32
    have mem32 := M32.trans mem31
    have R32_7 := (keep32 7 (by decide)).trans R31_7
    have R32_10 := (keep32 10 (by decide)).trans R31_10
    have R32_15 := (keep32 15 (by decide)).trans R31_15
    have R32_16 := (keep32 16 (by decide)).trans R31_16
    have R32_29 := (keep32 29 (by decide)).trans R31_29
    refine aluStep ha H32 (shift 7 7 32 .SLLI) (by decide) (by decide) (by decide)
      (decode128 _ H32.board) rfl 7 (by decide) ((halfQ (upper (word m a 16) (bidRest3 m a)) <<< (32 : Nat)))
      (retireSll _ s32 H32.agree H32.board 7 7 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s32 4) 7 (s32.reg 7 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s32 4) 7)
      rw [R32_7] <;> rfl
    intro m33 s33 H33 M33 R33_7 keep33
    have mem33 := M33.trans mem32
    have R33_10 := (keep33 10 (by decide)).trans R32_10
    have R33_15 := (keep33 15 (by decide)).trans R32_15
    have R33_16 := (keep33 16 (by decide)).trans R32_16
    have R33_28 := (keep33 28 (by decide)).trans R32_28
    have R33_29 := (keep33 29 (by decide)).trans R32_29
    refine aluStep ha H33 (alu 14 16 7 .ADD) (by decide) (by decide) (by decide)
      (decode132 _ H33.board) rfl 14 (by decide) ((bidDigit2 m a))
      (retireAdd _ s33 H33.agree H33.board 14 16 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s33 4) 14 (s33.reg 16 + s33.reg 7) = _
      apply congrArg (cpuPut (cpuAdvance s33 4) 14)
      rw [R33_7,R33_16]
      exact (longDivision (word m a 16) (bidRest3 m a) (remLt ..)).1
    intro m34 s34 H34 M34 R34_14 keep34
    have mem34 := M34.trans mem33
    have R34_10 := (keep34 10 (by decide)).trans R33_10
    have R34_15 := (keep34 15 (by decide)).trans R33_15
    have R34_28 := (keep34 28 (by decide)).trans R33_28
    have R34_29 := (keep34 29 (by decide)).trans R33_29
    exact part34 ha he H34 mem34 R34_10 R34_14 R34_15 R34_28 R34_29

private theorem part0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {m0 : SailMachine} {s0 : CPU}
    (H0 : Ready e m a 0 m0 s0) (mem0 : s0.mem = m)
    (R0_10 : s0.reg 10 = addr a.view)
    : Runs e m a m0 s0
      ([quiet e 0, quiet e 4, rd e 8 (a.view+24), quiet e 12,
   quiet e 16, quiet e 20, quiet e 24, quiet e 28,
   quiet e 32, quiet e 36, quiet e 40, quiet e 44,
   quiet e 48, quiet e 52, quiet e 56, quiet e 60,
   quiet e 64, quiet e 68, rd e 72 (a.view+16), quiet e 76,
   quiet e 80, quiet e 84, quiet e 88, quiet e 92,
   quiet e 96, quiet e 100, quiet e 104, quiet e 108,
   quiet e 112, quiet e 116, quiet e 120, quiet e 124,
   quiet e 128, quiet e 132, rd e 136 (a.view+8), quiet e 140,
   quiet e 144, quiet e 148, quiet e 152, quiet e 156,
   quiet e 160, quiet e 164, quiet e 168, quiet e 172,
   quiet e 176, quiet e 180, quiet e 184, quiet e 188,
   quiet e 192, quiet e 196, rd e 200 (a.view+0), quiet e 204,
   quiet e 208, quiet e 212, quiet e 216, quiet e 220,
   quiet e 224, quiet e 228, quiet e 232, quiet e 236,
   quiet e 240, quiet e 244, quiet e 248, quiet e 252,
   quiet e 256, quiet e 260, rd e 264 (a.view+64), quiet e 268,
   quiet e 272, quiet e 276, quiet e 280, quiet e 284,
   quiet e 288, quiet e 292, quiet e 296, quiet e 300,
   quiet e 304, quiet e 308, quiet e 312, quiet e 316,
   quiet e 320, quiet e 324, quiet e 328, quiet e 332,
   quiet e 336, quiet e 340, quiet e 344, rd e 348 (a.view+32),
   quiet e 352, quiet e 356, quiet e 360, rd e 364 (a.view+40),
   quiet e 368, quiet e 372, quiet e 376, quiet e 380,
   quiet e 384, rd e 388 (a.view+48), quiet e 392, quiet e 396,
   quiet e 400, quiet e 404, quiet e 408, rd e 412 (a.view+56),
   quiet e 416, quiet e 420, quiet e 424, quiet e 428,
   wr e 432 a.out, quiet e 436, quiet e 440]) := by
    have win (off : Nat) (bound : off+8 ≤ 72) : RAMWindow (addr (a.view+off)) 8 := by
      rw [show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
      exact ha.2.2.1.offset bound
    refine aluStep ha H0 (addi 28 0 0) (by decide) (by decide) (by decide)
      (decode0 _ H0.board) rfl 28 (by decide) (0)
      (retireAddi _ s0 H0.agree H0.board 28 0 0) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s0 4) 28 (0) = _
      apply congrArg (cpuPut (cpuAdvance s0 4) 28)
      rfl
    intro m1 s1 H1 M1 R1_28 keep1
    have mem1 := M1.trans mem0
    have R1_10 := (keep1 10 (by decide)).trans R0_10
    refine aluStep ha H1 (addi 29 0 100) (by decide) (by decide) (by decide)
      (decode4 _ H1.board) rfl 29 (by decide) (100)
      (retireAddi _ s1 H1.agree H1.board 29 0 100) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s1 4) 29 (100) = _
      apply congrArg (cpuPut (cpuAdvance s1 4) 29)
      rfl
    intro m2 s2 H2 M2 R2_29 keep2
    have mem2 := M2.trans mem1
    have R2_10 := (keep2 10 (by decide)).trans R1_10
    have R2_28 := (keep2 28 (by decide)).trans R1_28
    refine putStep ha H2 (readAt 5 10 24) (by decide) (by decide) (by decide)
      (decode8 _ H2.board) rfl 5 (by decide) _ _
      (loadField ha H2 5 10 24 (a.view+24) (by rw [R2_10];exact (BitVec.ofNat_add ..).symm)
        (he.input (by decide : 3 < 9)) (by simp [Nat.add_mod,he.viewAligned]) (win _ (by decide))
        (by intro q hp;simp only [Readable,Within] at hp ⊢;omega)
        (u64At m (a.view+24)) (by rw [mem2])) _ ?_
    intro m3 s3 H3 M3 R3_5 keep3
    have mem3 := M3.trans mem2
    have R3_10 := (keep3 10 (by decide)).trans R2_10
    have R3_28 := (keep3 28 (by decide)).trans R2_28
    have R3_29 := (keep3 29 (by decide)).trans R2_29
    refine aluStep ha H3 (shift 6 5 32 .SRLI) (by decide) (by decide) (by decide)
      (decode12 _ H3.board) rfl 6 (by decide) ((highHalf (word m a 24)))
      (retireSrl _ s3 H3.agree H3.board 6 5 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s3 4) 6 (s3.reg 5 >>> (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s3 4) 6)
      rw [R3_5] <;> rfl
    intro m4 s4 H4 M4 R4_6 keep4
    have mem4 := M4.trans mem3
    have R4_5 := (keep4 5 (by decide)).trans R3_5
    have R4_10 := (keep4 10 (by decide)).trans R3_10
    have R4_28 := (keep4 28 (by decide)).trans R3_28
    have R4_29 := (keep4 29 (by decide)).trans R3_29
    refine aluStep ha H4 (shift 28 28 32 .SLLI) (by decide) (by decide) (by decide)
      (decode16 _ H4.board) rfl 28 (by decide) ((0 <<< (32 : Nat)))
      (retireSll _ s4 H4.agree H4.board 28 28 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s4 4) 28 (s4.reg 28 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s4 4) 28)
      rw [R4_28] <;> rfl
    intro m5 s5 H5 M5 R5_28 keep5
    have mem5 := M5.trans mem4
    have R5_5 := (keep5 5 (by decide)).trans R4_5
    have R5_6 := (keep5 6 (by decide)).trans R4_6
    have R5_10 := (keep5 10 (by decide)).trans R4_10
    have R5_29 := (keep5 29 (by decide)).trans R4_29
    refine aluStep ha H5 (alu 6 6 28 .ADD) (by decide) (by decide) (by decide)
      (decode20 _ H5.board) rfl 6 (by decide) ((upper (word m a 24) 0))
      (retireAdd _ s5 H5.agree H5.board 6 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s5 4) 6 (s5.reg 6 + s5.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s5 4) 6)
      rw [R5_6,R5_28] <;> rfl
    intro m6 s6 H6 M6 R6_6 keep6
    have mem6 := M6.trans mem5
    have R6_5 := (keep6 5 (by decide)).trans R5_5
    have R6_10 := (keep6 10 (by decide)).trans R5_10
    have R6_29 := (keep6 29 (by decide)).trans R5_29
    refine aluStep ha H6 (divide 7 6 29) (by decide) (by decide) (by decide)
      (decode24 _ H6.board) rfl 7 (by decide) ((halfQ (upper (word m a 24) 0)))
      (retireDiv _ s6 H6.agree H6.board 7 6 29 (by rw [R6_29];decide)) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s6 4) 7 (if s6.reg 29 = 0#64 then -1 else addr ((s6.reg 6).toNat / (s6.reg 29).toNat)) = _
      apply congrArg (cpuPut (cpuAdvance s6 4) 7)
      rw [R6_6,R6_29]
      rw [divide100] <;> rfl
    intro m7 s7 H7 M7 R7_7 keep7
    have mem7 := M7.trans mem6
    have R7_5 := (keep7 5 (by decide)).trans R6_5
    have R7_6 := (keep7 6 (by decide)).trans R6_6
    have R7_10 := (keep7 10 (by decide)).trans R6_10
    have R7_29 := (keep7 29 (by decide)).trans R6_29
    refine aluStep ha H7 (times 28 7 29 lowOp) (by decide) (by decide) (by decide)
      (decode28 _ H7.board) rfl 28 (by decide) ((halfQ (upper (word m a 24) 0) * 100))
      (retireTimes _ s7 H7.agree H7.board 28 7 29 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s7 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s7.reg 7) (s7.reg 29) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s7 4) 28)
      rw [R7_7,R7_29]
      rw [lowMul] <;> rfl
    intro m8 s8 H8 M8 R8_28 keep8
    have mem8 := M8.trans mem7
    have R8_5 := (keep8 5 (by decide)).trans R7_5
    have R8_6 := (keep8 6 (by decide)).trans R7_6
    have R8_7 := (keep8 7 (by decide)).trans R7_7
    have R8_10 := (keep8 10 (by decide)).trans R7_10
    have R8_29 := (keep8 29 (by decide)).trans R7_29
    refine aluStep ha H8 (alu 28 6 28 .SUB) (by decide) (by decide) (by decide)
      (decode32 _ H8.board) rfl 28 (by decide) ((halfR (upper (word m a 24) 0)))
      (retireSUB _ s8 H8.agree H8.board 28 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s8 4) 28 (s8.reg 6 - s8.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s8 4) 28)
      rw [R8_6,R8_28] <;> rfl
    intro m9 s9 H9 M9 R9_28 keep9
    have mem9 := M9.trans mem8
    have R9_5 := (keep9 5 (by decide)).trans R8_5
    have R9_7 := (keep9 7 (by decide)).trans R8_7
    have R9_10 := (keep9 10 (by decide)).trans R8_10
    have R9_29 := (keep9 29 (by decide)).trans R8_29
    refine aluStep ha H9 (shift 6 5 32 .SLLI) (by decide) (by decide) (by decide)
      (decode36 _ H9.board) rfl 6 (by decide) (((word m a 24) <<< (32 : Nat)))
      (retireSll _ s9 H9.agree H9.board 6 5 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s9 4) 6 (s9.reg 5 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s9 4) 6)
      rw [R9_5] <;> rfl
    intro m10 s10 H10 M10 R10_6 keep10
    have mem10 := M10.trans mem9
    have R10_7 := (keep10 7 (by decide)).trans R9_7
    have R10_10 := (keep10 10 (by decide)).trans R9_10
    have R10_28 := (keep10 28 (by decide)).trans R9_28
    have R10_29 := (keep10 29 (by decide)).trans R9_29
    refine aluStep ha H10 (shift 6 6 32 .SRLI) (by decide) (by decide) (by decide)
      (decode40 _ H10.board) rfl 6 (by decide) ((lowHalf (word m a 24)))
      (retireSrl _ s10 H10.agree H10.board 6 6 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s10 4) 6 (s10.reg 6 >>> (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s10 4) 6)
      rw [R10_6] <;> rfl
    intro m11 s11 H11 M11 R11_6 keep11
    have mem11 := M11.trans mem10
    have R11_7 := (keep11 7 (by decide)).trans R10_7
    have R11_10 := (keep11 10 (by decide)).trans R10_10
    have R11_28 := (keep11 28 (by decide)).trans R10_28
    have R11_29 := (keep11 29 (by decide)).trans R10_29
    refine aluStep ha H11 (shift 28 28 32 .SLLI) (by decide) (by decide) (by decide)
      (decode44 _ H11.board) rfl 28 (by decide) ((halfR (upper (word m a 24) 0) <<< (32 : Nat)))
      (retireSll _ s11 H11.agree H11.board 28 28 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s11 4) 28 (s11.reg 28 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s11 4) 28)
      rw [R11_28] <;> rfl
    intro m12 s12 H12 M12 R12_28 keep12
    have mem12 := M12.trans mem11
    have R12_6 := (keep12 6 (by decide)).trans R11_6
    have R12_7 := (keep12 7 (by decide)).trans R11_7
    have R12_10 := (keep12 10 (by decide)).trans R11_10
    have R12_29 := (keep12 29 (by decide)).trans R11_29
    refine aluStep ha H12 (alu 6 6 28 .ADD) (by decide) (by decide) (by decide)
      (decode48 _ H12.board) rfl 6 (by decide) ((lower (word m a 24) 0))
      (retireAdd _ s12 H12.agree H12.board 6 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s12 4) 6 (s12.reg 6 + s12.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s12 4) 6)
      rw [R12_6,R12_28] <;> rfl
    intro m13 s13 H13 M13 R13_6 keep13
    have mem13 := M13.trans mem12
    have R13_7 := (keep13 7 (by decide)).trans R12_7
    have R13_10 := (keep13 10 (by decide)).trans R12_10
    have R13_29 := (keep13 29 (by decide)).trans R12_29
    refine aluStep ha H13 (divide 16 6 29) (by decide) (by decide) (by decide)
      (decode52 _ H13.board) rfl 16 (by decide) ((halfQ (lower (word m a 24) 0)))
      (retireDiv _ s13 H13.agree H13.board 16 6 29 (by rw [R13_29];decide)) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s13 4) 16 (if s13.reg 29 = 0#64 then -1 else addr ((s13.reg 6).toNat / (s13.reg 29).toNat)) = _
      apply congrArg (cpuPut (cpuAdvance s13 4) 16)
      rw [R13_6,R13_29]
      rw [divide100] <;> rfl
    intro m14 s14 H14 M14 R14_16 keep14
    have mem14 := M14.trans mem13
    have R14_6 := (keep14 6 (by decide)).trans R13_6
    have R14_7 := (keep14 7 (by decide)).trans R13_7
    have R14_10 := (keep14 10 (by decide)).trans R13_10
    have R14_29 := (keep14 29 (by decide)).trans R13_29
    refine aluStep ha H14 (times 28 16 29 lowOp) (by decide) (by decide) (by decide)
      (decode56 _ H14.board) rfl 28 (by decide) ((halfQ (lower (word m a 24) 0) * 100))
      (retireTimes _ s14 H14.agree H14.board 28 16 29 lowOp) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s14 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s14.reg 16) (s14.reg 29) .Low) = _
      apply congrArg (cpuPut (cpuAdvance s14 4) 28)
      rw [R14_16,R14_29]
      rw [lowMul] <;> rfl
    intro m15 s15 H15 M15 R15_28 keep15
    have mem15 := M15.trans mem14
    have R15_6 := (keep15 6 (by decide)).trans R14_6
    have R15_7 := (keep15 7 (by decide)).trans R14_7
    have R15_10 := (keep15 10 (by decide)).trans R14_10
    have R15_16 := (keep15 16 (by decide)).trans R14_16
    have R15_29 := (keep15 29 (by decide)).trans R14_29
    refine aluStep ha H15 (alu 28 6 28 .SUB) (by decide) (by decide) (by decide)
      (decode60 _ H15.board) rfl 28 (by decide) ((bidRest3 m a))
      (retireSUB _ s15 H15.agree H15.board 28 6 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s15 4) 28 (s15.reg 6 - s15.reg 28) = _
      apply congrArg (cpuPut (cpuAdvance s15 4) 28)
      rw [R15_6,R15_28]
      exact (longDivision (word m a 24) 0 (by decide)).2
    intro m16 s16 H16 M16 R16_28 keep16
    have mem16 := M16.trans mem15
    have R16_7 := (keep16 7 (by decide)).trans R15_7
    have R16_10 := (keep16 10 (by decide)).trans R15_10
    have R16_16 := (keep16 16 (by decide)).trans R15_16
    have R16_29 := (keep16 29 (by decide)).trans R15_29
    refine aluStep ha H16 (shift 7 7 32 .SLLI) (by decide) (by decide) (by decide)
      (decode64 _ H16.board) rfl 7 (by decide) ((halfQ (upper (word m a 24) 0) <<< (32 : Nat)))
      (retireSll _ s16 H16.agree H16.board 7 7 32) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s16 4) 7 (s16.reg 7 <<< (32 : Nat)) = _
      apply congrArg (cpuPut (cpuAdvance s16 4) 7)
      rw [R16_7] <;> rfl
    intro m17 s17 H17 M17 R17_7 keep17
    have mem17 := M17.trans mem16
    have R17_10 := (keep17 10 (by decide)).trans R16_10
    have R17_16 := (keep17 16 (by decide)).trans R16_16
    have R17_28 := (keep17 28 (by decide)).trans R16_28
    have R17_29 := (keep17 29 (by decide)).trans R16_29
    refine aluStep ha H17 (alu 15 16 7 .ADD) (by decide) (by decide) (by decide)
      (decode68 _ H17.board) rfl 15 (by decide) ((bidDigit3 m a))
      (retireAdd _ s17 H17.agree H17.board 15 16 7) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s17 4) 15 (s17.reg 16 + s17.reg 7) = _
      apply congrArg (cpuPut (cpuAdvance s17 4) 15)
      rw [R17_7,R17_16]
      exact (longDivision (word m a 24) 0 (by decide)).1
    intro m18 s18 H18 M18 R18_15 keep18
    have mem18 := M18.trans mem17
    have R18_10 := (keep18 10 (by decide)).trans R17_10
    have R18_28 := (keep18 28 (by decide)).trans R17_28
    have R18_29 := (keep18 29 (by decide)).trans R17_29
    exact part18 ha he H18 mem18 R18_10 R18_15 R18_28 R18_29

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
    ⟨pc0,fun q _ => h.memory q,fun _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by

    exact part0 ha he H0 mem0 input
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_produce_choice
