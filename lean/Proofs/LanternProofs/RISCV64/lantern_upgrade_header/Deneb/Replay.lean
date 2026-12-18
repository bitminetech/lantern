import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_upgrade_header.Deneb.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeHeader
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 32000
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
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 28 → s.reg r = e.cpu.reg r
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

private theorem Ready.sp {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (h : Ready e m a i u s) : s.reg 2 = e.cpu.reg 2 := h.saved 2 (by decide) (by decide) (by decide) (by decide)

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
    (r : Reg) (v : Addr) (ok : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 28 )
    (ag : StateAgrees e.canRead u' (cpuPut (cpuAdvance s 4) r v)) (bd : ScalarBoard u') :
    Ready e m a (j+4) u' (cpuPut (cpuAdvance s 4) r v) := by
  refine ⟨by rw [cpuPut_pc];exact advanceAt (s := s) h.pc 4,by rw [cpuPut_mem];exact h.frame,?_,ag,bd⟩
  intro k x y z t
  exact (putOther s 4 r k v (by rcases ok with rfl|rfl|rfl|rfl <;> assumption)).trans
    (h.saved k x y z t)

private theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 660) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 )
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
  have ready : Ready e m a (i+4) w t := h.update rd v (by rcases dst with rfl|rfl|rfl|rfl <;> decide) ag bd
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl <;> decide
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 660) (align : i%2 = 0)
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
    (h : Filled m a n mem) (he : Entry m a) (hn : n < slots a.stage)
    (eq : mem' = store64Mem mem (addr (cell a n)) (addr (value m a n))) :
    Filled m a (n+1) mem' := by
  subst mem'
  exact h.next he hn
    ⟨bound he n,(u64At_store64Mem mem _ _ (he.wordFit hn)).trans (Nat.mod_eq_of_lt (bound he n))⟩
    (store64Mem_outside mem _ _ (he.wordFit hn))

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 652 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 652,quiet e 656] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 4) 10 0
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 0
  have step1 := step32 ag1 bd1 updated 652 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode652 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 656 := advanceAt (s := s1) (i := 652) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 656 (by decide) (by decide) pc2
    wideRet (by decide) (decode656 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 652 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 656 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 656] := by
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
  [rd e 0 (origin a 0+456), quiet e 4, quiet e 8, wr e 12 (cell a 0),
    rd e 16 (origin a 0+8), wr e 20 (cell a 1), rd e 24 (origin a 0+16), wr e 28 (cell a 2),
    rd e 32 (origin a 0+24), wr e 36 (cell a 3), rd e 40 (origin a 0+32), wr e 44 (cell a 4),
    rd e 48 (origin a 0+40), wr e 52 (cell a 5), rd e 56 (origin a 0+48), wr e 60 (cell a 6),
    rd e 64 (origin a 0+56), wr e 68 (cell a 7), rd e 72 (origin a 0+64), wr e 76 (cell a 8),
    rd e 80 (origin a 0+72), wr e 84 (cell a 9), rd e 88 (origin a 0+80), wr e 92 (cell a 10),
    rd e 96 (origin a 0+88), wr e 100 (cell a 11), rd e 104 (origin a 0+96), wr e 108 (cell a 12),
    rd e 112 (origin a 0+104), wr e 116 (cell a 13), rd e 120 (origin a 0+112), wr e 124 (cell a 14),
    rd e 128 (origin a 0+120), wr e 132 (cell a 15), rd e 136 (origin a 0+128), wr e 140 (cell a 16),
    rd e 144 (origin a 0+136), wr e 148 (cell a 17), rd e 152 (origin a 0+144), wr e 156 (cell a 18),
    rd e 160 (origin a 0+152), wr e 164 (cell a 19), rd e 168 (origin a 0+160), wr e 172 (cell a 20),
    rd e 176 (origin a 0+168), wr e 180 (cell a 21), rd e 184 (origin a 0+176), wr e 188 (cell a 22),
    rd e 192 (origin a 0+184), wr e 196 (cell a 23), rd e 200 (origin a 0+192), wr e 204 (cell a 24),
    rd e 208 (origin a 0+200), wr e 212 (cell a 25), rd e 216 (origin a 0+208), wr e 220 (cell a 26),
    rd e 224 (origin a 0+216), wr e 228 (cell a 27), rd e 232 (origin a 0+224), wr e 236 (cell a 28),
    rd e 240 (origin a 0+232), wr e 244 (cell a 29), rd e 248 (origin a 0+240), wr e 252 (cell a 30),
    rd e 256 (origin a 0+248), wr e 260 (cell a 31), rd e 264 (origin a 0+256), wr e 268 (cell a 32),
    rd e 272 (origin a 0+264), wr e 276 (cell a 33), rd e 280 (origin a 0+272), wr e 284 (cell a 34),
    rd e 288 (origin a 0+280), wr e 292 (cell a 35), rd e 296 (origin a 0+288), wr e 300 (cell a 36),
    rd e 304 (origin a 0+296), wr e 308 (cell a 37), rd e 312 (origin a 0+304), wr e 316 (cell a 38),
    rd e 320 (origin a 0+312), wr e 324 (cell a 39), rd e 328 (origin a 0+320), wr e 332 (cell a 40),
    rd e 336 (origin a 0+328), wr e 340 (cell a 41), rd e 344 (origin a 0+336), wr e 348 (cell a 42),
    rd e 352 (origin a 0+344), wr e 356 (cell a 43), rd e 360 (origin a 0+352), wr e 364 (cell a 44),
    rd e 368 (origin a 0+360), wr e 372 (cell a 45), rd e 376 (origin a 0+368), wr e 380 (cell a 46),
    rd e 384 (origin a 0+376), wr e 388 (cell a 47), rd e 392 (origin a 0+384), wr e 396 (cell a 48),
    rd e 400 (origin a 0+392), wr e 404 (cell a 49), rd e 408 (origin a 0+400), wr e 412 (cell a 50),
    rd e 416 (origin a 0+408), quiet e 420, quiet e 424, wr e 428 (cell a 51),
    rd e 432 (origin a 0+416), wr e 436 (cell a 52), rd e 440 (origin a 0+424), wr e 444 (cell a 53),
    rd e 448 (origin a 0+432), wr e 452 (cell a 54), rd e 456 (origin a 0+440), wr e 460 (cell a 55),
    quiet e 464, wr e 468 (cell a 56), rd e 472 (origin a 0+456), wr e 476 (cell a 57),
    rd e 480 (origin a 0+464), wr e 484 (cell a 58), rd e 488 (origin a 0+472), wr e 492 (cell a 59),
    rd e 496 (origin a 0+480), wr e 500 (cell a 60), rd e 504 (origin a 0+488), wr e 508 (cell a 61),
    rd e 512 (origin a 0+496), wr e 516 (cell a 62), rd e 520 (origin a 0+504), wr e 524 (cell a 63),
    rd e 528 (origin a 0+512), wr e 532 (cell a 64), rd e 536 (origin a 0+520), wr e 540 (cell a 65),
    rd e 544 (origin a 0+528), wr e 548 (cell a 66), rd e 552 (origin a 0+536), wr e 556 (cell a 67),
    rd e 560 (origin a 0+544), wr e 564 (cell a 68), rd e 568 (origin a 0+552), wr e 572 (cell a 69),
    rd e 576 (origin a 0+560), wr e 580 (cell a 70), rd e 584 (origin a 0+568), wr e 588 (cell a 71),
    rd e 592 (origin a 0+576), wr e 596 (cell a 72), rd e 600 (origin a 0+584), wr e 604 (cell a 73),
    quiet e 608, wr e 612 (cell a 74), wr e 616 (cell a 75), rd e 620 (origin a 1+0),
    wr e 624 (cell a 76), rd e 628 (origin a 1+8), wr e 632 (cell a 77), rd e 636 (origin a 1+16),
    wr e 640 (cell a 78), rd e 644 (origin a 1+24), wr e 648 (cell a 79), quiet e 652,
    quiet e 656]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q




private theorem aluStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 660) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28)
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

private theorem ptr0 {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (ha : admitted e m a) (h : Ready e m a i u s) : s.reg 10 = addr a.pre :=
    (h.saved 10 (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 0 (by simp [argsList]))

private theorem ptr1 {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (ha : admitted e m a) (h : Ready e m a i u s) : s.reg 11 = addr a.extra :=
    (h.saved 11 (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))

private theorem ptrOut {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (ha : admitted e m a) (h : Ready e m a i u s) : s.reg 12 = addr a.header :=
    (h.saved 12 (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList]))

private theorem outWin {e : Env} {m : Lantern.Reference.Memory} {a : Args} {n : Nat}
    (ha : admitted e m a) (hs : a.stage = .deneb) (hn : n < slots a.stage) :
    RAMWindow (addr (cell a n)) 8 := by
  rw [show addr (cell a n) = addr a.header + addr (n*8) from BitVec.ofNat_add ..]
  apply ha.2.2.2.2.offset
  have h := slotRoom a.stage
  rw [hs] at h hn
  change slots .deneb * 8 = 640 at h
  omega

private theorem part144 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {m144 : SailMachine} {s144 : CPU} (H144 : Ready e m a 576 m144 s144) (C144 : Copied m a 70 s144.mem) :
    Runs e m a m144 s144 ((footprint e m a).drop 144) := by
  have lim144 : 560+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H144 (readAt 5 10 560) (by decide) (by decide) (by decide)
    (decode576 _ H144.board) rfl 5 (by decide) _ _
    (loadField ha H144 5 10 560 (a.pre+560) (by rw [ptr0 ha H144];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim144) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+560) = addr a.pre + addr 560 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 560+8 ≤ 592))
      (fun _ => inInput _ _ lim144) _ (readSame he C144 _ _ lim144)) _ ?_
  intro m145 s145 H145 M145 V145 _
  have C145 : Copied m a 70 s145.mem := M145.symm ▸ C144
  have lim145 : 70 < slots a.stage := by rw [hs];decide
  refine storeStep ha H145 5 12 560 (by decide) (by decide) (by decide) (decode580 _ H145.board)
    (cell a 70) (by rw [ptrOut ha H145];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim145) (he.wordAligned _) (outWin ha hs lim145)
    (fun _ => inOutput lim145) (addr (field m a 70)) ?_ _ ?_
  · rw [V145]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m146 s146 H146 M146 K146
  have C146 := progress C145 he lim145 M146
  have lim146 : 568+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H146 (readAt 5 10 568) (by decide) (by decide) (by decide)
    (decode584 _ H146.board) rfl 5 (by decide) _ _
    (loadField ha H146 5 10 568 (a.pre+568) (by rw [ptr0 ha H146];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim146) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+568) = addr a.pre + addr 568 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 568+8 ≤ 592))
      (fun _ => inInput _ _ lim146) _ (readSame he C146 _ _ lim146)) _ ?_
  intro m147 s147 H147 M147 V147 _
  have C147 : Copied m a 71 s147.mem := M147.symm ▸ C146
  have lim147 : 71 < slots a.stage := by rw [hs];decide
  refine storeStep ha H147 5 12 568 (by decide) (by decide) (by decide) (decode588 _ H147.board)
    (cell a 71) (by rw [ptrOut ha H147];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim147) (he.wordAligned _) (outWin ha hs lim147)
    (fun _ => inOutput lim147) (addr (field m a 71)) ?_ _ ?_
  · rw [V147]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m148 s148 H148 M148 K148
  have C148 := progress C147 he lim147 M148
  have lim148 : 576+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H148 (readAt 5 10 576) (by decide) (by decide) (by decide)
    (decode592 _ H148.board) rfl 5 (by decide) _ _
    (loadField ha H148 5 10 576 (a.pre+576) (by rw [ptr0 ha H148];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim148) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+576) = addr a.pre + addr 576 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 576+8 ≤ 592))
      (fun _ => inInput _ _ lim148) _ (readSame he C148 _ _ lim148)) _ ?_
  intro m149 s149 H149 M149 V149 _
  have C149 : Copied m a 72 s149.mem := M149.symm ▸ C148
  have lim149 : 72 < slots a.stage := by rw [hs];decide
  refine storeStep ha H149 5 12 576 (by decide) (by decide) (by decide) (decode596 _ H149.board)
    (cell a 72) (by rw [ptrOut ha H149];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim149) (he.wordAligned _) (outWin ha hs lim149)
    (fun _ => inOutput lim149) (addr (field m a 72)) ?_ _ ?_
  · rw [V149]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m150 s150 H150 M150 K150
  have C150 := progress C149 he lim149 M150
  have lim150 : 584+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H150 (readAt 5 10 584) (by decide) (by decide) (by decide)
    (decode600 _ H150.board) rfl 5 (by decide) _ _
    (loadField ha H150 5 10 584 (a.pre+584) (by rw [ptr0 ha H150];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim150) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+584) = addr a.pre + addr 584 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 584+8 ≤ 592))
      (fun _ => inInput _ _ lim150) _ (readSame he C150 _ _ lim150)) _ ?_
  intro m151 s151 H151 M151 V151 _
  have C151 : Copied m a 73 s151.mem := M151.symm ▸ C150
  have lim151 : 73 < slots a.stage := by rw [hs];decide
  refine storeStep ha H151 5 12 584 (by decide) (by decide) (by decide) (decode604 _ H151.board)
    (cell a 73) (by rw [ptrOut ha H151];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim151) (he.wordAligned _) (outWin ha hs lim151)
    (fun _ => inOutput lim151) (addr (field m a 73)) ?_ _ ?_
  · rw [V151]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m152 s152 H152 M152 K152
  have C152 := progress C151 he lim151 M152
  refine aluStep ha H152 (addi 5 0 0) (by decide) (by decide) (by decide)
    (decode608 _ H152.board) rfl 5 (by decide) (addr 0)
    (retireAddi _ s152 H152.agree H152.board 5 0 0) ?_ rfl _ ?_
  · rfl
  intro m153 s153 H153 M153 V153 _
  have C153 : Copied m a 74 s153.mem := M153.symm ▸ C152
  have lim153 : 74 < slots a.stage := by rw [hs];decide
  refine storeStep ha H153 5 12 592 (by decide) (by decide) (by decide) (decode612 _ H153.board)
    (cell a 74) (by rw [ptrOut ha H153];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim153) (he.wordAligned _) (outWin ha hs lim153)
    (fun _ => inOutput lim153) (addr (field m a 74)) ?_ _ ?_
  · rw [V153]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m154 s154 H154 M154 K154
  have C154 := progress C153 he lim153 M154
  have V154 := (K154 5).trans V153
  have lim154 : 75 < slots a.stage := by rw [hs];decide
  refine storeStep ha H154 5 12 600 (by decide) (by decide) (by decide) (decode616 _ H154.board)
    (cell a 75) (by rw [ptrOut ha H154];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim154) (he.wordAligned _) (outWin ha hs lim154)
    (fun _ => inOutput lim154) (addr (field m a 75)) ?_ _ ?_
  · rw [V154]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m155 s155 H155 M155 K155
  have C155 := progress C154 he lim154 M155
  have lim155 : 0+8 ≤ extent a 1 := by unfold extent;rw [hs];decide
  refine putStep ha H155 (readAt 5 11 0) (by decide) (by decide) (by decide)
    (decode620 _ H155.board) rfl 5 (by decide) _ _
    (loadField ha H155 5 11 0 (a.extra+0) (by rw [ptr1 ha H155];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim155) (by simp [Nat.add_mod,he.extraAligned])
      (by rw [show addr (a.extra+0) = addr a.extra + addr 0 from BitVec.ofNat_add ..];exact ha.2.2.2.1.offset (by decide : 0+8 ≤ 32))
      (fun _ => inInput _ _ lim155) _ (readSame he C155 _ _ lim155)) _ ?_
  intro m156 s156 H156 M156 V156 _
  have C156 : Copied m a 76 s156.mem := M156.symm ▸ C155
  have lim156 : 76 < slots a.stage := by rw [hs];decide
  refine storeStep ha H156 5 12 608 (by decide) (by decide) (by decide) (decode624 _ H156.board)
    (cell a 76) (by rw [ptrOut ha H156];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim156) (he.wordAligned _) (outWin ha hs lim156)
    (fun _ => inOutput lim156) (addr (field m a 76)) ?_ _ ?_
  · rw [V156]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m157 s157 H157 M157 K157
  have C157 := progress C156 he lim156 M157
  have lim157 : 8+8 ≤ extent a 1 := by unfold extent;rw [hs];decide
  refine putStep ha H157 (readAt 5 11 8) (by decide) (by decide) (by decide)
    (decode628 _ H157.board) rfl 5 (by decide) _ _
    (loadField ha H157 5 11 8 (a.extra+8) (by rw [ptr1 ha H157];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim157) (by simp [Nat.add_mod,he.extraAligned])
      (by rw [show addr (a.extra+8) = addr a.extra + addr 8 from BitVec.ofNat_add ..];exact ha.2.2.2.1.offset (by decide : 8+8 ≤ 32))
      (fun _ => inInput _ _ lim157) _ (readSame he C157 _ _ lim157)) _ ?_
  intro m158 s158 H158 M158 V158 _
  have C158 : Copied m a 77 s158.mem := M158.symm ▸ C157
  have lim158 : 77 < slots a.stage := by rw [hs];decide
  refine storeStep ha H158 5 12 616 (by decide) (by decide) (by decide) (decode632 _ H158.board)
    (cell a 77) (by rw [ptrOut ha H158];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim158) (he.wordAligned _) (outWin ha hs lim158)
    (fun _ => inOutput lim158) (addr (field m a 77)) ?_ _ ?_
  · rw [V158]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m159 s159 H159 M159 K159
  have C159 := progress C158 he lim158 M159
  have lim159 : 16+8 ≤ extent a 1 := by unfold extent;rw [hs];decide
  refine putStep ha H159 (readAt 5 11 16) (by decide) (by decide) (by decide)
    (decode636 _ H159.board) rfl 5 (by decide) _ _
    (loadField ha H159 5 11 16 (a.extra+16) (by rw [ptr1 ha H159];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim159) (by simp [Nat.add_mod,he.extraAligned])
      (by rw [show addr (a.extra+16) = addr a.extra + addr 16 from BitVec.ofNat_add ..];exact ha.2.2.2.1.offset (by decide : 16+8 ≤ 32))
      (fun _ => inInput _ _ lim159) _ (readSame he C159 _ _ lim159)) _ ?_
  intro m160 s160 H160 M160 V160 _
  have C160 : Copied m a 78 s160.mem := M160.symm ▸ C159
  have lim160 : 78 < slots a.stage := by rw [hs];decide
  refine storeStep ha H160 5 12 624 (by decide) (by decide) (by decide) (decode640 _ H160.board)
    (cell a 78) (by rw [ptrOut ha H160];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim160) (he.wordAligned _) (outWin ha hs lim160)
    (fun _ => inOutput lim160) (addr (field m a 78)) ?_ _ ?_
  · rw [V160]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m161 s161 H161 M161 K161
  have C161 := progress C160 he lim160 M161
  have lim161 : 24+8 ≤ extent a 1 := by unfold extent;rw [hs];decide
  refine putStep ha H161 (readAt 5 11 24) (by decide) (by decide) (by decide)
    (decode644 _ H161.board) rfl 5 (by decide) _ _
    (loadField ha H161 5 11 24 (a.extra+24) (by rw [ptr1 ha H161];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim161) (by simp [Nat.add_mod,he.extraAligned])
      (by rw [show addr (a.extra+24) = addr a.extra + addr 24 from BitVec.ofNat_add ..];exact ha.2.2.2.1.offset (by decide : 24+8 ≤ 32))
      (fun _ => inInput _ _ lim161) _ (readSame he C161 _ _ lim161)) _ ?_
  intro m162 s162 H162 M162 V162 _
  have C162 : Copied m a 79 s162.mem := M162.symm ▸ C161
  have lim162 : 79 < slots a.stage := by rw [hs];decide
  refine storeStep ha H162 5 12 632 (by decide) (by decide) (by decide) (decode648 _ H162.board)
    (cell a 79) (by rw [ptrOut ha H162];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim162) (he.wordAligned _) (outWin ha hs lim162)
    (fun _ => inOutput lim162) (addr (field m a 79)) ?_ _ ?_
  · rw [V162]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m163 s163 H163 M163 K163
  have C163 := progress C162 he lim162 M163
  exact finish0 ha H163 (Copied.finish (a := a) (m := m) (by rw [hs];exact C163)).1

private theorem part128 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {m128 : SailMachine} {s128 : CPU} (H128 : Ready e m a 512 m128 s128) (C128 : Copied m a 62 s128.mem) :
    Runs e m a m128 s128 ((footprint e m a).drop 128) := by
  have lim128 : 496+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H128 (readAt 5 10 496) (by decide) (by decide) (by decide)
    (decode512 _ H128.board) rfl 5 (by decide) _ _
    (loadField ha H128 5 10 496 (a.pre+496) (by rw [ptr0 ha H128];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim128) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+496) = addr a.pre + addr 496 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 496+8 ≤ 592))
      (fun _ => inInput _ _ lim128) _ (readSame he C128 _ _ lim128)) _ ?_
  intro m129 s129 H129 M129 V129 _
  have C129 : Copied m a 62 s129.mem := M129.symm ▸ C128
  have lim129 : 62 < slots a.stage := by rw [hs];decide
  refine storeStep ha H129 5 12 496 (by decide) (by decide) (by decide) (decode516 _ H129.board)
    (cell a 62) (by rw [ptrOut ha H129];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim129) (he.wordAligned _) (outWin ha hs lim129)
    (fun _ => inOutput lim129) (addr (field m a 62)) ?_ _ ?_
  · rw [V129]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m130 s130 H130 M130 K130
  have C130 := progress C129 he lim129 M130
  have lim130 : 504+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H130 (readAt 5 10 504) (by decide) (by decide) (by decide)
    (decode520 _ H130.board) rfl 5 (by decide) _ _
    (loadField ha H130 5 10 504 (a.pre+504) (by rw [ptr0 ha H130];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim130) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+504) = addr a.pre + addr 504 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 504+8 ≤ 592))
      (fun _ => inInput _ _ lim130) _ (readSame he C130 _ _ lim130)) _ ?_
  intro m131 s131 H131 M131 V131 _
  have C131 : Copied m a 63 s131.mem := M131.symm ▸ C130
  have lim131 : 63 < slots a.stage := by rw [hs];decide
  refine storeStep ha H131 5 12 504 (by decide) (by decide) (by decide) (decode524 _ H131.board)
    (cell a 63) (by rw [ptrOut ha H131];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim131) (he.wordAligned _) (outWin ha hs lim131)
    (fun _ => inOutput lim131) (addr (field m a 63)) ?_ _ ?_
  · rw [V131]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m132 s132 H132 M132 K132
  have C132 := progress C131 he lim131 M132
  have lim132 : 512+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H132 (readAt 5 10 512) (by decide) (by decide) (by decide)
    (decode528 _ H132.board) rfl 5 (by decide) _ _
    (loadField ha H132 5 10 512 (a.pre+512) (by rw [ptr0 ha H132];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim132) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+512) = addr a.pre + addr 512 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 512+8 ≤ 592))
      (fun _ => inInput _ _ lim132) _ (readSame he C132 _ _ lim132)) _ ?_
  intro m133 s133 H133 M133 V133 _
  have C133 : Copied m a 64 s133.mem := M133.symm ▸ C132
  have lim133 : 64 < slots a.stage := by rw [hs];decide
  refine storeStep ha H133 5 12 512 (by decide) (by decide) (by decide) (decode532 _ H133.board)
    (cell a 64) (by rw [ptrOut ha H133];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim133) (he.wordAligned _) (outWin ha hs lim133)
    (fun _ => inOutput lim133) (addr (field m a 64)) ?_ _ ?_
  · rw [V133]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m134 s134 H134 M134 K134
  have C134 := progress C133 he lim133 M134
  have lim134 : 520+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H134 (readAt 5 10 520) (by decide) (by decide) (by decide)
    (decode536 _ H134.board) rfl 5 (by decide) _ _
    (loadField ha H134 5 10 520 (a.pre+520) (by rw [ptr0 ha H134];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim134) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+520) = addr a.pre + addr 520 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 520+8 ≤ 592))
      (fun _ => inInput _ _ lim134) _ (readSame he C134 _ _ lim134)) _ ?_
  intro m135 s135 H135 M135 V135 _
  have C135 : Copied m a 65 s135.mem := M135.symm ▸ C134
  have lim135 : 65 < slots a.stage := by rw [hs];decide
  refine storeStep ha H135 5 12 520 (by decide) (by decide) (by decide) (decode540 _ H135.board)
    (cell a 65) (by rw [ptrOut ha H135];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim135) (he.wordAligned _) (outWin ha hs lim135)
    (fun _ => inOutput lim135) (addr (field m a 65)) ?_ _ ?_
  · rw [V135]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m136 s136 H136 M136 K136
  have C136 := progress C135 he lim135 M136
  have lim136 : 528+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H136 (readAt 5 10 528) (by decide) (by decide) (by decide)
    (decode544 _ H136.board) rfl 5 (by decide) _ _
    (loadField ha H136 5 10 528 (a.pre+528) (by rw [ptr0 ha H136];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim136) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+528) = addr a.pre + addr 528 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 528+8 ≤ 592))
      (fun _ => inInput _ _ lim136) _ (readSame he C136 _ _ lim136)) _ ?_
  intro m137 s137 H137 M137 V137 _
  have C137 : Copied m a 66 s137.mem := M137.symm ▸ C136
  have lim137 : 66 < slots a.stage := by rw [hs];decide
  refine storeStep ha H137 5 12 528 (by decide) (by decide) (by decide) (decode548 _ H137.board)
    (cell a 66) (by rw [ptrOut ha H137];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim137) (he.wordAligned _) (outWin ha hs lim137)
    (fun _ => inOutput lim137) (addr (field m a 66)) ?_ _ ?_
  · rw [V137]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m138 s138 H138 M138 K138
  have C138 := progress C137 he lim137 M138
  have lim138 : 536+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H138 (readAt 5 10 536) (by decide) (by decide) (by decide)
    (decode552 _ H138.board) rfl 5 (by decide) _ _
    (loadField ha H138 5 10 536 (a.pre+536) (by rw [ptr0 ha H138];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim138) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+536) = addr a.pre + addr 536 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 536+8 ≤ 592))
      (fun _ => inInput _ _ lim138) _ (readSame he C138 _ _ lim138)) _ ?_
  intro m139 s139 H139 M139 V139 _
  have C139 : Copied m a 67 s139.mem := M139.symm ▸ C138
  have lim139 : 67 < slots a.stage := by rw [hs];decide
  refine storeStep ha H139 5 12 536 (by decide) (by decide) (by decide) (decode556 _ H139.board)
    (cell a 67) (by rw [ptrOut ha H139];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim139) (he.wordAligned _) (outWin ha hs lim139)
    (fun _ => inOutput lim139) (addr (field m a 67)) ?_ _ ?_
  · rw [V139]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m140 s140 H140 M140 K140
  have C140 := progress C139 he lim139 M140
  have lim140 : 544+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H140 (readAt 5 10 544) (by decide) (by decide) (by decide)
    (decode560 _ H140.board) rfl 5 (by decide) _ _
    (loadField ha H140 5 10 544 (a.pre+544) (by rw [ptr0 ha H140];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim140) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+544) = addr a.pre + addr 544 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 544+8 ≤ 592))
      (fun _ => inInput _ _ lim140) _ (readSame he C140 _ _ lim140)) _ ?_
  intro m141 s141 H141 M141 V141 _
  have C141 : Copied m a 68 s141.mem := M141.symm ▸ C140
  have lim141 : 68 < slots a.stage := by rw [hs];decide
  refine storeStep ha H141 5 12 544 (by decide) (by decide) (by decide) (decode564 _ H141.board)
    (cell a 68) (by rw [ptrOut ha H141];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim141) (he.wordAligned _) (outWin ha hs lim141)
    (fun _ => inOutput lim141) (addr (field m a 68)) ?_ _ ?_
  · rw [V141]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m142 s142 H142 M142 K142
  have C142 := progress C141 he lim141 M142
  have lim142 : 552+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H142 (readAt 5 10 552) (by decide) (by decide) (by decide)
    (decode568 _ H142.board) rfl 5 (by decide) _ _
    (loadField ha H142 5 10 552 (a.pre+552) (by rw [ptr0 ha H142];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim142) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+552) = addr a.pre + addr 552 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 552+8 ≤ 592))
      (fun _ => inInput _ _ lim142) _ (readSame he C142 _ _ lim142)) _ ?_
  intro m143 s143 H143 M143 V143 _
  have C143 : Copied m a 69 s143.mem := M143.symm ▸ C142
  have lim143 : 69 < slots a.stage := by rw [hs];decide
  refine storeStep ha H143 5 12 552 (by decide) (by decide) (by decide) (decode572 _ H143.board)
    (cell a 69) (by rw [ptrOut ha H143];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim143) (he.wordAligned _) (outWin ha hs lim143)
    (fun _ => inOutput lim143) (addr (field m a 69)) ?_ _ ?_
  · rw [V143]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m144 s144 H144 M144 K144
  have C144 := progress C143 he lim143 M144
  exact part144 ha he hs H144 C144

private theorem part112 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {m112 : SailMachine} {s112 : CPU} (H112 : Ready e m a 448 m112 s112) (C112 : Copied m a 54 s112.mem) :
    Runs e m a m112 s112 ((footprint e m a).drop 112) := by
  have lim112 : 432+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H112 (readAt 5 10 432) (by decide) (by decide) (by decide)
    (decode448 _ H112.board) rfl 5 (by decide) _ _
    (loadField ha H112 5 10 432 (a.pre+432) (by rw [ptr0 ha H112];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim112) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+432) = addr a.pre + addr 432 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 432+8 ≤ 592))
      (fun _ => inInput _ _ lim112) _ (readSame he C112 _ _ lim112)) _ ?_
  intro m113 s113 H113 M113 V113 _
  have C113 : Copied m a 54 s113.mem := M113.symm ▸ C112
  have lim113 : 54 < slots a.stage := by rw [hs];decide
  refine storeStep ha H113 5 12 432 (by decide) (by decide) (by decide) (decode452 _ H113.board)
    (cell a 54) (by rw [ptrOut ha H113];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim113) (he.wordAligned _) (outWin ha hs lim113)
    (fun _ => inOutput lim113) (addr (field m a 54)) ?_ _ ?_
  · rw [V113]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m114 s114 H114 M114 K114
  have C114 := progress C113 he lim113 M114
  have lim114 : 440+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H114 (readAt 5 10 440) (by decide) (by decide) (by decide)
    (decode456 _ H114.board) rfl 5 (by decide) _ _
    (loadField ha H114 5 10 440 (a.pre+440) (by rw [ptr0 ha H114];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim114) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+440) = addr a.pre + addr 440 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 440+8 ≤ 592))
      (fun _ => inInput _ _ lim114) _ (readSame he C114 _ _ lim114)) _ ?_
  intro m115 s115 H115 M115 V115 _
  have C115 : Copied m a 55 s115.mem := M115.symm ▸ C114
  have lim115 : 55 < slots a.stage := by rw [hs];decide
  refine storeStep ha H115 5 12 440 (by decide) (by decide) (by decide) (decode460 _ H115.board)
    (cell a 55) (by rw [ptrOut ha H115];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim115) (he.wordAligned _) (outWin ha hs lim115)
    (fun _ => inOutput lim115) (addr (field m a 55)) ?_ _ ?_
  · rw [V115]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m116 s116 H116 M116 K116
  have C116 := progress C115 he lim115 M116
  refine aluStep ha H116 (addi 5 0 608) (by decide) (by decide) (by decide)
    (decode464 _ H116.board) rfl 5 (by decide) (addr 608)
    (retireAddi _ s116 H116.agree H116.board 5 0 608) ?_ rfl _ ?_
  · rfl
  intro m117 s117 H117 M117 V117 _
  have C117 : Copied m a 56 s117.mem := M117.symm ▸ C116
  have lim117 : 56 < slots a.stage := by rw [hs];decide
  refine storeStep ha H117 5 12 448 (by decide) (by decide) (by decide) (decode468 _ H117.board)
    (cell a 56) (by rw [ptrOut ha H117];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim117) (he.wordAligned _) (outWin ha hs lim117)
    (fun _ => inOutput lim117) (addr (field m a 56)) ?_ _ ?_
  · rw [V117]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m118 s118 H118 M118 K118
  have C118 := progress C117 he lim117 M118
  have lim118 : 456+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H118 (readAt 5 10 456) (by decide) (by decide) (by decide)
    (decode472 _ H118.board) rfl 5 (by decide) _ _
    (loadField ha H118 5 10 456 (a.pre+456) (by rw [ptr0 ha H118];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim118) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+456) = addr a.pre + addr 456 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 456+8 ≤ 592))
      (fun _ => inInput _ _ lim118) _ (readSame he C118 _ _ lim118)) _ ?_
  intro m119 s119 H119 M119 V119 _
  have C119 : Copied m a 57 s119.mem := M119.symm ▸ C118
  have lim119 : 57 < slots a.stage := by rw [hs];decide
  refine storeStep ha H119 5 12 456 (by decide) (by decide) (by decide) (decode476 _ H119.board)
    (cell a 57) (by rw [ptrOut ha H119];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim119) (he.wordAligned _) (outWin ha hs lim119)
    (fun _ => inOutput lim119) (addr (field m a 57)) ?_ _ ?_
  · rw [V119]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m120 s120 H120 M120 K120
  have C120 := progress C119 he lim119 M120
  have lim120 : 464+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H120 (readAt 5 10 464) (by decide) (by decide) (by decide)
    (decode480 _ H120.board) rfl 5 (by decide) _ _
    (loadField ha H120 5 10 464 (a.pre+464) (by rw [ptr0 ha H120];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim120) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+464) = addr a.pre + addr 464 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 464+8 ≤ 592))
      (fun _ => inInput _ _ lim120) _ (readSame he C120 _ _ lim120)) _ ?_
  intro m121 s121 H121 M121 V121 _
  have C121 : Copied m a 58 s121.mem := M121.symm ▸ C120
  have lim121 : 58 < slots a.stage := by rw [hs];decide
  refine storeStep ha H121 5 12 464 (by decide) (by decide) (by decide) (decode484 _ H121.board)
    (cell a 58) (by rw [ptrOut ha H121];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim121) (he.wordAligned _) (outWin ha hs lim121)
    (fun _ => inOutput lim121) (addr (field m a 58)) ?_ _ ?_
  · rw [V121]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m122 s122 H122 M122 K122
  have C122 := progress C121 he lim121 M122
  have lim122 : 472+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H122 (readAt 5 10 472) (by decide) (by decide) (by decide)
    (decode488 _ H122.board) rfl 5 (by decide) _ _
    (loadField ha H122 5 10 472 (a.pre+472) (by rw [ptr0 ha H122];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim122) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+472) = addr a.pre + addr 472 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 472+8 ≤ 592))
      (fun _ => inInput _ _ lim122) _ (readSame he C122 _ _ lim122)) _ ?_
  intro m123 s123 H123 M123 V123 _
  have C123 : Copied m a 59 s123.mem := M123.symm ▸ C122
  have lim123 : 59 < slots a.stage := by rw [hs];decide
  refine storeStep ha H123 5 12 472 (by decide) (by decide) (by decide) (decode492 _ H123.board)
    (cell a 59) (by rw [ptrOut ha H123];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim123) (he.wordAligned _) (outWin ha hs lim123)
    (fun _ => inOutput lim123) (addr (field m a 59)) ?_ _ ?_
  · rw [V123]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m124 s124 H124 M124 K124
  have C124 := progress C123 he lim123 M124
  have lim124 : 480+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H124 (readAt 5 10 480) (by decide) (by decide) (by decide)
    (decode496 _ H124.board) rfl 5 (by decide) _ _
    (loadField ha H124 5 10 480 (a.pre+480) (by rw [ptr0 ha H124];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim124) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+480) = addr a.pre + addr 480 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 480+8 ≤ 592))
      (fun _ => inInput _ _ lim124) _ (readSame he C124 _ _ lim124)) _ ?_
  intro m125 s125 H125 M125 V125 _
  have C125 : Copied m a 60 s125.mem := M125.symm ▸ C124
  have lim125 : 60 < slots a.stage := by rw [hs];decide
  refine storeStep ha H125 5 12 480 (by decide) (by decide) (by decide) (decode500 _ H125.board)
    (cell a 60) (by rw [ptrOut ha H125];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim125) (he.wordAligned _) (outWin ha hs lim125)
    (fun _ => inOutput lim125) (addr (field m a 60)) ?_ _ ?_
  · rw [V125]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m126 s126 H126 M126 K126
  have C126 := progress C125 he lim125 M126
  have lim126 : 488+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H126 (readAt 5 10 488) (by decide) (by decide) (by decide)
    (decode504 _ H126.board) rfl 5 (by decide) _ _
    (loadField ha H126 5 10 488 (a.pre+488) (by rw [ptr0 ha H126];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim126) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+488) = addr a.pre + addr 488 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 488+8 ≤ 592))
      (fun _ => inInput _ _ lim126) _ (readSame he C126 _ _ lim126)) _ ?_
  intro m127 s127 H127 M127 V127 _
  have C127 : Copied m a 61 s127.mem := M127.symm ▸ C126
  have lim127 : 61 < slots a.stage := by rw [hs];decide
  refine storeStep ha H127 5 12 488 (by decide) (by decide) (by decide) (decode508 _ H127.board)
    (cell a 61) (by rw [ptrOut ha H127];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim127) (he.wordAligned _) (outWin ha hs lim127)
    (fun _ => inOutput lim127) (addr (field m a 61)) ?_ _ ?_
  · rw [V127]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m128 s128 H128 M128 K128
  have C128 := progress C127 he lim127 M128
  exact part128 ha he hs H128 C128

private theorem part96 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {m96 : SailMachine} {s96 : CPU} (H96 : Ready e m a 384 m96 s96) (C96 : Copied m a 47 s96.mem) :
    Runs e m a m96 s96 ((footprint e m a).drop 96) := by
  have lim96 : 376+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H96 (readAt 5 10 376) (by decide) (by decide) (by decide)
    (decode384 _ H96.board) rfl 5 (by decide) _ _
    (loadField ha H96 5 10 376 (a.pre+376) (by rw [ptr0 ha H96];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim96) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+376) = addr a.pre + addr 376 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 376+8 ≤ 592))
      (fun _ => inInput _ _ lim96) _ (readSame he C96 _ _ lim96)) _ ?_
  intro m97 s97 H97 M97 V97 _
  have C97 : Copied m a 47 s97.mem := M97.symm ▸ C96
  have lim97 : 47 < slots a.stage := by rw [hs];decide
  refine storeStep ha H97 5 12 376 (by decide) (by decide) (by decide) (decode388 _ H97.board)
    (cell a 47) (by rw [ptrOut ha H97];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim97) (he.wordAligned _) (outWin ha hs lim97)
    (fun _ => inOutput lim97) (addr (field m a 47)) ?_ _ ?_
  · rw [V97]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m98 s98 H98 M98 K98
  have C98 := progress C97 he lim97 M98
  have lim98 : 384+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H98 (readAt 5 10 384) (by decide) (by decide) (by decide)
    (decode392 _ H98.board) rfl 5 (by decide) _ _
    (loadField ha H98 5 10 384 (a.pre+384) (by rw [ptr0 ha H98];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim98) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+384) = addr a.pre + addr 384 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 384+8 ≤ 592))
      (fun _ => inInput _ _ lim98) _ (readSame he C98 _ _ lim98)) _ ?_
  intro m99 s99 H99 M99 V99 _
  have C99 : Copied m a 48 s99.mem := M99.symm ▸ C98
  have lim99 : 48 < slots a.stage := by rw [hs];decide
  refine storeStep ha H99 5 12 384 (by decide) (by decide) (by decide) (decode396 _ H99.board)
    (cell a 48) (by rw [ptrOut ha H99];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim99) (he.wordAligned _) (outWin ha hs lim99)
    (fun _ => inOutput lim99) (addr (field m a 48)) ?_ _ ?_
  · rw [V99]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m100 s100 H100 M100 K100
  have C100 := progress C99 he lim99 M100
  have lim100 : 392+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H100 (readAt 5 10 392) (by decide) (by decide) (by decide)
    (decode400 _ H100.board) rfl 5 (by decide) _ _
    (loadField ha H100 5 10 392 (a.pre+392) (by rw [ptr0 ha H100];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim100) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+392) = addr a.pre + addr 392 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 392+8 ≤ 592))
      (fun _ => inInput _ _ lim100) _ (readSame he C100 _ _ lim100)) _ ?_
  intro m101 s101 H101 M101 V101 _
  have C101 : Copied m a 49 s101.mem := M101.symm ▸ C100
  have lim101 : 49 < slots a.stage := by rw [hs];decide
  refine storeStep ha H101 5 12 392 (by decide) (by decide) (by decide) (decode404 _ H101.board)
    (cell a 49) (by rw [ptrOut ha H101];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim101) (he.wordAligned _) (outWin ha hs lim101)
    (fun _ => inOutput lim101) (addr (field m a 49)) ?_ _ ?_
  · rw [V101]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m102 s102 H102 M102 K102
  have C102 := progress C101 he lim101 M102
  have lim102 : 400+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H102 (readAt 5 10 400) (by decide) (by decide) (by decide)
    (decode408 _ H102.board) rfl 5 (by decide) _ _
    (loadField ha H102 5 10 400 (a.pre+400) (by rw [ptr0 ha H102];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim102) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+400) = addr a.pre + addr 400 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 400+8 ≤ 592))
      (fun _ => inInput _ _ lim102) _ (readSame he C102 _ _ lim102)) _ ?_
  intro m103 s103 H103 M103 V103 _
  have C103 : Copied m a 50 s103.mem := M103.symm ▸ C102
  have lim103 : 50 < slots a.stage := by rw [hs];decide
  refine storeStep ha H103 5 12 400 (by decide) (by decide) (by decide) (decode412 _ H103.board)
    (cell a 50) (by rw [ptrOut ha H103];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim103) (he.wordAligned _) (outWin ha hs lim103)
    (fun _ => inOutput lim103) (addr (field m a 50)) ?_ _ ?_
  · rw [V103]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m104 s104 H104 M104 K104
  have C104 := progress C103 he lim103 M104
  have lim104 : 408+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H104 (readAt 5 10 408) (by decide) (by decide) (by decide)
    (decode416 _ H104.board) rfl 5 (by decide) _ _
    (loadField ha H104 5 10 408 (a.pre+408) (by rw [ptr0 ha H104];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim104) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+408) = addr a.pre + addr 408 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 408+8 ≤ 592))
      (fun _ => inInput _ _ lim104) _ (readSame he C104 _ _ lim104)) _ ?_
  intro m105 s105 H105 M105 V105 _
  have C105 : Copied m a 51 s105.mem := M105.symm ▸ C104
  refine aluStep ha H105 (shift 5 5 32 .SLLI) (by decide) (by decide) (by decide)
    (decode420 _ H105.board) rfl 5 (by decide) (addr (u64At m (a.pre+408)) <<< (32 : Nat))
    (retireSll _ s105 H105.agree H105.board 5 5 32) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s105 4) 5 (s105.reg 5 <<< (32 : Nat)) = _
    apply congrArg (cpuPut (cpuAdvance s105 4) 5)
    rw [V105] <;> rfl
  intro m106 s106 H106 M106 V106 _
  have C106 : Copied m a 51 s106.mem := M106.symm ▸ C105
  refine aluStep ha H106 (shift 5 5 32 .SRLI) (by decide) (by decide) (by decide)
    (decode424 _ H106.board) rfl 5 (by decide) (addr (clean (u64At m (a.pre+408))))
    (retireSrl _ s106 H106.agree H106.board 5 5 32) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s106 4) 5 (s106.reg 5 >>> (32 : Nat)) = _
    apply congrArg (cpuPut (cpuAdvance s106 4) 5)
    rw [V106];exact cleanWord _
  intro m107 s107 H107 M107 V107 _
  have C107 : Copied m a 51 s107.mem := M107.symm ▸ C106
  have lim107 : 51 < slots a.stage := by rw [hs];decide
  refine storeStep ha H107 5 12 408 (by decide) (by decide) (by decide) (decode428 _ H107.board)
    (cell a 51) (by rw [ptrOut ha H107];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim107) (he.wordAligned _) (outWin ha hs lim107)
    (fun _ => inOutput lim107) (addr (field m a 51)) ?_ _ ?_
  · rw [V107]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m108 s108 H108 M108 K108
  have C108 := progress C107 he lim107 M108
  have lim108 : 416+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H108 (readAt 5 10 416) (by decide) (by decide) (by decide)
    (decode432 _ H108.board) rfl 5 (by decide) _ _
    (loadField ha H108 5 10 416 (a.pre+416) (by rw [ptr0 ha H108];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim108) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+416) = addr a.pre + addr 416 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 416+8 ≤ 592))
      (fun _ => inInput _ _ lim108) _ (readSame he C108 _ _ lim108)) _ ?_
  intro m109 s109 H109 M109 V109 _
  have C109 : Copied m a 52 s109.mem := M109.symm ▸ C108
  have lim109 : 52 < slots a.stage := by rw [hs];decide
  refine storeStep ha H109 5 12 416 (by decide) (by decide) (by decide) (decode436 _ H109.board)
    (cell a 52) (by rw [ptrOut ha H109];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim109) (he.wordAligned _) (outWin ha hs lim109)
    (fun _ => inOutput lim109) (addr (field m a 52)) ?_ _ ?_
  · rw [V109]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m110 s110 H110 M110 K110
  have C110 := progress C109 he lim109 M110
  have lim110 : 424+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H110 (readAt 5 10 424) (by decide) (by decide) (by decide)
    (decode440 _ H110.board) rfl 5 (by decide) _ _
    (loadField ha H110 5 10 424 (a.pre+424) (by rw [ptr0 ha H110];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim110) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+424) = addr a.pre + addr 424 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 424+8 ≤ 592))
      (fun _ => inInput _ _ lim110) _ (readSame he C110 _ _ lim110)) _ ?_
  intro m111 s111 H111 M111 V111 _
  have C111 : Copied m a 53 s111.mem := M111.symm ▸ C110
  have lim111 : 53 < slots a.stage := by rw [hs];decide
  refine storeStep ha H111 5 12 424 (by decide) (by decide) (by decide) (decode444 _ H111.board)
    (cell a 53) (by rw [ptrOut ha H111];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim111) (he.wordAligned _) (outWin ha hs lim111)
    (fun _ => inOutput lim111) (addr (field m a 53)) ?_ _ ?_
  · rw [V111]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m112 s112 H112 M112 K112
  have C112 := progress C111 he lim111 M112
  exact part112 ha he hs H112 C112

private theorem part80 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {m80 : SailMachine} {s80 : CPU} (H80 : Ready e m a 320 m80 s80) (C80 : Copied m a 39 s80.mem) :
    Runs e m a m80 s80 ((footprint e m a).drop 80) := by
  have lim80 : 312+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H80 (readAt 5 10 312) (by decide) (by decide) (by decide)
    (decode320 _ H80.board) rfl 5 (by decide) _ _
    (loadField ha H80 5 10 312 (a.pre+312) (by rw [ptr0 ha H80];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim80) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+312) = addr a.pre + addr 312 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 312+8 ≤ 592))
      (fun _ => inInput _ _ lim80) _ (readSame he C80 _ _ lim80)) _ ?_
  intro m81 s81 H81 M81 V81 _
  have C81 : Copied m a 39 s81.mem := M81.symm ▸ C80
  have lim81 : 39 < slots a.stage := by rw [hs];decide
  refine storeStep ha H81 5 12 312 (by decide) (by decide) (by decide) (decode324 _ H81.board)
    (cell a 39) (by rw [ptrOut ha H81];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim81) (he.wordAligned _) (outWin ha hs lim81)
    (fun _ => inOutput lim81) (addr (field m a 39)) ?_ _ ?_
  · rw [V81]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m82 s82 H82 M82 K82
  have C82 := progress C81 he lim81 M82
  have lim82 : 320+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H82 (readAt 5 10 320) (by decide) (by decide) (by decide)
    (decode328 _ H82.board) rfl 5 (by decide) _ _
    (loadField ha H82 5 10 320 (a.pre+320) (by rw [ptr0 ha H82];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim82) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+320) = addr a.pre + addr 320 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 320+8 ≤ 592))
      (fun _ => inInput _ _ lim82) _ (readSame he C82 _ _ lim82)) _ ?_
  intro m83 s83 H83 M83 V83 _
  have C83 : Copied m a 40 s83.mem := M83.symm ▸ C82
  have lim83 : 40 < slots a.stage := by rw [hs];decide
  refine storeStep ha H83 5 12 320 (by decide) (by decide) (by decide) (decode332 _ H83.board)
    (cell a 40) (by rw [ptrOut ha H83];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim83) (he.wordAligned _) (outWin ha hs lim83)
    (fun _ => inOutput lim83) (addr (field m a 40)) ?_ _ ?_
  · rw [V83]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m84 s84 H84 M84 K84
  have C84 := progress C83 he lim83 M84
  have lim84 : 328+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H84 (readAt 5 10 328) (by decide) (by decide) (by decide)
    (decode336 _ H84.board) rfl 5 (by decide) _ _
    (loadField ha H84 5 10 328 (a.pre+328) (by rw [ptr0 ha H84];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim84) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+328) = addr a.pre + addr 328 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 328+8 ≤ 592))
      (fun _ => inInput _ _ lim84) _ (readSame he C84 _ _ lim84)) _ ?_
  intro m85 s85 H85 M85 V85 _
  have C85 : Copied m a 41 s85.mem := M85.symm ▸ C84
  have lim85 : 41 < slots a.stage := by rw [hs];decide
  refine storeStep ha H85 5 12 328 (by decide) (by decide) (by decide) (decode340 _ H85.board)
    (cell a 41) (by rw [ptrOut ha H85];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim85) (he.wordAligned _) (outWin ha hs lim85)
    (fun _ => inOutput lim85) (addr (field m a 41)) ?_ _ ?_
  · rw [V85]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m86 s86 H86 M86 K86
  have C86 := progress C85 he lim85 M86
  have lim86 : 336+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H86 (readAt 5 10 336) (by decide) (by decide) (by decide)
    (decode344 _ H86.board) rfl 5 (by decide) _ _
    (loadField ha H86 5 10 336 (a.pre+336) (by rw [ptr0 ha H86];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim86) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+336) = addr a.pre + addr 336 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 336+8 ≤ 592))
      (fun _ => inInput _ _ lim86) _ (readSame he C86 _ _ lim86)) _ ?_
  intro m87 s87 H87 M87 V87 _
  have C87 : Copied m a 42 s87.mem := M87.symm ▸ C86
  have lim87 : 42 < slots a.stage := by rw [hs];decide
  refine storeStep ha H87 5 12 336 (by decide) (by decide) (by decide) (decode348 _ H87.board)
    (cell a 42) (by rw [ptrOut ha H87];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim87) (he.wordAligned _) (outWin ha hs lim87)
    (fun _ => inOutput lim87) (addr (field m a 42)) ?_ _ ?_
  · rw [V87]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m88 s88 H88 M88 K88
  have C88 := progress C87 he lim87 M88
  have lim88 : 344+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H88 (readAt 5 10 344) (by decide) (by decide) (by decide)
    (decode352 _ H88.board) rfl 5 (by decide) _ _
    (loadField ha H88 5 10 344 (a.pre+344) (by rw [ptr0 ha H88];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim88) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+344) = addr a.pre + addr 344 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 344+8 ≤ 592))
      (fun _ => inInput _ _ lim88) _ (readSame he C88 _ _ lim88)) _ ?_
  intro m89 s89 H89 M89 V89 _
  have C89 : Copied m a 43 s89.mem := M89.symm ▸ C88
  have lim89 : 43 < slots a.stage := by rw [hs];decide
  refine storeStep ha H89 5 12 344 (by decide) (by decide) (by decide) (decode356 _ H89.board)
    (cell a 43) (by rw [ptrOut ha H89];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim89) (he.wordAligned _) (outWin ha hs lim89)
    (fun _ => inOutput lim89) (addr (field m a 43)) ?_ _ ?_
  · rw [V89]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m90 s90 H90 M90 K90
  have C90 := progress C89 he lim89 M90
  have lim90 : 352+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H90 (readAt 5 10 352) (by decide) (by decide) (by decide)
    (decode360 _ H90.board) rfl 5 (by decide) _ _
    (loadField ha H90 5 10 352 (a.pre+352) (by rw [ptr0 ha H90];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim90) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+352) = addr a.pre + addr 352 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 352+8 ≤ 592))
      (fun _ => inInput _ _ lim90) _ (readSame he C90 _ _ lim90)) _ ?_
  intro m91 s91 H91 M91 V91 _
  have C91 : Copied m a 44 s91.mem := M91.symm ▸ C90
  have lim91 : 44 < slots a.stage := by rw [hs];decide
  refine storeStep ha H91 5 12 352 (by decide) (by decide) (by decide) (decode364 _ H91.board)
    (cell a 44) (by rw [ptrOut ha H91];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim91) (he.wordAligned _) (outWin ha hs lim91)
    (fun _ => inOutput lim91) (addr (field m a 44)) ?_ _ ?_
  · rw [V91]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m92 s92 H92 M92 K92
  have C92 := progress C91 he lim91 M92
  have lim92 : 360+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H92 (readAt 5 10 360) (by decide) (by decide) (by decide)
    (decode368 _ H92.board) rfl 5 (by decide) _ _
    (loadField ha H92 5 10 360 (a.pre+360) (by rw [ptr0 ha H92];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim92) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+360) = addr a.pre + addr 360 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 360+8 ≤ 592))
      (fun _ => inInput _ _ lim92) _ (readSame he C92 _ _ lim92)) _ ?_
  intro m93 s93 H93 M93 V93 _
  have C93 : Copied m a 45 s93.mem := M93.symm ▸ C92
  have lim93 : 45 < slots a.stage := by rw [hs];decide
  refine storeStep ha H93 5 12 360 (by decide) (by decide) (by decide) (decode372 _ H93.board)
    (cell a 45) (by rw [ptrOut ha H93];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim93) (he.wordAligned _) (outWin ha hs lim93)
    (fun _ => inOutput lim93) (addr (field m a 45)) ?_ _ ?_
  · rw [V93]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m94 s94 H94 M94 K94
  have C94 := progress C93 he lim93 M94
  have lim94 : 368+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H94 (readAt 5 10 368) (by decide) (by decide) (by decide)
    (decode376 _ H94.board) rfl 5 (by decide) _ _
    (loadField ha H94 5 10 368 (a.pre+368) (by rw [ptr0 ha H94];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim94) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+368) = addr a.pre + addr 368 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 368+8 ≤ 592))
      (fun _ => inInput _ _ lim94) _ (readSame he C94 _ _ lim94)) _ ?_
  intro m95 s95 H95 M95 V95 _
  have C95 : Copied m a 46 s95.mem := M95.symm ▸ C94
  have lim95 : 46 < slots a.stage := by rw [hs];decide
  refine storeStep ha H95 5 12 368 (by decide) (by decide) (by decide) (decode380 _ H95.board)
    (cell a 46) (by rw [ptrOut ha H95];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim95) (he.wordAligned _) (outWin ha hs lim95)
    (fun _ => inOutput lim95) (addr (field m a 46)) ?_ _ ?_
  · rw [V95]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m96 s96 H96 M96 K96
  have C96 := progress C95 he lim95 M96
  exact part96 ha he hs H96 C96

private theorem part64 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {m64 : SailMachine} {s64 : CPU} (H64 : Ready e m a 256 m64 s64) (C64 : Copied m a 31 s64.mem) :
    Runs e m a m64 s64 ((footprint e m a).drop 64) := by
  have lim64 : 248+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H64 (readAt 5 10 248) (by decide) (by decide) (by decide)
    (decode256 _ H64.board) rfl 5 (by decide) _ _
    (loadField ha H64 5 10 248 (a.pre+248) (by rw [ptr0 ha H64];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim64) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+248) = addr a.pre + addr 248 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 248+8 ≤ 592))
      (fun _ => inInput _ _ lim64) _ (readSame he C64 _ _ lim64)) _ ?_
  intro m65 s65 H65 M65 V65 _
  have C65 : Copied m a 31 s65.mem := M65.symm ▸ C64
  have lim65 : 31 < slots a.stage := by rw [hs];decide
  refine storeStep ha H65 5 12 248 (by decide) (by decide) (by decide) (decode260 _ H65.board)
    (cell a 31) (by rw [ptrOut ha H65];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim65) (he.wordAligned _) (outWin ha hs lim65)
    (fun _ => inOutput lim65) (addr (field m a 31)) ?_ _ ?_
  · rw [V65]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m66 s66 H66 M66 K66
  have C66 := progress C65 he lim65 M66
  have lim66 : 256+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H66 (readAt 5 10 256) (by decide) (by decide) (by decide)
    (decode264 _ H66.board) rfl 5 (by decide) _ _
    (loadField ha H66 5 10 256 (a.pre+256) (by rw [ptr0 ha H66];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim66) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+256) = addr a.pre + addr 256 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 256+8 ≤ 592))
      (fun _ => inInput _ _ lim66) _ (readSame he C66 _ _ lim66)) _ ?_
  intro m67 s67 H67 M67 V67 _
  have C67 : Copied m a 32 s67.mem := M67.symm ▸ C66
  have lim67 : 32 < slots a.stage := by rw [hs];decide
  refine storeStep ha H67 5 12 256 (by decide) (by decide) (by decide) (decode268 _ H67.board)
    (cell a 32) (by rw [ptrOut ha H67];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim67) (he.wordAligned _) (outWin ha hs lim67)
    (fun _ => inOutput lim67) (addr (field m a 32)) ?_ _ ?_
  · rw [V67]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m68 s68 H68 M68 K68
  have C68 := progress C67 he lim67 M68
  have lim68 : 264+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H68 (readAt 5 10 264) (by decide) (by decide) (by decide)
    (decode272 _ H68.board) rfl 5 (by decide) _ _
    (loadField ha H68 5 10 264 (a.pre+264) (by rw [ptr0 ha H68];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim68) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+264) = addr a.pre + addr 264 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 264+8 ≤ 592))
      (fun _ => inInput _ _ lim68) _ (readSame he C68 _ _ lim68)) _ ?_
  intro m69 s69 H69 M69 V69 _
  have C69 : Copied m a 33 s69.mem := M69.symm ▸ C68
  have lim69 : 33 < slots a.stage := by rw [hs];decide
  refine storeStep ha H69 5 12 264 (by decide) (by decide) (by decide) (decode276 _ H69.board)
    (cell a 33) (by rw [ptrOut ha H69];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim69) (he.wordAligned _) (outWin ha hs lim69)
    (fun _ => inOutput lim69) (addr (field m a 33)) ?_ _ ?_
  · rw [V69]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m70 s70 H70 M70 K70
  have C70 := progress C69 he lim69 M70
  have lim70 : 272+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H70 (readAt 5 10 272) (by decide) (by decide) (by decide)
    (decode280 _ H70.board) rfl 5 (by decide) _ _
    (loadField ha H70 5 10 272 (a.pre+272) (by rw [ptr0 ha H70];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim70) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+272) = addr a.pre + addr 272 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 272+8 ≤ 592))
      (fun _ => inInput _ _ lim70) _ (readSame he C70 _ _ lim70)) _ ?_
  intro m71 s71 H71 M71 V71 _
  have C71 : Copied m a 34 s71.mem := M71.symm ▸ C70
  have lim71 : 34 < slots a.stage := by rw [hs];decide
  refine storeStep ha H71 5 12 272 (by decide) (by decide) (by decide) (decode284 _ H71.board)
    (cell a 34) (by rw [ptrOut ha H71];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim71) (he.wordAligned _) (outWin ha hs lim71)
    (fun _ => inOutput lim71) (addr (field m a 34)) ?_ _ ?_
  · rw [V71]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m72 s72 H72 M72 K72
  have C72 := progress C71 he lim71 M72
  have lim72 : 280+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H72 (readAt 5 10 280) (by decide) (by decide) (by decide)
    (decode288 _ H72.board) rfl 5 (by decide) _ _
    (loadField ha H72 5 10 280 (a.pre+280) (by rw [ptr0 ha H72];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim72) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+280) = addr a.pre + addr 280 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 280+8 ≤ 592))
      (fun _ => inInput _ _ lim72) _ (readSame he C72 _ _ lim72)) _ ?_
  intro m73 s73 H73 M73 V73 _
  have C73 : Copied m a 35 s73.mem := M73.symm ▸ C72
  have lim73 : 35 < slots a.stage := by rw [hs];decide
  refine storeStep ha H73 5 12 280 (by decide) (by decide) (by decide) (decode292 _ H73.board)
    (cell a 35) (by rw [ptrOut ha H73];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim73) (he.wordAligned _) (outWin ha hs lim73)
    (fun _ => inOutput lim73) (addr (field m a 35)) ?_ _ ?_
  · rw [V73]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m74 s74 H74 M74 K74
  have C74 := progress C73 he lim73 M74
  have lim74 : 288+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H74 (readAt 5 10 288) (by decide) (by decide) (by decide)
    (decode296 _ H74.board) rfl 5 (by decide) _ _
    (loadField ha H74 5 10 288 (a.pre+288) (by rw [ptr0 ha H74];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim74) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+288) = addr a.pre + addr 288 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 288+8 ≤ 592))
      (fun _ => inInput _ _ lim74) _ (readSame he C74 _ _ lim74)) _ ?_
  intro m75 s75 H75 M75 V75 _
  have C75 : Copied m a 36 s75.mem := M75.symm ▸ C74
  have lim75 : 36 < slots a.stage := by rw [hs];decide
  refine storeStep ha H75 5 12 288 (by decide) (by decide) (by decide) (decode300 _ H75.board)
    (cell a 36) (by rw [ptrOut ha H75];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim75) (he.wordAligned _) (outWin ha hs lim75)
    (fun _ => inOutput lim75) (addr (field m a 36)) ?_ _ ?_
  · rw [V75]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m76 s76 H76 M76 K76
  have C76 := progress C75 he lim75 M76
  have lim76 : 296+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H76 (readAt 5 10 296) (by decide) (by decide) (by decide)
    (decode304 _ H76.board) rfl 5 (by decide) _ _
    (loadField ha H76 5 10 296 (a.pre+296) (by rw [ptr0 ha H76];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim76) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+296) = addr a.pre + addr 296 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 296+8 ≤ 592))
      (fun _ => inInput _ _ lim76) _ (readSame he C76 _ _ lim76)) _ ?_
  intro m77 s77 H77 M77 V77 _
  have C77 : Copied m a 37 s77.mem := M77.symm ▸ C76
  have lim77 : 37 < slots a.stage := by rw [hs];decide
  refine storeStep ha H77 5 12 296 (by decide) (by decide) (by decide) (decode308 _ H77.board)
    (cell a 37) (by rw [ptrOut ha H77];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim77) (he.wordAligned _) (outWin ha hs lim77)
    (fun _ => inOutput lim77) (addr (field m a 37)) ?_ _ ?_
  · rw [V77]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m78 s78 H78 M78 K78
  have C78 := progress C77 he lim77 M78
  have lim78 : 304+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H78 (readAt 5 10 304) (by decide) (by decide) (by decide)
    (decode312 _ H78.board) rfl 5 (by decide) _ _
    (loadField ha H78 5 10 304 (a.pre+304) (by rw [ptr0 ha H78];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim78) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+304) = addr a.pre + addr 304 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 304+8 ≤ 592))
      (fun _ => inInput _ _ lim78) _ (readSame he C78 _ _ lim78)) _ ?_
  intro m79 s79 H79 M79 V79 _
  have C79 : Copied m a 38 s79.mem := M79.symm ▸ C78
  have lim79 : 38 < slots a.stage := by rw [hs];decide
  refine storeStep ha H79 5 12 304 (by decide) (by decide) (by decide) (decode316 _ H79.board)
    (cell a 38) (by rw [ptrOut ha H79];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim79) (he.wordAligned _) (outWin ha hs lim79)
    (fun _ => inOutput lim79) (addr (field m a 38)) ?_ _ ?_
  · rw [V79]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m80 s80 H80 M80 K80
  have C80 := progress C79 he lim79 M80
  exact part80 ha he hs H80 C80

private theorem part48 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {m48 : SailMachine} {s48 : CPU} (H48 : Ready e m a 192 m48 s48) (C48 : Copied m a 23 s48.mem) :
    Runs e m a m48 s48 ((footprint e m a).drop 48) := by
  have lim48 : 184+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H48 (readAt 5 10 184) (by decide) (by decide) (by decide)
    (decode192 _ H48.board) rfl 5 (by decide) _ _
    (loadField ha H48 5 10 184 (a.pre+184) (by rw [ptr0 ha H48];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim48) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+184) = addr a.pre + addr 184 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 184+8 ≤ 592))
      (fun _ => inInput _ _ lim48) _ (readSame he C48 _ _ lim48)) _ ?_
  intro m49 s49 H49 M49 V49 _
  have C49 : Copied m a 23 s49.mem := M49.symm ▸ C48
  have lim49 : 23 < slots a.stage := by rw [hs];decide
  refine storeStep ha H49 5 12 184 (by decide) (by decide) (by decide) (decode196 _ H49.board)
    (cell a 23) (by rw [ptrOut ha H49];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim49) (he.wordAligned _) (outWin ha hs lim49)
    (fun _ => inOutput lim49) (addr (field m a 23)) ?_ _ ?_
  · rw [V49]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m50 s50 H50 M50 K50
  have C50 := progress C49 he lim49 M50
  have lim50 : 192+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H50 (readAt 5 10 192) (by decide) (by decide) (by decide)
    (decode200 _ H50.board) rfl 5 (by decide) _ _
    (loadField ha H50 5 10 192 (a.pre+192) (by rw [ptr0 ha H50];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim50) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+192) = addr a.pre + addr 192 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 192+8 ≤ 592))
      (fun _ => inInput _ _ lim50) _ (readSame he C50 _ _ lim50)) _ ?_
  intro m51 s51 H51 M51 V51 _
  have C51 : Copied m a 24 s51.mem := M51.symm ▸ C50
  have lim51 : 24 < slots a.stage := by rw [hs];decide
  refine storeStep ha H51 5 12 192 (by decide) (by decide) (by decide) (decode204 _ H51.board)
    (cell a 24) (by rw [ptrOut ha H51];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim51) (he.wordAligned _) (outWin ha hs lim51)
    (fun _ => inOutput lim51) (addr (field m a 24)) ?_ _ ?_
  · rw [V51]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m52 s52 H52 M52 K52
  have C52 := progress C51 he lim51 M52
  have lim52 : 200+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H52 (readAt 5 10 200) (by decide) (by decide) (by decide)
    (decode208 _ H52.board) rfl 5 (by decide) _ _
    (loadField ha H52 5 10 200 (a.pre+200) (by rw [ptr0 ha H52];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim52) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+200) = addr a.pre + addr 200 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 200+8 ≤ 592))
      (fun _ => inInput _ _ lim52) _ (readSame he C52 _ _ lim52)) _ ?_
  intro m53 s53 H53 M53 V53 _
  have C53 : Copied m a 25 s53.mem := M53.symm ▸ C52
  have lim53 : 25 < slots a.stage := by rw [hs];decide
  refine storeStep ha H53 5 12 200 (by decide) (by decide) (by decide) (decode212 _ H53.board)
    (cell a 25) (by rw [ptrOut ha H53];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim53) (he.wordAligned _) (outWin ha hs lim53)
    (fun _ => inOutput lim53) (addr (field m a 25)) ?_ _ ?_
  · rw [V53]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m54 s54 H54 M54 K54
  have C54 := progress C53 he lim53 M54
  have lim54 : 208+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H54 (readAt 5 10 208) (by decide) (by decide) (by decide)
    (decode216 _ H54.board) rfl 5 (by decide) _ _
    (loadField ha H54 5 10 208 (a.pre+208) (by rw [ptr0 ha H54];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim54) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+208) = addr a.pre + addr 208 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 208+8 ≤ 592))
      (fun _ => inInput _ _ lim54) _ (readSame he C54 _ _ lim54)) _ ?_
  intro m55 s55 H55 M55 V55 _
  have C55 : Copied m a 26 s55.mem := M55.symm ▸ C54
  have lim55 : 26 < slots a.stage := by rw [hs];decide
  refine storeStep ha H55 5 12 208 (by decide) (by decide) (by decide) (decode220 _ H55.board)
    (cell a 26) (by rw [ptrOut ha H55];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim55) (he.wordAligned _) (outWin ha hs lim55)
    (fun _ => inOutput lim55) (addr (field m a 26)) ?_ _ ?_
  · rw [V55]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m56 s56 H56 M56 K56
  have C56 := progress C55 he lim55 M56
  have lim56 : 216+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H56 (readAt 5 10 216) (by decide) (by decide) (by decide)
    (decode224 _ H56.board) rfl 5 (by decide) _ _
    (loadField ha H56 5 10 216 (a.pre+216) (by rw [ptr0 ha H56];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim56) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+216) = addr a.pre + addr 216 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 216+8 ≤ 592))
      (fun _ => inInput _ _ lim56) _ (readSame he C56 _ _ lim56)) _ ?_
  intro m57 s57 H57 M57 V57 _
  have C57 : Copied m a 27 s57.mem := M57.symm ▸ C56
  have lim57 : 27 < slots a.stage := by rw [hs];decide
  refine storeStep ha H57 5 12 216 (by decide) (by decide) (by decide) (decode228 _ H57.board)
    (cell a 27) (by rw [ptrOut ha H57];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim57) (he.wordAligned _) (outWin ha hs lim57)
    (fun _ => inOutput lim57) (addr (field m a 27)) ?_ _ ?_
  · rw [V57]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m58 s58 H58 M58 K58
  have C58 := progress C57 he lim57 M58
  have lim58 : 224+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H58 (readAt 5 10 224) (by decide) (by decide) (by decide)
    (decode232 _ H58.board) rfl 5 (by decide) _ _
    (loadField ha H58 5 10 224 (a.pre+224) (by rw [ptr0 ha H58];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim58) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+224) = addr a.pre + addr 224 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 224+8 ≤ 592))
      (fun _ => inInput _ _ lim58) _ (readSame he C58 _ _ lim58)) _ ?_
  intro m59 s59 H59 M59 V59 _
  have C59 : Copied m a 28 s59.mem := M59.symm ▸ C58
  have lim59 : 28 < slots a.stage := by rw [hs];decide
  refine storeStep ha H59 5 12 224 (by decide) (by decide) (by decide) (decode236 _ H59.board)
    (cell a 28) (by rw [ptrOut ha H59];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim59) (he.wordAligned _) (outWin ha hs lim59)
    (fun _ => inOutput lim59) (addr (field m a 28)) ?_ _ ?_
  · rw [V59]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m60 s60 H60 M60 K60
  have C60 := progress C59 he lim59 M60
  have lim60 : 232+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H60 (readAt 5 10 232) (by decide) (by decide) (by decide)
    (decode240 _ H60.board) rfl 5 (by decide) _ _
    (loadField ha H60 5 10 232 (a.pre+232) (by rw [ptr0 ha H60];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim60) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+232) = addr a.pre + addr 232 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 232+8 ≤ 592))
      (fun _ => inInput _ _ lim60) _ (readSame he C60 _ _ lim60)) _ ?_
  intro m61 s61 H61 M61 V61 _
  have C61 : Copied m a 29 s61.mem := M61.symm ▸ C60
  have lim61 : 29 < slots a.stage := by rw [hs];decide
  refine storeStep ha H61 5 12 232 (by decide) (by decide) (by decide) (decode244 _ H61.board)
    (cell a 29) (by rw [ptrOut ha H61];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim61) (he.wordAligned _) (outWin ha hs lim61)
    (fun _ => inOutput lim61) (addr (field m a 29)) ?_ _ ?_
  · rw [V61]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m62 s62 H62 M62 K62
  have C62 := progress C61 he lim61 M62
  have lim62 : 240+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H62 (readAt 5 10 240) (by decide) (by decide) (by decide)
    (decode248 _ H62.board) rfl 5 (by decide) _ _
    (loadField ha H62 5 10 240 (a.pre+240) (by rw [ptr0 ha H62];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim62) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+240) = addr a.pre + addr 240 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 240+8 ≤ 592))
      (fun _ => inInput _ _ lim62) _ (readSame he C62 _ _ lim62)) _ ?_
  intro m63 s63 H63 M63 V63 _
  have C63 : Copied m a 30 s63.mem := M63.symm ▸ C62
  have lim63 : 30 < slots a.stage := by rw [hs];decide
  refine storeStep ha H63 5 12 240 (by decide) (by decide) (by decide) (decode252 _ H63.board)
    (cell a 30) (by rw [ptrOut ha H63];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim63) (he.wordAligned _) (outWin ha hs lim63)
    (fun _ => inOutput lim63) (addr (field m a 30)) ?_ _ ?_
  · rw [V63]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m64 s64 H64 M64 K64
  have C64 := progress C63 he lim63 M64
  exact part64 ha he hs H64 C64

private theorem part32 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {m32 : SailMachine} {s32 : CPU} (H32 : Ready e m a 128 m32 s32) (C32 : Copied m a 15 s32.mem) :
    Runs e m a m32 s32 ((footprint e m a).drop 32) := by
  have lim32 : 120+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H32 (readAt 5 10 120) (by decide) (by decide) (by decide)
    (decode128 _ H32.board) rfl 5 (by decide) _ _
    (loadField ha H32 5 10 120 (a.pre+120) (by rw [ptr0 ha H32];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim32) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+120) = addr a.pre + addr 120 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 120+8 ≤ 592))
      (fun _ => inInput _ _ lim32) _ (readSame he C32 _ _ lim32)) _ ?_
  intro m33 s33 H33 M33 V33 _
  have C33 : Copied m a 15 s33.mem := M33.symm ▸ C32
  have lim33 : 15 < slots a.stage := by rw [hs];decide
  refine storeStep ha H33 5 12 120 (by decide) (by decide) (by decide) (decode132 _ H33.board)
    (cell a 15) (by rw [ptrOut ha H33];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim33) (he.wordAligned _) (outWin ha hs lim33)
    (fun _ => inOutput lim33) (addr (field m a 15)) ?_ _ ?_
  · rw [V33]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m34 s34 H34 M34 K34
  have C34 := progress C33 he lim33 M34
  have lim34 : 128+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H34 (readAt 5 10 128) (by decide) (by decide) (by decide)
    (decode136 _ H34.board) rfl 5 (by decide) _ _
    (loadField ha H34 5 10 128 (a.pre+128) (by rw [ptr0 ha H34];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim34) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+128) = addr a.pre + addr 128 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 128+8 ≤ 592))
      (fun _ => inInput _ _ lim34) _ (readSame he C34 _ _ lim34)) _ ?_
  intro m35 s35 H35 M35 V35 _
  have C35 : Copied m a 16 s35.mem := M35.symm ▸ C34
  have lim35 : 16 < slots a.stage := by rw [hs];decide
  refine storeStep ha H35 5 12 128 (by decide) (by decide) (by decide) (decode140 _ H35.board)
    (cell a 16) (by rw [ptrOut ha H35];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim35) (he.wordAligned _) (outWin ha hs lim35)
    (fun _ => inOutput lim35) (addr (field m a 16)) ?_ _ ?_
  · rw [V35]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m36 s36 H36 M36 K36
  have C36 := progress C35 he lim35 M36
  have lim36 : 136+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H36 (readAt 5 10 136) (by decide) (by decide) (by decide)
    (decode144 _ H36.board) rfl 5 (by decide) _ _
    (loadField ha H36 5 10 136 (a.pre+136) (by rw [ptr0 ha H36];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim36) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+136) = addr a.pre + addr 136 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 136+8 ≤ 592))
      (fun _ => inInput _ _ lim36) _ (readSame he C36 _ _ lim36)) _ ?_
  intro m37 s37 H37 M37 V37 _
  have C37 : Copied m a 17 s37.mem := M37.symm ▸ C36
  have lim37 : 17 < slots a.stage := by rw [hs];decide
  refine storeStep ha H37 5 12 136 (by decide) (by decide) (by decide) (decode148 _ H37.board)
    (cell a 17) (by rw [ptrOut ha H37];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim37) (he.wordAligned _) (outWin ha hs lim37)
    (fun _ => inOutput lim37) (addr (field m a 17)) ?_ _ ?_
  · rw [V37]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m38 s38 H38 M38 K38
  have C38 := progress C37 he lim37 M38
  have lim38 : 144+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H38 (readAt 5 10 144) (by decide) (by decide) (by decide)
    (decode152 _ H38.board) rfl 5 (by decide) _ _
    (loadField ha H38 5 10 144 (a.pre+144) (by rw [ptr0 ha H38];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim38) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+144) = addr a.pre + addr 144 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 144+8 ≤ 592))
      (fun _ => inInput _ _ lim38) _ (readSame he C38 _ _ lim38)) _ ?_
  intro m39 s39 H39 M39 V39 _
  have C39 : Copied m a 18 s39.mem := M39.symm ▸ C38
  have lim39 : 18 < slots a.stage := by rw [hs];decide
  refine storeStep ha H39 5 12 144 (by decide) (by decide) (by decide) (decode156 _ H39.board)
    (cell a 18) (by rw [ptrOut ha H39];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim39) (he.wordAligned _) (outWin ha hs lim39)
    (fun _ => inOutput lim39) (addr (field m a 18)) ?_ _ ?_
  · rw [V39]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m40 s40 H40 M40 K40
  have C40 := progress C39 he lim39 M40
  have lim40 : 152+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H40 (readAt 5 10 152) (by decide) (by decide) (by decide)
    (decode160 _ H40.board) rfl 5 (by decide) _ _
    (loadField ha H40 5 10 152 (a.pre+152) (by rw [ptr0 ha H40];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim40) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+152) = addr a.pre + addr 152 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 152+8 ≤ 592))
      (fun _ => inInput _ _ lim40) _ (readSame he C40 _ _ lim40)) _ ?_
  intro m41 s41 H41 M41 V41 _
  have C41 : Copied m a 19 s41.mem := M41.symm ▸ C40
  have lim41 : 19 < slots a.stage := by rw [hs];decide
  refine storeStep ha H41 5 12 152 (by decide) (by decide) (by decide) (decode164 _ H41.board)
    (cell a 19) (by rw [ptrOut ha H41];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim41) (he.wordAligned _) (outWin ha hs lim41)
    (fun _ => inOutput lim41) (addr (field m a 19)) ?_ _ ?_
  · rw [V41]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m42 s42 H42 M42 K42
  have C42 := progress C41 he lim41 M42
  have lim42 : 160+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H42 (readAt 5 10 160) (by decide) (by decide) (by decide)
    (decode168 _ H42.board) rfl 5 (by decide) _ _
    (loadField ha H42 5 10 160 (a.pre+160) (by rw [ptr0 ha H42];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim42) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+160) = addr a.pre + addr 160 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 160+8 ≤ 592))
      (fun _ => inInput _ _ lim42) _ (readSame he C42 _ _ lim42)) _ ?_
  intro m43 s43 H43 M43 V43 _
  have C43 : Copied m a 20 s43.mem := M43.symm ▸ C42
  have lim43 : 20 < slots a.stage := by rw [hs];decide
  refine storeStep ha H43 5 12 160 (by decide) (by decide) (by decide) (decode172 _ H43.board)
    (cell a 20) (by rw [ptrOut ha H43];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim43) (he.wordAligned _) (outWin ha hs lim43)
    (fun _ => inOutput lim43) (addr (field m a 20)) ?_ _ ?_
  · rw [V43]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m44 s44 H44 M44 K44
  have C44 := progress C43 he lim43 M44
  have lim44 : 168+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H44 (readAt 5 10 168) (by decide) (by decide) (by decide)
    (decode176 _ H44.board) rfl 5 (by decide) _ _
    (loadField ha H44 5 10 168 (a.pre+168) (by rw [ptr0 ha H44];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim44) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+168) = addr a.pre + addr 168 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 168+8 ≤ 592))
      (fun _ => inInput _ _ lim44) _ (readSame he C44 _ _ lim44)) _ ?_
  intro m45 s45 H45 M45 V45 _
  have C45 : Copied m a 21 s45.mem := M45.symm ▸ C44
  have lim45 : 21 < slots a.stage := by rw [hs];decide
  refine storeStep ha H45 5 12 168 (by decide) (by decide) (by decide) (decode180 _ H45.board)
    (cell a 21) (by rw [ptrOut ha H45];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim45) (he.wordAligned _) (outWin ha hs lim45)
    (fun _ => inOutput lim45) (addr (field m a 21)) ?_ _ ?_
  · rw [V45]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m46 s46 H46 M46 K46
  have C46 := progress C45 he lim45 M46
  have lim46 : 176+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H46 (readAt 5 10 176) (by decide) (by decide) (by decide)
    (decode184 _ H46.board) rfl 5 (by decide) _ _
    (loadField ha H46 5 10 176 (a.pre+176) (by rw [ptr0 ha H46];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim46) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+176) = addr a.pre + addr 176 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 176+8 ≤ 592))
      (fun _ => inInput _ _ lim46) _ (readSame he C46 _ _ lim46)) _ ?_
  intro m47 s47 H47 M47 V47 _
  have C47 : Copied m a 22 s47.mem := M47.symm ▸ C46
  have lim47 : 22 < slots a.stage := by rw [hs];decide
  refine storeStep ha H47 5 12 176 (by decide) (by decide) (by decide) (decode188 _ H47.board)
    (cell a 22) (by rw [ptrOut ha H47];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim47) (he.wordAligned _) (outWin ha hs lim47)
    (fun _ => inOutput lim47) (addr (field m a 22)) ?_ _ ?_
  · rw [V47]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m48 s48 H48 M48 K48
  have C48 := progress C47 he lim47 M48
  exact part48 ha he hs H48 C48

private theorem part16 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {m16 : SailMachine} {s16 : CPU} (H16 : Ready e m a 64 m16 s16) (C16 : Copied m a 7 s16.mem) :
    Runs e m a m16 s16 ((footprint e m a).drop 16) := by
  have lim16 : 56+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H16 (readAt 5 10 56) (by decide) (by decide) (by decide)
    (decode64 _ H16.board) rfl 5 (by decide) _ _
    (loadField ha H16 5 10 56 (a.pre+56) (by rw [ptr0 ha H16];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim16) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+56) = addr a.pre + addr 56 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 56+8 ≤ 592))
      (fun _ => inInput _ _ lim16) _ (readSame he C16 _ _ lim16)) _ ?_
  intro m17 s17 H17 M17 V17 _
  have C17 : Copied m a 7 s17.mem := M17.symm ▸ C16
  have lim17 : 7 < slots a.stage := by rw [hs];decide
  refine storeStep ha H17 5 12 56 (by decide) (by decide) (by decide) (decode68 _ H17.board)
    (cell a 7) (by rw [ptrOut ha H17];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim17) (he.wordAligned _) (outWin ha hs lim17)
    (fun _ => inOutput lim17) (addr (field m a 7)) ?_ _ ?_
  · rw [V17]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m18 s18 H18 M18 K18
  have C18 := progress C17 he lim17 M18
  have lim18 : 64+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H18 (readAt 5 10 64) (by decide) (by decide) (by decide)
    (decode72 _ H18.board) rfl 5 (by decide) _ _
    (loadField ha H18 5 10 64 (a.pre+64) (by rw [ptr0 ha H18];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim18) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+64) = addr a.pre + addr 64 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 64+8 ≤ 592))
      (fun _ => inInput _ _ lim18) _ (readSame he C18 _ _ lim18)) _ ?_
  intro m19 s19 H19 M19 V19 _
  have C19 : Copied m a 8 s19.mem := M19.symm ▸ C18
  have lim19 : 8 < slots a.stage := by rw [hs];decide
  refine storeStep ha H19 5 12 64 (by decide) (by decide) (by decide) (decode76 _ H19.board)
    (cell a 8) (by rw [ptrOut ha H19];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim19) (he.wordAligned _) (outWin ha hs lim19)
    (fun _ => inOutput lim19) (addr (field m a 8)) ?_ _ ?_
  · rw [V19]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m20 s20 H20 M20 K20
  have C20 := progress C19 he lim19 M20
  have lim20 : 72+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H20 (readAt 5 10 72) (by decide) (by decide) (by decide)
    (decode80 _ H20.board) rfl 5 (by decide) _ _
    (loadField ha H20 5 10 72 (a.pre+72) (by rw [ptr0 ha H20];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim20) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+72) = addr a.pre + addr 72 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 72+8 ≤ 592))
      (fun _ => inInput _ _ lim20) _ (readSame he C20 _ _ lim20)) _ ?_
  intro m21 s21 H21 M21 V21 _
  have C21 : Copied m a 9 s21.mem := M21.symm ▸ C20
  have lim21 : 9 < slots a.stage := by rw [hs];decide
  refine storeStep ha H21 5 12 72 (by decide) (by decide) (by decide) (decode84 _ H21.board)
    (cell a 9) (by rw [ptrOut ha H21];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim21) (he.wordAligned _) (outWin ha hs lim21)
    (fun _ => inOutput lim21) (addr (field m a 9)) ?_ _ ?_
  · rw [V21]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m22 s22 H22 M22 K22
  have C22 := progress C21 he lim21 M22
  have lim22 : 80+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H22 (readAt 5 10 80) (by decide) (by decide) (by decide)
    (decode88 _ H22.board) rfl 5 (by decide) _ _
    (loadField ha H22 5 10 80 (a.pre+80) (by rw [ptr0 ha H22];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim22) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+80) = addr a.pre + addr 80 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 80+8 ≤ 592))
      (fun _ => inInput _ _ lim22) _ (readSame he C22 _ _ lim22)) _ ?_
  intro m23 s23 H23 M23 V23 _
  have C23 : Copied m a 10 s23.mem := M23.symm ▸ C22
  have lim23 : 10 < slots a.stage := by rw [hs];decide
  refine storeStep ha H23 5 12 80 (by decide) (by decide) (by decide) (decode92 _ H23.board)
    (cell a 10) (by rw [ptrOut ha H23];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim23) (he.wordAligned _) (outWin ha hs lim23)
    (fun _ => inOutput lim23) (addr (field m a 10)) ?_ _ ?_
  · rw [V23]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m24 s24 H24 M24 K24
  have C24 := progress C23 he lim23 M24
  have lim24 : 88+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H24 (readAt 5 10 88) (by decide) (by decide) (by decide)
    (decode96 _ H24.board) rfl 5 (by decide) _ _
    (loadField ha H24 5 10 88 (a.pre+88) (by rw [ptr0 ha H24];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim24) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+88) = addr a.pre + addr 88 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 88+8 ≤ 592))
      (fun _ => inInput _ _ lim24) _ (readSame he C24 _ _ lim24)) _ ?_
  intro m25 s25 H25 M25 V25 _
  have C25 : Copied m a 11 s25.mem := M25.symm ▸ C24
  have lim25 : 11 < slots a.stage := by rw [hs];decide
  refine storeStep ha H25 5 12 88 (by decide) (by decide) (by decide) (decode100 _ H25.board)
    (cell a 11) (by rw [ptrOut ha H25];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim25) (he.wordAligned _) (outWin ha hs lim25)
    (fun _ => inOutput lim25) (addr (field m a 11)) ?_ _ ?_
  · rw [V25]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m26 s26 H26 M26 K26
  have C26 := progress C25 he lim25 M26
  have lim26 : 96+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H26 (readAt 5 10 96) (by decide) (by decide) (by decide)
    (decode104 _ H26.board) rfl 5 (by decide) _ _
    (loadField ha H26 5 10 96 (a.pre+96) (by rw [ptr0 ha H26];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim26) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+96) = addr a.pre + addr 96 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 96+8 ≤ 592))
      (fun _ => inInput _ _ lim26) _ (readSame he C26 _ _ lim26)) _ ?_
  intro m27 s27 H27 M27 V27 _
  have C27 : Copied m a 12 s27.mem := M27.symm ▸ C26
  have lim27 : 12 < slots a.stage := by rw [hs];decide
  refine storeStep ha H27 5 12 96 (by decide) (by decide) (by decide) (decode108 _ H27.board)
    (cell a 12) (by rw [ptrOut ha H27];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim27) (he.wordAligned _) (outWin ha hs lim27)
    (fun _ => inOutput lim27) (addr (field m a 12)) ?_ _ ?_
  · rw [V27]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m28 s28 H28 M28 K28
  have C28 := progress C27 he lim27 M28
  have lim28 : 104+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H28 (readAt 5 10 104) (by decide) (by decide) (by decide)
    (decode112 _ H28.board) rfl 5 (by decide) _ _
    (loadField ha H28 5 10 104 (a.pre+104) (by rw [ptr0 ha H28];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim28) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+104) = addr a.pre + addr 104 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 104+8 ≤ 592))
      (fun _ => inInput _ _ lim28) _ (readSame he C28 _ _ lim28)) _ ?_
  intro m29 s29 H29 M29 V29 _
  have C29 : Copied m a 13 s29.mem := M29.symm ▸ C28
  have lim29 : 13 < slots a.stage := by rw [hs];decide
  refine storeStep ha H29 5 12 104 (by decide) (by decide) (by decide) (decode116 _ H29.board)
    (cell a 13) (by rw [ptrOut ha H29];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim29) (he.wordAligned _) (outWin ha hs lim29)
    (fun _ => inOutput lim29) (addr (field m a 13)) ?_ _ ?_
  · rw [V29]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m30 s30 H30 M30 K30
  have C30 := progress C29 he lim29 M30
  have lim30 : 112+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H30 (readAt 5 10 112) (by decide) (by decide) (by decide)
    (decode120 _ H30.board) rfl 5 (by decide) _ _
    (loadField ha H30 5 10 112 (a.pre+112) (by rw [ptr0 ha H30];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim30) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+112) = addr a.pre + addr 112 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 112+8 ≤ 592))
      (fun _ => inInput _ _ lim30) _ (readSame he C30 _ _ lim30)) _ ?_
  intro m31 s31 H31 M31 V31 _
  have C31 : Copied m a 14 s31.mem := M31.symm ▸ C30
  have lim31 : 14 < slots a.stage := by rw [hs];decide
  refine storeStep ha H31 5 12 112 (by decide) (by decide) (by decide) (decode124 _ H31.board)
    (cell a 14) (by rw [ptrOut ha H31];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim31) (he.wordAligned _) (outWin ha hs lim31)
    (fun _ => inOutput lim31) (addr (field m a 14)) ?_ _ ?_
  · rw [V31]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m32 s32 H32 M32 K32
  have C32 := progress C31 he lim31 M32
  exact part32 ha he hs H32 C32

private theorem part0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {m0 : SailMachine} {s0 : CPU} (H0 : Ready e m a 0 m0 s0) (C0 : Copied m a 0 s0.mem) :
    Runs e m a m0 s0 ((footprint e m a).drop 0) := by
  have lim0 : 456+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H0 (readAt 5 10 456) (by decide) (by decide) (by decide)
    (decode0 _ H0.board) rfl 5 (by decide) _ _
    (loadField ha H0 5 10 456 (a.pre+456) (by rw [ptr0 ha H0];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim0) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+456) = addr a.pre + addr 456 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 456+8 ≤ 592))
      (fun _ => inInput _ _ lim0) _ (readSame he C0 _ _ lim0)) _ ?_
  intro m1 s1 H1 M1 V1 _
  have C1 : Copied m a 0 s1.mem := M1.symm ▸ C0
  refine aluStep ha H1 (addi 5 5 615) (by decide) (by decide) (by decide)
    (decode4 _ H1.board) rfl 5 (by decide) (addr (count m a) + addr 615)
    (retireAddi _ s1 H1.agree H1.board 5 5 615) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s1 4) 5 (s1.reg 5 + addr 615) = _
    apply congrArg (cpuPut (cpuAdvance s1 4) 5)
    rw [V1] <;> rfl
  intro m2 s2 H2 M2 V2 _
  have C2 : Copied m a 0 s2.mem := M2.symm ▸ C1
  refine aluStep ha H2 (immediate 5 5 4088 .ANDI) (by decide) (by decide) (by decide)
    (decode8 _ H2.board) rfl 5 (by decide) (addr (608 + roundUp8 (count m a)))
    (lantern_seen_size.retireAndi _ s2 H2.agree H2.board 5 5 4088) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s2 4) 5 (s2.reg 5 &&& (-8#64)) = _
    apply congrArg (cpuPut (cpuAdvance s2 4) 5)
    rw [V2];exact sizeWord .deneb _ he.bound
  intro m3 s3 H3 M3 V3 _
  have C3 : Copied m a 0 s3.mem := M3.symm ▸ C2
  have lim3 : 0 < slots a.stage := by rw [hs];decide
  refine storeStep ha H3 5 12 0 (by decide) (by decide) (by decide) (decode12 _ H3.board)
    (cell a 0) (by rw [ptrOut ha H3];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim3) (he.wordAligned _) (outWin ha hs lim3)
    (fun _ => inOutput lim3) (addr (field m a 0)) ?_ _ ?_
  · rw [V3]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m4 s4 H4 M4 K4
  have C4 := progress C3 he lim3 M4
  have lim4 : 8+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H4 (readAt 5 10 8) (by decide) (by decide) (by decide)
    (decode16 _ H4.board) rfl 5 (by decide) _ _
    (loadField ha H4 5 10 8 (a.pre+8) (by rw [ptr0 ha H4];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim4) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+8) = addr a.pre + addr 8 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 8+8 ≤ 592))
      (fun _ => inInput _ _ lim4) _ (readSame he C4 _ _ lim4)) _ ?_
  intro m5 s5 H5 M5 V5 _
  have C5 : Copied m a 1 s5.mem := M5.symm ▸ C4
  have lim5 : 1 < slots a.stage := by rw [hs];decide
  refine storeStep ha H5 5 12 8 (by decide) (by decide) (by decide) (decode20 _ H5.board)
    (cell a 1) (by rw [ptrOut ha H5];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim5) (he.wordAligned _) (outWin ha hs lim5)
    (fun _ => inOutput lim5) (addr (field m a 1)) ?_ _ ?_
  · rw [V5]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m6 s6 H6 M6 K6
  have C6 := progress C5 he lim5 M6
  have lim6 : 16+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H6 (readAt 5 10 16) (by decide) (by decide) (by decide)
    (decode24 _ H6.board) rfl 5 (by decide) _ _
    (loadField ha H6 5 10 16 (a.pre+16) (by rw [ptr0 ha H6];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim6) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+16) = addr a.pre + addr 16 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 16+8 ≤ 592))
      (fun _ => inInput _ _ lim6) _ (readSame he C6 _ _ lim6)) _ ?_
  intro m7 s7 H7 M7 V7 _
  have C7 : Copied m a 2 s7.mem := M7.symm ▸ C6
  have lim7 : 2 < slots a.stage := by rw [hs];decide
  refine storeStep ha H7 5 12 16 (by decide) (by decide) (by decide) (decode28 _ H7.board)
    (cell a 2) (by rw [ptrOut ha H7];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim7) (he.wordAligned _) (outWin ha hs lim7)
    (fun _ => inOutput lim7) (addr (field m a 2)) ?_ _ ?_
  · rw [V7]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m8 s8 H8 M8 K8
  have C8 := progress C7 he lim7 M8
  have lim8 : 24+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H8 (readAt 5 10 24) (by decide) (by decide) (by decide)
    (decode32 _ H8.board) rfl 5 (by decide) _ _
    (loadField ha H8 5 10 24 (a.pre+24) (by rw [ptr0 ha H8];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim8) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+24) = addr a.pre + addr 24 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 24+8 ≤ 592))
      (fun _ => inInput _ _ lim8) _ (readSame he C8 _ _ lim8)) _ ?_
  intro m9 s9 H9 M9 V9 _
  have C9 : Copied m a 3 s9.mem := M9.symm ▸ C8
  have lim9 : 3 < slots a.stage := by rw [hs];decide
  refine storeStep ha H9 5 12 24 (by decide) (by decide) (by decide) (decode36 _ H9.board)
    (cell a 3) (by rw [ptrOut ha H9];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim9) (he.wordAligned _) (outWin ha hs lim9)
    (fun _ => inOutput lim9) (addr (field m a 3)) ?_ _ ?_
  · rw [V9]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m10 s10 H10 M10 K10
  have C10 := progress C9 he lim9 M10
  have lim10 : 32+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H10 (readAt 5 10 32) (by decide) (by decide) (by decide)
    (decode40 _ H10.board) rfl 5 (by decide) _ _
    (loadField ha H10 5 10 32 (a.pre+32) (by rw [ptr0 ha H10];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim10) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+32) = addr a.pre + addr 32 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 32+8 ≤ 592))
      (fun _ => inInput _ _ lim10) _ (readSame he C10 _ _ lim10)) _ ?_
  intro m11 s11 H11 M11 V11 _
  have C11 : Copied m a 4 s11.mem := M11.symm ▸ C10
  have lim11 : 4 < slots a.stage := by rw [hs];decide
  refine storeStep ha H11 5 12 32 (by decide) (by decide) (by decide) (decode44 _ H11.board)
    (cell a 4) (by rw [ptrOut ha H11];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim11) (he.wordAligned _) (outWin ha hs lim11)
    (fun _ => inOutput lim11) (addr (field m a 4)) ?_ _ ?_
  · rw [V11]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m12 s12 H12 M12 K12
  have C12 := progress C11 he lim11 M12
  have lim12 : 40+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H12 (readAt 5 10 40) (by decide) (by decide) (by decide)
    (decode48 _ H12.board) rfl 5 (by decide) _ _
    (loadField ha H12 5 10 40 (a.pre+40) (by rw [ptr0 ha H12];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim12) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+40) = addr a.pre + addr 40 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 40+8 ≤ 592))
      (fun _ => inInput _ _ lim12) _ (readSame he C12 _ _ lim12)) _ ?_
  intro m13 s13 H13 M13 V13 _
  have C13 : Copied m a 5 s13.mem := M13.symm ▸ C12
  have lim13 : 5 < slots a.stage := by rw [hs];decide
  refine storeStep ha H13 5 12 40 (by decide) (by decide) (by decide) (decode52 _ H13.board)
    (cell a 5) (by rw [ptrOut ha H13];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim13) (he.wordAligned _) (outWin ha hs lim13)
    (fun _ => inOutput lim13) (addr (field m a 5)) ?_ _ ?_
  · rw [V13]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m14 s14 H14 M14 K14
  have C14 := progress C13 he lim13 M14
  have lim14 : 48+8 ≤ extent a 0 := by unfold extent;rw [hs];decide
  refine putStep ha H14 (readAt 5 10 48) (by decide) (by decide) (by decide)
    (decode56 _ H14.board) rfl 5 (by decide) _ _
    (loadField ha H14 5 10 48 (a.pre+48) (by rw [ptr0 ha H14];exact (BitVec.ofNat_add ..).symm)
      (inputFit he _ _ lim14) (by simp [Nat.add_mod,he.preAligned])
      (by rw [show addr (a.pre+48) = addr a.pre + addr 48 from BitVec.ofNat_add ..];exact ha.2.2.1.offset (by decide : 48+8 ≤ 592))
      (fun _ => inInput _ _ lim14) _ (readSame he C14 _ _ lim14)) _ ?_
  intro m15 s15 H15 M15 V15 _
  have C15 : Copied m a 6 s15.mem := M15.symm ▸ C14
  have lim15 : 6 < slots a.stage := by rw [hs];decide
  refine storeStep ha H15 5 12 48 (by decide) (by decide) (by decide) (decode60 _ H15.board)
    (cell a 6) (by rw [ptrOut ha H15];exact (BitVec.ofNat_add ..).symm)
    (he.wordFit lim15) (he.wordAligned _) (outWin ha hs lim15)
    (fun _ => inOutput lim15) (addr (field m a 6)) ?_ _ ?_
  · rw [V15]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro m16 s16 H16 M16 K16
  have C16 := progress C15 he lim15 M16
  exact part16 ha he hs H16 C16

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ _ _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e m a) := by

    exact part0 ha he hs H0 (initial a h.memory)
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_upgrade_header.Deneb
