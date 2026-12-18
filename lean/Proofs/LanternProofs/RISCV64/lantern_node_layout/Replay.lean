import LanternProofs.RISCV64.PtcVote.Compressed
import LanternProofs.RISCV64.AppSpace.Program
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_layout.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_layout

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeLayout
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

private def stable (r : Reg) := r ∉ ([5,6,7,13,14,28] : List Reg)
private instance (r : Reg) : Decidable (stable r) := by unfold stable;infer_instance

private theorem avoid : ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
    BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 10 ∧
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
    (ins : instruction) (room : i+4 ≤ 620) (align : i%2 = 0)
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
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 620) (align : i%2 = 0)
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
    (h : Filled m a n mem) (he : Entry m a) (ok : need a ≤ a.extent) (hn : n < words a)
    (eq : mem' = store64Mem mem (addr (cell a n)) (addr (field a n))) :
    Filled m a (n+1) mem' := by
  subst mem'
  exact h.next he ok hn
    ⟨fieldBound he n,(u64At_store64Mem mem _ _ (cellFit he ok hn)).trans (Nat.mod_eq_of_lt (fieldBound he n))⟩
    (store64Mem_outside mem _ _ (cellFit he ok hn))

private theorem finish0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 604 m1 s1)
    (post : result m a 0 s1.mem) :
    Runs e m a m1 s1 [quiet e 604,quiet e 608] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 4) 10 0
  have keep (r : Reg) (hr : r ≠ 10 ∧ stable r) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 0
  have step1 := step32 ag1 bd1 updated 604 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode604 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 608 := advanceAt (s := s1) (i := 604) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ stable r) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 608 (by decide) (by decide) pc2
    wideRet (by decide) (decode608 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = quiet e 604 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 608 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 608] := by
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




private theorem finish1 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {m1 : SailMachine} {s1 : CPU} (init : Ready e m a 612 m1 s1)
    (post : result m a 1 s1.mem) :
    Runs e m a m1 s1 [quiet e 612,quiet e 616] := by
  have h := ha.2.1
  have ag1 := init.agree
  have bd1 := init.board
  have pc1 := init.pc
  have updated := init.code ha
  have spL := init.sp
  let s2 := cpuPut (cpuAdvance s1 4) 10 1
  have keep (r : Reg) (hr : r ≠ 10 ∧ stable r) : s1.reg r = e.cpu.reg r :=
    init.saved r hr.2
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 1
  have step1 := step32 ag1 bd1 updated 612 (by decide) (by decide) pc1
    (addi 10 0 1) (by decide) (decode612 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 1) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 1)) at ag2
  change StateAgrees e.canRead _ (cpuStep s1 (addi 10 0 1)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 616 := advanceAt (s := s1) (i := 612) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ stable r) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 1 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 616 (by decide) (by decide) pc2
    wideRet (by decide) (decode616 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 1), none⟩ : Event) = quiet e 612 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = quiet e 616 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 616] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  refine ⟨final,toNext (e := e) step1 ag2 cpu1 rfl obs1 last,⟨?_,?_⟩,sys1.trans sys2,?_⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩

  · have hz : final.cpu.reg 10 = 1 := putSelf s1 4 10 1 (by decide)
    rw [hz]
    exact ⟨post,init.frame⟩




inductive Touch where
  | silent
  | required
  | size
  | room (k : NodeSize.Field)
  | write (i : Nat)

abbrev Row := Nat × Touch

def limit (r : Row) : Nat :=
  match r.2 with
  | .write i => i+1
  | _ => 0

def eventOf (e : Env) (a : Args) (r : Row) : Event :=
  match r.2 with
  | .silent => quiet e r.1
  | .required => rd e r.1 a.required
  | .size => rd e r.1 a.node
  | .room k => rd e r.1 (a.room+k.offset)
  | .write i => wr e r.1 (cell a i)

def front : List Row :=
  [(0,.required), (4,.size), (8,.silent)]

def mainRows : List Row :=
  [(12,.silent), (16,.silent), (20,.silent), (24,.silent),
    (28,.silent), (32,.silent), (36,.room .requestBytes), (40,.silent),
    (44,.silent), (48,.write 0), (52,.silent), (56,.silent),
    (60,.write 1), (64,.write 2), (68,.room .blocks), (72,.silent),
    (76,.silent), (80,.silent), (84,.write 3), (88,.write 4),
    (92,.room .checkpoints), (96,.silent), (100,.silent), (104,.silent),
    (108,.write 5), (112,.write 6), (116,.room .powBlocks), (120,.silent),
    (124,.silent), (128,.silent), (132,.write 7), (136,.write 8),
    (140,.room .peers), (144,.silent), (148,.silent), (152,.silent),
    (156,.write 9), (160,.write 10), (164,.room .streams), (168,.silent),
    (172,.silent), (176,.write 11), (180,.write 12), (184,.room .messages),
    (188,.silent), (192,.silent), (196,.silent), (200,.write 13),
    (204,.write 14), (208,.room .blobs), (212,.silent), (216,.silent),
    (220,.silent), (224,.write 15), (228,.write 16), (232,.room .apiStreams),
    (236,.silent), (240,.silent), (244,.silent), (248,.write 17),
    (252,.write 18), (256,.room .pool), (260,.silent), (264,.silent),
    (268,.silent), (272,.write 19), (276,.write 20), (280,.room .proposers),
    (284,.silent), (288,.silent), (292,.silent), (296,.write 21),
    (300,.silent), (304,.write 22), (308,.room .p2pOut), (312,.silent),
    (316,.silent), (320,.silent), (324,.write 23), (328,.silent),
    (332,.silent), (336,.write 24), (340,.write 25), (344,.write 26),
    (348,.silent), (352,.write 27), (356,.room .engineBytes), (360,.silent),
    (364,.silent), (368,.silent), (372,.write 28), (376,.silent),
    (380,.silent), (384,.write 29), (388,.write 30), (392,.write 31),
    (396,.silent), (400,.write 32), (404,.room .dbSlots), (408,.silent),
    (412,.silent), (416,.room .dbRoots), (420,.silent), (424,.silent),
    (428,.silent), (432,.silent), (436,.write 33), (440,.silent),
    (444,.write 34), (448,.write 35), (452,.room .eth1Blocks), (456,.silent),
    (460,.silent), (464,.silent), (468,.write 36), (472,.write 37),
    (476,.room .eth1Deposits), (480,.silent), (484,.silent), (488,.silent),
    (492,.write 38), (496,.write 39), (500,.room .eth1Deposits), (504,.silent),
    (508,.silent), (512,.silent), (516,.write 40), (520,.write 41),
    (524,.room .eth1Deposits), (528,.silent), (532,.silent), (536,.silent),
    (540,.room .responseBytes), (544,.silent), (548,.silent), (552,.write 42),
    (556,.write 43), (560,.room .responses), (564,.write 44)]

def lastRows : List Row :=
  [(568,.silent), (604,.silent), (608,.silent)]

def badRows : List Row :=
  [(612,.silent), (616,.silent)]

def roundRows (j : Nat) : List Row :=
  [(568,.silent), (572,.silent), (576,.write (45+j*4+0)), (580,.write (45+j*4+1)),
    (584,.write (45+j*4+2)), (588,.write (45+j*4+3)), (592,.silent), (596,.silent),
    (600,.silent)]

def rounds (j : Nat) : Nat → List Row
  | 0 => lastRows
  | n+1 => roundRows j ++ rounds (j+1) n

def route (a : Args) := front ++
  if a.extent < need a then badRows else mainRows ++ rounds 0 (responses a)

def path (e : Env) (a : Args) (j n : Nat) := (rounds j n).map (eventOf e a)
def bodyLog (e : Env) (a : Args) :=
  (mainRows ++ rounds 0 (responses a)).map (eventOf e a)
def footprint (e : Env) (a : Args) := (route a).map (eventOf e a)

private theorem initBounds : ∀ r ∈ front, limit r = 0 := by decide +kernel
private theorem badBounds : ∀ r ∈ badRows, limit r = 0 := by decide +kernel
private theorem mainBounds : ∀ r ∈ mainRows, limit r ≤ 45 := by decide +kernel

private theorem roundBounds {j n : Nat} (r : Row) (h : r ∈ rounds j n) : limit r ≤ 45+(j+n)*4 := by
  induction n generalizing j with
  | zero =>
    simp only [rounds,lastRows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact Nat.zero_le _
  | succ n ih =>
    rw [rounds,List.mem_append] at h
    rcases h with h|h
    · simp only [roundRows,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [limit] <;> omega
    · have := ih h
      omega

theorem permitted {a : Args} (r : Row) (h : r ∈ route a) :
    limit r = 0 ∨ (need a ≤ a.extent ∧ limit r ≤ words a) := by
  rw [route,List.mem_append] at h
  rcases h with h|h
  · exact Or.inl (initBounds _ h)
  split at h
  · exact Or.inl (badBounds _ h)
  right
  refine ⟨by omega,?_⟩
  rcases List.mem_append.mp h with h|h
  · exact Nat.le_trans (mainBounds _ h) (Nat.le_add_right ..)
  have := roundBounds r h
  unfold words;omega

theorem lengthBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (footprint e a).length ≤ stepBound m a := by
  have len (j n : Nat) : (rounds j n).length = 3 + n*9 := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [rounds,List.length_append,ih,show (roundRows j).length = 9 by rfl]
      omega
  rw [footprint,List.length_map,route,List.length_append,show front.length = 3 by rfl]
  unfold stepBound
  split
  · rw [show badRows.length = 2 by rfl];omega
  · rw [List.length_append,len,show mainRows.length = 139 by rfl];omega

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q




private theorem aluStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e m a i u s)
    (ins : instruction) (room : i+4 ≤ 620) (align : i%2 = 0)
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

private theorem ptr0 {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (ha : admitted e m a) (h : Ready e m a i u s) : s.reg 10 = addr a.room :=
    (h.saved 10 (by decide)).trans (ha.2.1.argRegs 0 (by simp [argsList]))

private theorem ptr1 {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (ha : admitted e m a) (h : Ready e m a i u s) : s.reg 11 = addr a.required :=
    (h.saved 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))

private theorem ptrOut {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat} {u : SailMachine} {s : CPU}
    (ha : admitted e m a) (h : Ready e m a i u s) : s.reg 12 = addr a.node :=
    (h.saved 12 (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList]))

private theorem lowMul (x y : Addr) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low = x*y := by
  rw [mult_signed_low]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_mod]

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i n : Nat} {u : SailMachine} {s : CPU}

private theorem evenPc (ha : admitted e m a) (h : Ready e m a i u s) (hi : i < 620) (hz : i%2 = 0) :
    s.pc.toNat % 2 = 0 := by
  have hb := (h.code ha).aligned
  rw [h.pc,pcAt,pcNat (h.code ha) hi]
  omega

private theorem jump (ha : admitted e m a) (h : Ready e m a i u s)
    (op : instruction) (room : i+4 ≤ 620) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (dec : Dec32 u i op)
    (rt : Retired e.canRead u s 4 op) (nr : isRetIns op = false) (j : Nat)
    (cpu : cpuStep s op = {s with pc := pcAt e j}) (noData : accesses s op = [])
    (log : List Event) (next : ∀ w, Ready e m a j w {s with pc := pcAt e j} →
      Runs e m a w {s with pc := pcAt e j} log) :
    Runs e m a u s (quiet e i :: log) := by
  obtain ⟨w,ret,bw,ag,sys⟩ := rt
  rw [cpu] at ag
  have step := step32 h.agree h.board (h.code ha) i align room h.pc op wide dec ret
  obtain ⟨f,wk,abi,sys',rest⟩ := next w ⟨rfl,h.frame,h.saved,ag,bw⟩
  exact ⟨f,toNext (e := e) step ag cpu nr (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,noData,rfl⟩)
    wk,abi,sys.trans sys',rest⟩

private theorem outWin (ha : admitted e m a) (ok : need a ≤ a.extent) (hn : n < words a) :
    RAMWindow (addr (cell a n)) 8 := by
  rw [show addr (cell a n) = addr a.node + addr (offset a n) from BitVec.ofNat_add ..]
  exact ha.2.2.2.2.offset (Nat.le_trans (offsetFacts a hn).2.1 ok)

private theorem write (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    (h : Ready e m a i u s) (c : Filled m a n s.mem) (hn : n < words a)
    (r b : Reg) (imm : BitVec 12) (room : i+4 ≤ 620) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (dec : Dec32 u i (publish r b imm))
    (ptr : s.reg b + imm.signExtend 64 = addr (cell a n))
    (val : s.reg r = addr (field a n)) (log : List Event)
    (next : ∀ w t, Ready e m a (i+4) w t → Filled m a (n+1) t.mem →
      (∀ j, t.reg j = s.reg j) → Runs e m a w t log) :
    Runs e m a u s (wr e i (cell a n) :: log) := by
  refine storeStep ha h r b imm room align wide dec _ ptr (cellFit he ok hn)
    (cellAlign he hn) (outWin ha ok hn) (fun _ => cellInside ok hn) _ val log ?_
  exact fun w t hh eq => next w t hh (progress c he ok hn eq)

private theorem readRoom (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    (h : Ready e m a i u s) (c : Filled m a n s.mem) (hn : n ≤ 45)
    (r : Reg) (dst : ¬stable r ∧ r ≠ 0) (k : NodeSize.Field) (imm : BitVec 12)
    (immEq : imm.signExtend 64 = addr k.offset)
    (room : i+4 ≤ 620) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (dec : Dec32 u i (readAt r 10 imm))
    (log : List Event)
    (next : ∀ w t, Ready e m a (i+4) w t → Filled m a n t.mem → t.reg r = addr (a.r k).toNat →
      (∀ j, j ≠ r → t.reg j = s.reg j) → Runs e m a w t log) :
    Runs e m a u s (rd e i (a.room+k.offset) :: log) := by
  have hd : k.offset+8 ≤ 152 := NodeSize.fieldFits k
  have hal : k.offset % 8 = 0 := by cases k <;> decide
  refine putStep ha h _ room align wide dec rfl r dst _ _
    (loadField ha h r 10 imm (a.room+k.offset)
      (by rw [ptr0 ha h,immEq];exact (BitVec.ofNat_add ..).symm)
      (by have := he.roomFit;unfold Fits at *;omega)
      (by rw [Nat.add_mod,he.roomAligned,hal])
      (by rw [show addr (a.room+k.offset) = addr a.room + addr k.offset from BitVec.ofNat_add ..]
          exact ha.2.2.1.offset hd)
      (by intro q hq;left;unfold Within at *;omega)
      _ (roomRead he c ok (Nat.le_trans hn (Nat.le_add_right ..)) k)) log ?_
  exact fun w t hh hm => next w t hh (hm.symm ▸ c)

private theorem beqStep (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond,hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep,lantern_store_size.cpuStep,cpuAdvance,cond,hc]

private theorem repeatStores (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    (j n : Nat) (eq : j+n = responses a)
    (H : Ready e m a 568 u s) (C : Filled m a (45+j*4) s.mem)
    (ptr : s.reg 5 = addr (responseAt a j)) (cnt : s.reg 6 = addr n)
    (stride : s.reg 28 = addr (NodeSize.responseStride a.r)) :
    Runs e m a u s (path e a j n) := by
  induction n generalizing j u s with
  | zero =>
    refine jump ha H (br 6 0 36 .BEQ) (by decide) (by decide) (by decide) (decode568 _ H.board)
      (beqStep _ s H.agree H.board 6 0 36 (by decide)
        (evenPc ha H (by decide) (by decide))) rfl 604 ?_ rfl _ ?_
    · change (if decide (s.reg 6 = s.reg 0) then {s with pc := s.pc + (36 : BitVec 13).signExtend 64}
        else cpuAdvance s 4) = _
      rw [decide_eq_true (by rw [cnt];rfl),H.pc,pcAt,BitVec.add_assoc];rfl
    intro v hv
    have hf : Filled m a (words a) s.mem := by rw [words,← eq];exact C
    exact finish0 ha hv (hf.finish ok).1
  | succ n ih =>
    have room : j < responses a := by omega
    have hn : n+1 < 2^64 := by
      have lim : responses a < 2^64 := (a.r .responses).toBitVec.isLt
      omega
    have nz : s.reg 6 ≠ s.reg 0 := by
      intro h
      rw [cnt] at h
      have hz := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn] at hz
      exact Nat.succ_ne_zero n hz
    refine jump ha H (br 6 0 36 .BEQ) (by decide) (by decide) (by decide) (decode568 _ H.board)
      (beqStep _ s H.agree H.board 6 0 36 (by decide)
        (evenPc ha H (by decide) (by decide))) rfl 572 ?_ rfl _ ?_
    · change (if decide (s.reg 6 = s.reg 0) then {s with pc := s.pc + (36 : BitVec 13).signExtend 64}
        else cpuAdvance s 4) = _
      rw [decide_eq_false nz]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) H.pc 4)
    intro m1 H1
    let s1 := {s with pc := pcAt e 572}
    refine aluStep ha H1 (alu 7 12 5 .ADD) (by decide) (by decide) (by decide)
      (decode572 _ H1.board) rfl 7 (by decide) (addr (a.node+responseAt a j))
      (retireAdd _ s1 H1.agree H1.board 7 12 5) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s1 4) 7 (s.reg 12 + s.reg 5) = _
      rw [ptrOut ha H,ptr,← BitVec.ofNat_add]
    intro m2 s2 H2 M2 V2 K2
    have C2 : Filled m a (45+j*4) s2.mem := by rw [M2];exact C
    refine write ha he ok H2 C2 (respIndex room (by decide : 0 < 4)) 0 7 0
      (by decide) (by decide) (by decide) (decode576 _ H2.board) ?_ ?_ _ ?_
    · rw [V2]
      change addr (a.node + responseAt a j) + addr 0 = addr (cell a (45+j*4+0))
      rw [← BitVec.ofNat_add,cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [fieldResp _ (by omega)];rfl
    intro m3 s3 H3 C3 K3
    refine write ha he ok H3 C3 (respIndex room (by decide : 1 < 4)) 0 7 8
      (by decide) (by decide) (by decide) (decode580 _ H3.board) ?_ ?_ _ ?_
    · rw [K3,V2]
      change addr (a.node + responseAt a j) + addr 8 = addr (cell a (45+j*4+1))
      rw [← BitVec.ofNat_add,cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [fieldResp _ (by omega)];rfl
    intro m4 s4 H4 C4 K4
    refine write ha he ok H4 C4 (respIndex room (by decide : 2 < 4)) 0 7 16
      (by decide) (by decide) (by decide) (decode584 _ H4.board) ?_ ?_ _ ?_
    · rw [K4,K3,V2]
      change addr (a.node + responseAt a j) + addr 16 = addr (cell a (45+j*4+2))
      rw [← BitVec.ofNat_add,cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [fieldResp _ (by omega)];rfl
    intro m5 s5 H5 C5 K5
    refine write ha he ok H5 C5 (respIndex room (by decide : 3 < 4)) 0 7 24
      (by decide) (by decide) (by decide) (decode588 _ H5.board) ?_ ?_ _ ?_
    · rw [K5,K4,K3,V2]
      change addr (a.node + responseAt a j) + addr 24 = addr (cell a (45+j*4+3))
      rw [← BitVec.ofNat_add,cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [fieldResp _ (by omega)];rfl
    intro m6 s6 H6 C6 K6
    refine aluStep ha H6 (alu 5 5 28 .ADD) (by decide) (by decide) (by decide)
      (decode592 _ H6.board) rfl 5 (by decide) (addr (responseAt a (j+1)))
      (retireAdd _ s6 H6.agree H6.board 5 5 28) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s6 4) 5 (s6.reg 5+s6.reg 28) = _
      rw [K6,K6,K5,K5,K4,K4,K3,K3,K2 5 (by decide),K2 28 (by decide)]
      change cpuPut (cpuAdvance s6 4) 5 (s.reg 5+s.reg 28) = _
      rw [ptr,stride,← BitVec.ofNat_add,respNext]
    intro m7 s7 H7 M7 V7 K7
    refine aluStep ha H7 (addi 6 6 4095) (by decide) (by decide) (by decide)
      (decode596 _ H7.board) rfl 6 (by decide) (addr n)
      (retireAddi _ s7 H7.agree H7.board 6 6 4095) ?_ rfl _ ?_
    · change cpuPut (cpuAdvance s7 4) 6 (s7.reg 6 + (-1#64)) = _
      rw [K7 6 (by decide),K6,K5,K4,K3,K2 6 (by decide)]
      change cpuPut (cpuAdvance s7 4) 6 (s.reg 6 + (-1#64)) = _
      rw [cnt,show addr (n+1) = addr n + 1#64 from BitVec.ofNat_add ..,BitVec.add_assoc,
        show (1#64) + (-1#64) = 0#64 by decide,BitVec.add_zero]
    intro m8 s8 H8 M8 V8 K8
    refine jump ha H8 (br 0 0 (-32) .BEQ) (by decide) (by decide) (by decide) (decode600 _ H8.board)
      (beqStep _ s8 H8.agree H8.board 0 0 (-32) (by decide)
        (evenPc ha H8 (by decide) (by decide))) rfl 568 ?_ rfl _ ?_
    · change {s8 with pc := s8.pc + (-32 : BitVec 13).signExtend 64} = _
      rw [H8.pc,pcAt,BitVec.add_assoc];rfl
    intro m9 H9
    refine ih (j+1) (by omega) H9 ?_ ?_ ?_ ?_
    · change Filled m a (45+(j+1)*4) s8.mem
      rw [show 45+(j+1)*4 = 45+j*4+4 by omega,M8,M7]
      exact C6
    · exact (K8 5 (by decide)).trans V7
    · exact V8
    · change s8.reg 28 = _
      rw [K8 28 (by decide),K7 28 (by decide),K6,K5,K4,K3,K2 28 (by decide)]
      exact stride


private theorem rootScale (n : Nat) : addr n <<< (3:Nat) = addr (n*8) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  exact (BitVec.ofNat_mul ..).symm

private theorem block135 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m135 : SailMachine} {s135 : CPU} (H135 : Ready e m a 540 m135 s135) (C135 : Filled m a 42 s135.mem)
    (R135_5 : s135.reg 5 = (addr (pos a 17)))
    (R135_14 : s135.reg 14 = (addr (a.node + 5688)))
    : Runs e m a m135 s135 ((bodyLog e a).drop 132) := by
  refine readRoom ha he ok H135 C135 (by decide) 28 (by decide) .responseBytes 144 rfl
    (by decide) (by decide) (by decide) (decode540 _ H135.board) _ ?_
  intro m136 s136 H136 C136 R136_28 K136
  have R136_5 := (K136 5 (by decide)).trans R135_5
  have R136_14 := (K136 14 (by decide)).trans R135_14
  refine aluStep ha H136 (addi 28 28 39) (by decide) (by decide) (by decide) (decode544 _ H136.board) rfl 28 (by decide)
    ((addr (a.r .responseBytes).toNat) + addr 39) (retireAddi _ s136 H136.agree H136.board 28 28 39) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s136 4) 28 (s136.reg 28 + addr 39) = _
    apply congrArg (cpuPut (cpuAdvance s136 4) 28)
    rw [R136_28]
  intro m137 s137 H137 M137 R137_28 K137
  have C137 : Filled m a 42 s137.mem := M137.symm ▸ C136
  have R137_5 := (K137 5 (by decide)).trans R136_5
  have R137_14 := (K137 14 (by decide)).trans R136_14
  refine aluStep ha H137 (immediate 28 28 4088 .ANDI) (by decide) (by decide) (by decide) (decode548 _ H137.board) rfl 28 (by decide)
    (addr (NodeSize.responseStride a.r)) (lantern_seen_size.retireAndi _ s137 H137.agree H137.board 28 28 4088) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s137 4) 28 (s137.reg 28 &&& (-8#64)) = _
    apply congrArg (cpuPut (cpuAdvance s137 4) 28)
    rw [R137_28];exact responseWord a
  intro m138 s138 H138 M138 R138_28 K138
  have C138 : Filled m a 42 s138.mem := M138.symm ▸ C137
  have R138_5 := (K138 5 (by decide)).trans R137_5
  have R138_14 := (K138 14 (by decide)).trans R137_14
  refine write ha he ok H138 C138 (by unfold words;omega) 28 14 272
    (by decide) (by decide) (by decide) (decode552 _ H138.board) ?_ ?_ _ ?_
  · rw [R138_14]
    change (addr (a.node + 5688)) + addr 272 = addr (cell a 42)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R138_28
  intro m139 s139 H139 C139 K139
  have R139_5 := (K139 5).trans R138_5
  have R139_14 := (K139 14).trans R138_14
  have R139_28 := (K139 28).trans R138_28
  refine write ha he ok H139 C139 (by unfold words;omega) 5 14 256
    (by decide) (by decide) (by decide) (decode556 _ H139.board) ?_ ?_ _ ?_
  · rw [R139_14]
    change (addr (a.node + 5688)) + addr 256 = addr (cell a 43)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R139_5
  intro m140 s140 H140 C140 K140
  have R140_5 := (K140 5).trans R139_5
  have R140_14 := (K140 14).trans R139_14
  have R140_28 := (K140 28).trans R139_28
  refine readRoom ha he ok H140 C140 (by decide) 6 (by decide) .responses 136 rfl
    (by decide) (by decide) (by decide) (decode560 _ H140.board) _ ?_
  intro m141 s141 H141 C141 R141_6 K141
  have R141_5 := (K141 5 (by decide)).trans R140_5
  have R141_14 := (K141 14 (by decide)).trans R140_14
  have R141_28 := (K141 28 (by decide)).trans R140_28
  refine write ha he ok H141 C141 (by unfold words;omega) 6 14 264
    (by decide) (by decide) (by decide) (decode564 _ H141.board) ?_ ?_ _ ?_
  · rw [R141_14]
    change (addr (a.node + 5688)) + addr 264 = addr (cell a 44)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R141_6
  intro m142 s142 H142 C142 K142
  have R142_5 := (K142 5).trans R141_5
  have R142_6 := (K142 6).trans R141_6
  have R142_28 := (K142 28).trans R141_28
  exact repeatStores ha he ok 0 (responses a) (Nat.zero_add _) H142 C142
    (by rw [responseAt,Nat.zero_mul,Nat.add_zero];exact R142_5) R142_6 R142_28

private theorem block123 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m123 : SailMachine} {s123 : CPU} (H123 : Ready e m a 492 m123 s123) (C123 : Filled m a 38 s123.mem)
    (R123_5 : s123.reg 5 = (addr (pos a 15)))
    (R123_14 : s123.reg 14 = (addr (a.node + 5688)))
    : Runs e m a m123 s123 ((bodyLog e a).drop 120) := by
  refine write ha he ok H123 C123 (by unfold words;omega) 5 14 32
    (by decide) (by decide) (by decide) (decode492 _ H123.board) ?_ ?_ _ ?_
  · rw [R123_14]
    change (addr (a.node + 5688)) + addr 32 = addr (cell a 38)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R123_5
  intro m124 s124 H124 C124 K124
  have R124_5 := (K124 5).trans R123_5
  have R124_14 := (K124 14).trans R123_14
  refine write ha he ok H124 C124 (by unfold words;omega) 0 14 40
    (by decide) (by decide) (by decide) (decode496 _ H124.board) ?_ ?_ _ ?_
  · rw [R124_14]
    change (addr (a.node + 5688)) + addr 40 = addr (cell a 39)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · rfl
  intro m125 s125 H125 C125 K125
  have R125_5 := (K125 5).trans R124_5
  have R125_14 := (K125 14).trans R124_14
  refine readRoom ha he ok H125 C125 (by decide) 6 (by decide) .eth1Deposits 128 rfl
    (by decide) (by decide) (by decide) (decode500 _ H125.board) _ ?_
  intro m126 s126 H126 C126 R126_6 K126
  have R126_5 := (K126 5 (by decide)).trans R125_5
  have R126_14 := (K126 14 (by decide)).trans R125_14
  refine aluStep ha H126 (addi 7 0 32) (by decide) (by decide) (by decide) (decode504 _ H126.board) rfl 7 (by decide)
    (addr 32) (retireAddi _ s126 H126.agree H126.board 7 0 32) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s126 4) 7 (s126.reg 0 + addr 32) = _
    apply congrArg (cpuPut (cpuAdvance s126 4) 7)
    rfl
  intro m127 s127 H127 M127 R127_7 K127
  have C127 : Filled m a 40 s127.mem := M127.symm ▸ C126
  have R127_5 := (K127 5 (by decide)).trans R126_5
  have R127_6 := (K127 6 (by decide)).trans R126_6
  have R127_14 := (K127 14 (by decide)).trans R126_14
  refine aluStep ha H127 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode508 _ H127.board) rfl 6 (by decide)
    (addr (width a 15)) (retireTimes _ s127 H127.agree H127.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s127 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s127.reg 6) (s127.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s127 4) 6)
    rw [lowMul,R127_6,R127_7,← BitVec.ofNat_mul] <;> rfl
  intro m128 s128 H128 M128 R128_6 K128
  have C128 : Filled m a 40 s128.mem := M128.symm ▸ C127
  have R128_5 := (K128 5 (by decide)).trans R127_5
  have R128_14 := (K128 14 (by decide)).trans R127_14
  refine aluStep ha H128 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode512 _ H128.board) rfl 5 (by decide)
    (addr (pos a 16)) (retireAdd _ s128 H128.agree H128.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s128 4) 5 (s128.reg 5 + s128.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s128 4) 5)
    rw [R128_5,R128_6,← BitVec.ofNat_add];rfl
  intro m129 s129 H129 M129 R129_5 K129
  have C129 : Filled m a 40 s129.mem := M129.symm ▸ C128
  have R129_14 := (K129 14 (by decide)).trans R128_14
  refine write ha he ok H129 C129 (by unfold words;omega) 5 14 48
    (by decide) (by decide) (by decide) (decode516 _ H129.board) ?_ ?_ _ ?_
  · rw [R129_14]
    change (addr (a.node + 5688)) + addr 48 = addr (cell a 40)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R129_5
  intro m130 s130 H130 C130 K130
  have R130_5 := (K130 5).trans R129_5
  have R130_14 := (K130 14).trans R129_14
  refine write ha he ok H130 C130 (by unfold words;omega) 0 14 56
    (by decide) (by decide) (by decide) (decode520 _ H130.board) ?_ ?_ _ ?_
  · rw [R130_14]
    change (addr (a.node + 5688)) + addr 56 = addr (cell a 41)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · rfl
  intro m131 s131 H131 C131 K131
  have R131_5 := (K131 5).trans R130_5
  have R131_14 := (K131 14).trans R130_14
  refine readRoom ha he ok H131 C131 (by decide) 6 (by decide) .eth1Deposits 128 rfl
    (by decide) (by decide) (by decide) (decode524 _ H131.board) _ ?_
  intro m132 s132 H132 C132 R132_6 K132
  have R132_5 := (K132 5 (by decide)).trans R131_5
  have R132_14 := (K132 14 (by decide)).trans R131_14
  refine aluStep ha H132 (addi 7 0 48) (by decide) (by decide) (by decide) (decode528 _ H132.board) rfl 7 (by decide)
    (addr 48) (retireAddi _ s132 H132.agree H132.board 7 0 48) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s132 4) 7 (s132.reg 0 + addr 48) = _
    apply congrArg (cpuPut (cpuAdvance s132 4) 7)
    rfl
  intro m133 s133 H133 M133 R133_7 K133
  have C133 : Filled m a 42 s133.mem := M133.symm ▸ C132
  have R133_5 := (K133 5 (by decide)).trans R132_5
  have R133_6 := (K133 6 (by decide)).trans R132_6
  have R133_14 := (K133 14 (by decide)).trans R132_14
  refine aluStep ha H133 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode532 _ H133.board) rfl 6 (by decide)
    (addr (width a 16)) (retireTimes _ s133 H133.agree H133.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s133 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s133.reg 6) (s133.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s133 4) 6)
    rw [lowMul,R133_6,R133_7,← BitVec.ofNat_mul] <;> rfl
  intro m134 s134 H134 M134 R134_6 K134
  have C134 : Filled m a 42 s134.mem := M134.symm ▸ C133
  have R134_5 := (K134 5 (by decide)).trans R133_5
  have R134_14 := (K134 14 (by decide)).trans R133_14
  refine aluStep ha H134 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode536 _ H134.board) rfl 5 (by decide)
    (addr (pos a 17)) (retireAdd _ s134 H134.agree H134.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s134 4) 5 (s134.reg 5 + s134.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s134 4) 5)
    rw [R134_5,R134_6,← BitVec.ofNat_add];rfl
  intro m135 s135 H135 M135 R135_5 K135
  have C135 : Filled m a 42 s135.mem := M135.symm ▸ C134
  have R135_14 := (K135 14 (by decide)).trans R134_14
  exact block135 ha he ok H135 C135 R135_5 R135_14

private theorem block111 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m111 : SailMachine} {s111 : CPU} (H111 : Ready e m a 444 m111 s111) (C111 : Filled m a 34 s111.mem)
    (R111_5 : s111.reg 5 = (addr (pos a 13)))
    (R111_14 : s111.reg 14 = (addr (a.node + 5688)))
    : Runs e m a m111 s111 ((bodyLog e a).drop 108) := by
  refine write ha he ok H111 C111 (by unfold words;omega) 5 14 0
    (by decide) (by decide) (by decide) (decode444 _ H111.board) ?_ ?_ _ ?_
  · rw [R111_14]
    change (addr (a.node + 5688)) + addr 0 = addr (cell a 34)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R111_5
  intro m112 s112 H112 C112 K112
  have R112_5 := (K112 5).trans R111_5
  have R112_14 := (K112 14).trans R111_14
  refine write ha he ok H112 C112 (by unfold words;omega) 0 14 8
    (by decide) (by decide) (by decide) (decode448 _ H112.board) ?_ ?_ _ ?_
  · rw [R112_14]
    change (addr (a.node + 5688)) + addr 8 = addr (cell a 35)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · rfl
  intro m113 s113 H113 C113 K113
  have R113_5 := (K113 5).trans R112_5
  have R113_14 := (K113 14).trans R112_14
  refine readRoom ha he ok H113 C113 (by decide) 6 (by decide) .eth1Blocks 120 rfl
    (by decide) (by decide) (by decide) (decode452 _ H113.board) _ ?_
  intro m114 s114 H114 C114 R114_6 K114
  have R114_5 := (K114 5 (by decide)).trans R113_5
  have R114_14 := (K114 14 (by decide)).trans R113_14
  refine aluStep ha H114 (addi 7 0 88) (by decide) (by decide) (by decide) (decode456 _ H114.board) rfl 7 (by decide)
    (addr 88) (retireAddi _ s114 H114.agree H114.board 7 0 88) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s114 4) 7 (s114.reg 0 + addr 88) = _
    apply congrArg (cpuPut (cpuAdvance s114 4) 7)
    rfl
  intro m115 s115 H115 M115 R115_7 K115
  have C115 : Filled m a 36 s115.mem := M115.symm ▸ C114
  have R115_5 := (K115 5 (by decide)).trans R114_5
  have R115_6 := (K115 6 (by decide)).trans R114_6
  have R115_14 := (K115 14 (by decide)).trans R114_14
  refine aluStep ha H115 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode460 _ H115.board) rfl 6 (by decide)
    (addr (width a 13)) (retireTimes _ s115 H115.agree H115.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s115 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s115.reg 6) (s115.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s115 4) 6)
    rw [lowMul,R115_6,R115_7,← BitVec.ofNat_mul] <;> rfl
  intro m116 s116 H116 M116 R116_6 K116
  have C116 : Filled m a 36 s116.mem := M116.symm ▸ C115
  have R116_5 := (K116 5 (by decide)).trans R115_5
  have R116_14 := (K116 14 (by decide)).trans R115_14
  refine aluStep ha H116 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode464 _ H116.board) rfl 5 (by decide)
    (addr (pos a 14)) (retireAdd _ s116 H116.agree H116.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s116 4) 5 (s116.reg 5 + s116.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s116 4) 5)
    rw [R116_5,R116_6,← BitVec.ofNat_add];rfl
  intro m117 s117 H117 M117 R117_5 K117
  have C117 : Filled m a 36 s117.mem := M117.symm ▸ C116
  have R117_14 := (K117 14 (by decide)).trans R116_14
  refine write ha he ok H117 C117 (by unfold words;omega) 5 14 16
    (by decide) (by decide) (by decide) (decode468 _ H117.board) ?_ ?_ _ ?_
  · rw [R117_14]
    change (addr (a.node + 5688)) + addr 16 = addr (cell a 36)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R117_5
  intro m118 s118 H118 C118 K118
  have R118_5 := (K118 5).trans R117_5
  have R118_14 := (K118 14).trans R117_14
  refine write ha he ok H118 C118 (by unfold words;omega) 0 14 24
    (by decide) (by decide) (by decide) (decode472 _ H118.board) ?_ ?_ _ ?_
  · rw [R118_14]
    change (addr (a.node + 5688)) + addr 24 = addr (cell a 37)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · rfl
  intro m119 s119 H119 C119 K119
  have R119_5 := (K119 5).trans R118_5
  have R119_14 := (K119 14).trans R118_14
  refine readRoom ha he ok H119 C119 (by decide) 6 (by decide) .eth1Deposits 128 rfl
    (by decide) (by decide) (by decide) (decode476 _ H119.board) _ ?_
  intro m120 s120 H120 C120 R120_6 K120
  have R120_5 := (K120 5 (by decide)).trans R119_5
  have R120_14 := (K120 14 (by decide)).trans R119_14
  refine aluStep ha H120 (addi 7 0 200) (by decide) (by decide) (by decide) (decode480 _ H120.board) rfl 7 (by decide)
    (addr 200) (retireAddi _ s120 H120.agree H120.board 7 0 200) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s120 4) 7 (s120.reg 0 + addr 200) = _
    apply congrArg (cpuPut (cpuAdvance s120 4) 7)
    rfl
  intro m121 s121 H121 M121 R121_7 K121
  have C121 : Filled m a 38 s121.mem := M121.symm ▸ C120
  have R121_5 := (K121 5 (by decide)).trans R120_5
  have R121_6 := (K121 6 (by decide)).trans R120_6
  have R121_14 := (K121 14 (by decide)).trans R120_14
  refine aluStep ha H121 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode484 _ H121.board) rfl 6 (by decide)
    (addr (width a 14)) (retireTimes _ s121 H121.agree H121.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s121 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s121.reg 6) (s121.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s121 4) 6)
    rw [lowMul,R121_6,R121_7,← BitVec.ofNat_mul] <;> rfl
  intro m122 s122 H122 M122 R122_6 K122
  have C122 : Filled m a 38 s122.mem := M122.symm ▸ C121
  have R122_5 := (K122 5 (by decide)).trans R121_5
  have R122_14 := (K122 14 (by decide)).trans R121_14
  refine aluStep ha H122 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode488 _ H122.board) rfl 5 (by decide)
    (addr (pos a 15)) (retireAdd _ s122 H122.agree H122.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s122 4) 5 (s122.reg 5 + s122.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s122 4) 5)
    rw [R122_5,R122_6,← BitVec.ofNat_add];rfl
  intro m123 s123 H123 M123 R123_5 K123
  have C123 : Filled m a 38 s123.mem := M123.symm ▸ C122
  have R123_14 := (K123 14 (by decide)).trans R122_14
  exact block123 ha he ok H123 C123 R123_5 R123_14

private theorem block98 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m98 : SailMachine} {s98 : CPU} (H98 : Ready e m a 392 m98 s98) (C98 : Filled m a 31 s98.mem)
    (R98_5 : s98.reg 5 = (addr (pos a 12)))
    (R98_14 : s98.reg 14 = (addr (a.node + 5688)))
    : Runs e m a m98 s98 ((bodyLog e a).drop 95) := by
  refine write ha he ok H98 C98 (by unfold words;omega) 5 12 464
    (by decide) (by decide) (by decide) (decode392 _ H98.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H98]
    exact (BitVec.ofNat_add a.node 464).symm
  · exact R98_5
  intro m99 s99 H99 C99 K99
  have R99_5 := (K99 5).trans R98_5
  have R99_14 := (K99 14).trans R98_14
  refine aluStep ha H99 (addi 6 0 1) (by decide) (by decide) (by decide) (decode396 _ H99.board) rfl 6 (by decide)
    (addr 1) (retireAddi _ s99 H99.agree H99.board 6 0 1) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s99 4) 6 (s99.reg 0 + addr 1) = _
    apply congrArg (cpuPut (cpuAdvance s99 4) 6)
    rfl
  intro m100 s100 H100 M100 R100_6 K100
  have C100 : Filled m a 32 s100.mem := M100.symm ▸ C99
  have R100_5 := (K100 5 (by decide)).trans R99_5
  have R100_14 := (K100 14 (by decide)).trans R99_14
  refine write ha he ok H100 C100 (by unfold words;omega) 6 12 472
    (by decide) (by decide) (by decide) (decode400 _ H100.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H100]
    exact (BitVec.ofNat_add a.node 472).symm
  · exact R100_6
  intro m101 s101 H101 C101 K101
  have R101_5 := (K101 5).trans R100_5
  have R101_14 := (K101 14).trans R100_14
  refine readRoom ha he ok H101 C101 (by decide) 6 (by decide) .dbSlots 80 rfl
    (by decide) (by decide) (by decide) (decode404 _ H101.board) _ ?_
  intro m102 s102 H102 C102 R102_6 K102
  have R102_5 := (K102 5 (by decide)).trans R101_5
  have R102_14 := (K102 14 (by decide)).trans R101_14
  refine aluStep ha H102 (addi 7 0 104) (by decide) (by decide) (by decide) (decode408 _ H102.board) rfl 7 (by decide)
    (addr 104) (retireAddi _ s102 H102.agree H102.board 7 0 104) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s102 4) 7 (s102.reg 0 + addr 104) = _
    apply congrArg (cpuPut (cpuAdvance s102 4) 7)
    rfl
  intro m103 s103 H103 M103 R103_7 K103
  have C103 : Filled m a 33 s103.mem := M103.symm ▸ C102
  have R103_5 := (K103 5 (by decide)).trans R102_5
  have R103_6 := (K103 6 (by decide)).trans R102_6
  have R103_14 := (K103 14 (by decide)).trans R102_14
  refine aluStep ha H103 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode412 _ H103.board) rfl 6 (by decide)
    (addr ((a.r .dbSlots).toNat * 104)) (retireTimes _ s103 H103.agree H103.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s103 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s103.reg 6) (s103.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s103 4) 6)
    rw [lowMul,R103_6,R103_7,← BitVec.ofNat_mul] <;> rfl
  intro m104 s104 H104 M104 R104_6 K104
  have C104 : Filled m a 33 s104.mem := M104.symm ▸ C103
  have R104_5 := (K104 5 (by decide)).trans R103_5
  have R104_14 := (K104 14 (by decide)).trans R103_14
  refine readRoom ha he ok H104 C104 (by decide) 7 (by decide) .dbRoots 88 rfl
    (by decide) (by decide) (by decide) (decode416 _ H104.board) _ ?_
  intro m105 s105 H105 C105 R105_7 K105
  have R105_5 := (K105 5 (by decide)).trans R104_5
  have R105_6 := (K105 6 (by decide)).trans R104_6
  have R105_14 := (K105 14 (by decide)).trans R104_14
  refine aluStep ha H105 (shift 7 7 3 .SLLI) (by decide) (by decide) (by decide) (decode420 _ H105.board) rfl 7 (by decide)
    (addr ((a.r .dbRoots).toNat * 8)) (retireSll _ s105 H105.agree H105.board 7 7 3) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s105 4) 7 (s105.reg 7 <<< (3:Nat)) = _
    apply congrArg (cpuPut (cpuAdvance s105 4) 7)
    rw [R105_7,rootScale] <;> rfl
  intro m106 s106 H106 M106 R106_7 K106
  have C106 : Filled m a 33 s106.mem := M106.symm ▸ C105
  have R106_5 := (K106 5 (by decide)).trans R105_5
  have R106_6 := (K106 6 (by decide)).trans R105_6
  have R106_14 := (K106 14 (by decide)).trans R105_14
  refine aluStep ha H106 (alu 6 6 7 .ADD) (by decide) (by decide) (by decide) (decode424 _ H106.board) rfl 6 (by decide)
    (addr ((a.r .dbRoots).toNat * 8 + (a.r .dbSlots).toNat * 104)) (retireAdd _ s106 H106.agree H106.board 6 6 7) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s106 4) 6 (s106.reg 6 + s106.reg 7) = _
    apply congrArg (cpuPut (cpuAdvance s106 4) 6)
    rw [R106_6,R106_7,BitVec.add_comm,← BitVec.ofNat_add]
  intro m107 s107 H107 M107 R107_6 K107
  have C107 : Filled m a 33 s107.mem := M107.symm ▸ C106
  have R107_5 := (K107 5 (by decide)).trans R106_5
  have R107_14 := (K107 14 (by decide)).trans R106_14
  refine aluStep ha H107 (addi 6 6 64) (by decide) (by decide) (by decide) (decode428 _ H107.board) rfl 6 (by decide)
    (addr (width a 12)) (retireAddi _ s107 H107.agree H107.board 6 6 64) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s107 4) 6 (s107.reg 6 + addr 64) = _
    apply congrArg (cpuPut (cpuAdvance s107 4) 6)
    rw [R107_6,← BitVec.ofNat_add];rfl
  intro m108 s108 H108 M108 R108_6 K108
  have C108 : Filled m a 33 s108.mem := M108.symm ▸ C107
  have R108_5 := (K108 5 (by decide)).trans R107_5
  have R108_14 := (K108 14 (by decide)).trans R107_14
  refine aluStep ha H108 (alu 7 12 5 .ADD) (by decide) (by decide) (by decide) (decode432 _ H108.board) rfl 7 (by decide)
    (addr (a.node + pos a 12)) (retireAdd _ s108 H108.agree H108.board 7 12 5) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s108 4) 7 (s108.reg 12 + s108.reg 5) = _
    apply congrArg (cpuPut (cpuAdvance s108 4) 7)
    rw [ptrOut ha H108,R108_5,← BitVec.ofNat_add]
  intro m109 s109 H109 M109 R109_7 K109
  have C109 : Filled m a 33 s109.mem := M109.symm ▸ C108
  have R109_5 := (K109 5 (by decide)).trans R108_5
  have R109_6 := (K109 6 (by decide)).trans R108_6
  have R109_14 := (K109 14 (by decide)).trans R108_14
  refine write ha he ok H109 C109 (by unfold words;omega) 6 7 0
    (by decide) (by decide) (by decide) (decode436 _ H109.board) ?_ ?_ _ ?_
  · rw [R109_7]
    change (addr (a.node + pos a 12)) + addr 0 = addr (cell a 33)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R109_6
  intro m110 s110 H110 C110 K110
  have R110_5 := (K110 5).trans R109_5
  have R110_6 := (K110 6).trans R109_6
  have R110_14 := (K110 14).trans R109_14
  refine aluStep ha H110 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode440 _ H110.board) rfl 5 (by decide)
    (addr (pos a 13)) (retireAdd _ s110 H110.agree H110.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s110 4) 5 (s110.reg 5 + s110.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s110 4) 5)
    rw [R110_5,R110_6,← BitVec.ofNat_add];rfl
  intro m111 s111 H111 M111 R111_5 K111
  have C111 : Filled m a 34 s111.mem := M111.symm ▸ C110
  have R111_14 := (K111 14 (by decide)).trans R110_14
  exact block111 ha he ok H111 C111 R111_5 R111_14

private theorem block86 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m86 : SailMachine} {s86 : CPU} (H86 : Ready e m a 344 m86 s86) (C86 : Filled m a 26 s86.mem)
    (R86_5 : s86.reg 5 = (addr (pos a 11)))
    (R86_14 : s86.reg 14 = (addr (a.node + 5688)))
    : Runs e m a m86 s86 ((bodyLog e a).drop 83) := by
  refine write ha he ok H86 C86 (by unfold words;omega) 5 12 408
    (by decide) (by decide) (by decide) (decode344 _ H86.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H86]
    exact (BitVec.ofNat_add a.node 408).symm
  · exact R86_5
  intro m87 s87 H87 C87 K87
  have R87_5 := (K87 5).trans R86_5
  have R87_14 := (K87 14).trans R86_14
  refine aluStep ha H87 (addi 6 0 1) (by decide) (by decide) (by decide) (decode348 _ H87.board) rfl 6 (by decide)
    (addr 1) (retireAddi _ s87 H87.agree H87.board 6 0 1) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s87 4) 6 (s87.reg 0 + addr 1) = _
    apply congrArg (cpuPut (cpuAdvance s87 4) 6)
    rfl
  intro m88 s88 H88 M88 R88_6 K88
  have C88 : Filled m a 27 s88.mem := M88.symm ▸ C87
  have R88_5 := (K88 5 (by decide)).trans R87_5
  have R88_14 := (K88 14 (by decide)).trans R87_14
  refine write ha he ok H88 C88 (by unfold words;omega) 6 12 416
    (by decide) (by decide) (by decide) (decode352 _ H88.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H88]
    exact (BitVec.ofNat_add a.node 416).symm
  · exact R88_6
  intro m89 s89 H89 C89 K89
  have R89_5 := (K89 5).trans R88_5
  have R89_14 := (K89 14).trans R88_14
  refine readRoom ha he ok H89 C89 (by decide) 6 (by decide) .engineBytes 72 rfl
    (by decide) (by decide) (by decide) (decode356 _ H89.board) _ ?_
  intro m90 s90 H90 C90 R90_6 K90
  have R90_5 := (K90 5 (by decide)).trans R89_5
  have R90_14 := (K90 14 (by decide)).trans R89_14
  refine aluStep ha H90 (addi 6 6 31) (by decide) (by decide) (by decide) (decode360 _ H90.board) rfl 6 (by decide)
    ((addr (a.r .engineBytes).toNat) + addr 31) (retireAddi _ s90 H90.agree H90.board 6 6 31) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s90 4) 6 (s90.reg 6 + addr 31) = _
    apply congrArg (cpuPut (cpuAdvance s90 4) 6)
    rw [R90_6]
  intro m91 s91 H91 M91 R91_6 K91
  have C91 : Filled m a 28 s91.mem := M91.symm ▸ C90
  have R91_5 := (K91 5 (by decide)).trans R90_5
  have R91_14 := (K91 14 (by decide)).trans R90_14
  refine aluStep ha H91 (immediate 6 6 4088 .ANDI) (by decide) (by decide) (by decide) (decode364 _ H91.board) rfl 6 (by decide)
    (addr (width a 11)) (lantern_seen_size.retireAndi _ s91 H91.agree H91.board 6 6 4088) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s91 4) 6 (s91.reg 6 &&& (-8#64)) = _
    apply congrArg (cpuPut (cpuAdvance s91 4) 6)
    rw [R91_6];exact listWord (a.r .engineBytes).toNat
  intro m92 s92 H92 M92 R92_6 K92
  have C92 : Filled m a 28 s92.mem := M92.symm ▸ C91
  have R92_5 := (K92 5 (by decide)).trans R91_5
  have R92_14 := (K92 14 (by decide)).trans R91_14
  refine aluStep ha H92 (alu 7 12 5 .ADD) (by decide) (by decide) (by decide) (decode368 _ H92.board) rfl 7 (by decide)
    (addr (a.node + pos a 11)) (retireAdd _ s92 H92.agree H92.board 7 12 5) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s92 4) 7 (s92.reg 12 + s92.reg 5) = _
    apply congrArg (cpuPut (cpuAdvance s92 4) 7)
    rw [ptrOut ha H92,R92_5,← BitVec.ofNat_add]
  intro m93 s93 H93 M93 R93_7 K93
  have C93 : Filled m a 28 s93.mem := M93.symm ▸ C92
  have R93_5 := (K93 5 (by decide)).trans R92_5
  have R93_6 := (K93 6 (by decide)).trans R92_6
  have R93_14 := (K93 14 (by decide)).trans R92_14
  refine write ha he ok H93 C93 (by unfold words;omega) 6 7 0
    (by decide) (by decide) (by decide) (decode372 _ H93.board) ?_ ?_ _ ?_
  · rw [R93_7]
    change (addr (a.node + pos a 11)) + addr 0 = addr (cell a 28)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R93_6
  intro m94 s94 H94 C94 K94
  have R94_5 := (K94 5).trans R93_5
  have R94_6 := (K94 6).trans R93_6
  have R94_7 := (K94 7).trans R93_7
  have R94_14 := (K94 14).trans R93_14
  refine aluStep ha H94 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode376 _ H94.board) rfl 5 (by decide)
    (addr (pos a 12)) (retireAdd _ s94 H94.agree H94.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s94 4) 5 (s94.reg 5 + s94.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s94 4) 5)
    rw [R94_5,R94_6,← BitVec.ofNat_add];rfl
  intro m95 s95 H95 M95 R95_5 K95
  have C95 : Filled m a 29 s95.mem := M95.symm ▸ C94
  have R95_7 := (K95 7 (by decide)).trans R94_7
  have R95_14 := (K95 14 (by decide)).trans R94_14
  refine aluStep ha H95 (addi 6 0 24) (by decide) (by decide) (by decide) (decode380 _ H95.board) rfl 6 (by decide)
    (addr 24) (retireAddi _ s95 H95.agree H95.board 6 0 24) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s95 4) 6 (s95.reg 0 + addr 24) = _
    apply congrArg (cpuPut (cpuAdvance s95 4) 6)
    rfl
  intro m96 s96 H96 M96 R96_6 K96
  have C96 : Filled m a 29 s96.mem := M96.symm ▸ C95
  have R96_5 := (K96 5 (by decide)).trans R95_5
  have R96_7 := (K96 7 (by decide)).trans R95_7
  have R96_14 := (K96 14 (by decide)).trans R95_14
  refine write ha he ok H96 C96 (by unfold words;omega) 6 7 8
    (by decide) (by decide) (by decide) (decode384 _ H96.board) ?_ ?_ _ ?_
  · rw [R96_7]
    change (addr (a.node + pos a 11)) + addr 8 = addr (cell a 29)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R96_6
  intro m97 s97 H97 C97 K97
  have R97_5 := (K97 5).trans R96_5
  have R97_7 := (K97 7).trans R96_7
  have R97_14 := (K97 14).trans R96_14
  refine write ha he ok H97 C97 (by unfold words;omega) 0 7 16
    (by decide) (by decide) (by decide) (decode388 _ H97.board) ?_ ?_ _ ?_
  · rw [R97_7]
    change (addr (a.node + pos a 11)) + addr 16 = addr (cell a 30)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · rfl
  intro m98 s98 H98 C98 K98
  have R98_5 := (K98 5).trans R97_5
  have R98_14 := (K98 14).trans R97_14
  exact block98 ha he ok H98 C98 R98_5 R98_14

private theorem block74 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m74 : SailMachine} {s74 : CPU} (H74 : Ready e m a 296 m74 s74) (C74 : Filled m a 21 s74.mem)
    (R74_5 : s74.reg 5 = (addr (pos a 10)))
    (R74_14 : s74.reg 14 = (addr (a.node + 5688)))
    : Runs e m a m74 s74 ((bodyLog e a).drop 71) := by
  refine write ha he ok H74 C74 (by unfold words;omega) 5 12 152
    (by decide) (by decide) (by decide) (decode296 _ H74.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H74]
    exact (BitVec.ofNat_add a.node 152).symm
  · exact R74_5
  intro m75 s75 H75 C75 K75
  have R75_5 := (K75 5).trans R74_5
  have R75_14 := (K75 14).trans R74_14
  refine aluStep ha H75 (addi 6 0 1) (by decide) (by decide) (by decide) (decode300 _ H75.board) rfl 6 (by decide)
    (addr 1) (retireAddi _ s75 H75.agree H75.board 6 0 1) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s75 4) 6 (s75.reg 0 + addr 1) = _
    apply congrArg (cpuPut (cpuAdvance s75 4) 6)
    rfl
  intro m76 s76 H76 M76 R76_6 K76
  have C76 : Filled m a 22 s76.mem := M76.symm ▸ C75
  have R76_5 := (K76 5 (by decide)).trans R75_5
  have R76_14 := (K76 14 (by decide)).trans R75_14
  refine write ha he ok H76 C76 (by unfold words;omega) 6 12 160
    (by decide) (by decide) (by decide) (decode304 _ H76.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H76]
    exact (BitVec.ofNat_add a.node 160).symm
  · exact R76_6
  intro m77 s77 H77 C77 K77
  have R77_5 := (K77 5).trans R76_5
  have R77_14 := (K77 14).trans R76_14
  refine readRoom ha he ok H77 C77 (by decide) 6 (by decide) .p2pOut 48 rfl
    (by decide) (by decide) (by decide) (decode308 _ H77.board) _ ?_
  intro m78 s78 H78 C78 R78_6 K78
  have R78_5 := (K78 5 (by decide)).trans R77_5
  have R78_14 := (K78 14 (by decide)).trans R77_14
  refine aluStep ha H78 (addi 6 6 31) (by decide) (by decide) (by decide) (decode312 _ H78.board) rfl 6 (by decide)
    ((addr (a.r .p2pOut).toNat) + addr 31) (retireAddi _ s78 H78.agree H78.board 6 6 31) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s78 4) 6 (s78.reg 6 + addr 31) = _
    apply congrArg (cpuPut (cpuAdvance s78 4) 6)
    rw [R78_6]
  intro m79 s79 H79 M79 R79_6 K79
  have C79 : Filled m a 23 s79.mem := M79.symm ▸ C78
  have R79_5 := (K79 5 (by decide)).trans R78_5
  have R79_14 := (K79 14 (by decide)).trans R78_14
  refine aluStep ha H79 (immediate 6 6 4088 .ANDI) (by decide) (by decide) (by decide) (decode316 _ H79.board) rfl 6 (by decide)
    (addr (width a 10)) (lantern_seen_size.retireAndi _ s79 H79.agree H79.board 6 6 4088) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s79 4) 6 (s79.reg 6 &&& (-8#64)) = _
    apply congrArg (cpuPut (cpuAdvance s79 4) 6)
    rw [R79_6];exact listWord (a.r .p2pOut).toNat
  intro m80 s80 H80 M80 R80_6 K80
  have C80 : Filled m a 23 s80.mem := M80.symm ▸ C79
  have R80_5 := (K80 5 (by decide)).trans R79_5
  have R80_14 := (K80 14 (by decide)).trans R79_14
  refine aluStep ha H80 (alu 7 12 5 .ADD) (by decide) (by decide) (by decide) (decode320 _ H80.board) rfl 7 (by decide)
    (addr (a.node + pos a 10)) (retireAdd _ s80 H80.agree H80.board 7 12 5) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s80 4) 7 (s80.reg 12 + s80.reg 5) = _
    apply congrArg (cpuPut (cpuAdvance s80 4) 7)
    rw [ptrOut ha H80,R80_5,← BitVec.ofNat_add]
  intro m81 s81 H81 M81 R81_7 K81
  have C81 : Filled m a 23 s81.mem := M81.symm ▸ C80
  have R81_5 := (K81 5 (by decide)).trans R80_5
  have R81_6 := (K81 6 (by decide)).trans R80_6
  have R81_14 := (K81 14 (by decide)).trans R80_14
  refine write ha he ok H81 C81 (by unfold words;omega) 6 7 0
    (by decide) (by decide) (by decide) (decode324 _ H81.board) ?_ ?_ _ ?_
  · rw [R81_7]
    change (addr (a.node + pos a 10)) + addr 0 = addr (cell a 23)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R81_6
  intro m82 s82 H82 C82 K82
  have R82_5 := (K82 5).trans R81_5
  have R82_6 := (K82 6).trans R81_6
  have R82_7 := (K82 7).trans R81_7
  have R82_14 := (K82 14).trans R81_14
  refine aluStep ha H82 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode328 _ H82.board) rfl 5 (by decide)
    (addr (pos a 11)) (retireAdd _ s82 H82.agree H82.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s82 4) 5 (s82.reg 5 + s82.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s82 4) 5)
    rw [R82_5,R82_6,← BitVec.ofNat_add];rfl
  intro m83 s83 H83 M83 R83_5 K83
  have C83 : Filled m a 24 s83.mem := M83.symm ▸ C82
  have R83_7 := (K83 7 (by decide)).trans R82_7
  have R83_14 := (K83 14 (by decide)).trans R82_14
  refine aluStep ha H83 (addi 6 0 24) (by decide) (by decide) (by decide) (decode332 _ H83.board) rfl 6 (by decide)
    (addr 24) (retireAddi _ s83 H83.agree H83.board 6 0 24) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s83 4) 6 (s83.reg 0 + addr 24) = _
    apply congrArg (cpuPut (cpuAdvance s83 4) 6)
    rfl
  intro m84 s84 H84 M84 R84_6 K84
  have C84 : Filled m a 24 s84.mem := M84.symm ▸ C83
  have R84_5 := (K84 5 (by decide)).trans R83_5
  have R84_7 := (K84 7 (by decide)).trans R83_7
  have R84_14 := (K84 14 (by decide)).trans R83_14
  refine write ha he ok H84 C84 (by unfold words;omega) 6 7 8
    (by decide) (by decide) (by decide) (decode336 _ H84.board) ?_ ?_ _ ?_
  · rw [R84_7]
    change (addr (a.node + pos a 10)) + addr 8 = addr (cell a 24)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R84_6
  intro m85 s85 H85 C85 K85
  have R85_5 := (K85 5).trans R84_5
  have R85_7 := (K85 7).trans R84_7
  have R85_14 := (K85 14).trans R84_14
  refine write ha he ok H85 C85 (by unfold words;omega) 0 7 16
    (by decide) (by decide) (by decide) (decode340 _ H85.board) ?_ ?_ _ ?_
  · rw [R85_7]
    change (addr (a.node + pos a 10)) + addr 16 = addr (cell a 25)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · rfl
  intro m86 s86 H86 C86 K86
  have R86_5 := (K86 5).trans R85_5
  have R86_14 := (K86 14).trans R85_14
  exact block86 ha he ok H86 C86 R86_5 R86_14

private theorem block62 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m62 : SailMachine} {s62 : CPU} (H62 : Ready e m a 248 m62 s62) (C62 : Filled m a 17 s62.mem)
    (R62_5 : s62.reg 5 = (addr (pos a 8)))
    (R62_13 : s62.reg 13 = (addr (a.node + 3592)))
    (R62_14 : s62.reg 14 = (addr (a.node + 5688)))
    : Runs e m a m62 s62 ((bodyLog e a).drop 59) := by
  refine write ha he ok H62 C62 (by unfold words;omega) 5 13 72
    (by decide) (by decide) (by decide) (decode248 _ H62.board) ?_ ?_ _ ?_
  · rw [R62_13]
    change (addr (a.node + 3592)) + addr 72 = addr (cell a 17)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R62_5
  intro m63 s63 H63 C63 K63
  have R63_5 := (K63 5).trans R62_5
  have R63_13 := (K63 13).trans R62_13
  have R63_14 := (K63 14).trans R62_14
  refine write ha he ok H63 C63 (by unfold words;omega) 0 13 80
    (by decide) (by decide) (by decide) (decode252 _ H63.board) ?_ ?_ _ ?_
  · rw [R63_13]
    change (addr (a.node + 3592)) + addr 80 = addr (cell a 18)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · rfl
  intro m64 s64 H64 C64 K64
  have R64_5 := (K64 5).trans R63_5
  have R64_13 := (K64 13).trans R63_13
  have R64_14 := (K64 14).trans R63_14
  refine readRoom ha he ok H64 C64 (by decide) 6 (by decide) .pool 104 rfl
    (by decide) (by decide) (by decide) (decode256 _ H64.board) _ ?_
  intro m65 s65 H65 C65 R65_6 K65
  have R65_5 := (K65 5 (by decide)).trans R64_5
  have R65_13 := (K65 13 (by decide)).trans R64_13
  have R65_14 := (K65 14 (by decide)).trans R64_14
  refine aluStep ha H65 (addi 7 0 96) (by decide) (by decide) (by decide) (decode260 _ H65.board) rfl 7 (by decide)
    (addr 96) (retireAddi _ s65 H65.agree H65.board 7 0 96) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s65 4) 7 (s65.reg 0 + addr 96) = _
    apply congrArg (cpuPut (cpuAdvance s65 4) 7)
    rfl
  intro m66 s66 H66 M66 R66_7 K66
  have C66 : Filled m a 19 s66.mem := M66.symm ▸ C65
  have R66_5 := (K66 5 (by decide)).trans R65_5
  have R66_6 := (K66 6 (by decide)).trans R65_6
  have R66_13 := (K66 13 (by decide)).trans R65_13
  have R66_14 := (K66 14 (by decide)).trans R65_14
  refine aluStep ha H66 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode264 _ H66.board) rfl 6 (by decide)
    (addr (width a 8)) (retireTimes _ s66 H66.agree H66.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s66 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s66.reg 6) (s66.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s66 4) 6)
    rw [lowMul,R66_6,R66_7,← BitVec.ofNat_mul] <;> rfl
  intro m67 s67 H67 M67 R67_6 K67
  have C67 : Filled m a 19 s67.mem := M67.symm ▸ C66
  have R67_5 := (K67 5 (by decide)).trans R66_5
  have R67_13 := (K67 13 (by decide)).trans R66_13
  have R67_14 := (K67 14 (by decide)).trans R66_14
  refine aluStep ha H67 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode268 _ H67.board) rfl 5 (by decide)
    (addr (pos a 9)) (retireAdd _ s67 H67.agree H67.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s67 4) 5 (s67.reg 5 + s67.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s67 4) 5)
    rw [R67_5,R67_6,← BitVec.ofNat_add];rfl
  intro m68 s68 H68 M68 R68_5 K68
  have C68 : Filled m a 19 s68.mem := M68.symm ▸ C67
  have R68_13 := (K68 13 (by decide)).trans R67_13
  have R68_14 := (K68 14 (by decide)).trans R67_14
  refine write ha he ok H68 C68 (by unfold words;omega) 5 13 648
    (by decide) (by decide) (by decide) (decode272 _ H68.board) ?_ ?_ _ ?_
  · rw [R68_13]
    change (addr (a.node + 3592)) + addr 648 = addr (cell a 19)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R68_5
  intro m69 s69 H69 C69 K69
  have R69_5 := (K69 5).trans R68_5
  have R69_13 := (K69 13).trans R68_13
  have R69_14 := (K69 14).trans R68_14
  refine write ha he ok H69 C69 (by unfold words;omega) 0 13 656
    (by decide) (by decide) (by decide) (decode276 _ H69.board) ?_ ?_ _ ?_
  · rw [R69_13]
    change (addr (a.node + 3592)) + addr 656 = addr (cell a 20)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · rfl
  intro m70 s70 H70 C70 K70
  have R70_5 := (K70 5).trans R69_5
  have R70_14 := (K70 14).trans R69_14
  refine readRoom ha he ok H70 C70 (by decide) 6 (by decide) .proposers 112 rfl
    (by decide) (by decide) (by decide) (decode280 _ H70.board) _ ?_
  intro m71 s71 H71 C71 R71_6 K71
  have R71_5 := (K71 5 (by decide)).trans R70_5
  have R71_14 := (K71 14 (by decide)).trans R70_14
  refine aluStep ha H71 (addi 7 0 136) (by decide) (by decide) (by decide) (decode284 _ H71.board) rfl 7 (by decide)
    (addr 136) (retireAddi _ s71 H71.agree H71.board 7 0 136) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s71 4) 7 (s71.reg 0 + addr 136) = _
    apply congrArg (cpuPut (cpuAdvance s71 4) 7)
    rfl
  intro m72 s72 H72 M72 R72_7 K72
  have C72 : Filled m a 21 s72.mem := M72.symm ▸ C71
  have R72_5 := (K72 5 (by decide)).trans R71_5
  have R72_6 := (K72 6 (by decide)).trans R71_6
  have R72_14 := (K72 14 (by decide)).trans R71_14
  refine aluStep ha H72 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode288 _ H72.board) rfl 6 (by decide)
    (addr (width a 9)) (retireTimes _ s72 H72.agree H72.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s72 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s72.reg 6) (s72.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s72 4) 6)
    rw [lowMul,R72_6,R72_7,← BitVec.ofNat_mul] <;> rfl
  intro m73 s73 H73 M73 R73_6 K73
  have C73 : Filled m a 21 s73.mem := M73.symm ▸ C72
  have R73_5 := (K73 5 (by decide)).trans R72_5
  have R73_14 := (K73 14 (by decide)).trans R72_14
  refine aluStep ha H73 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode292 _ H73.board) rfl 5 (by decide)
    (addr (pos a 10)) (retireAdd _ s73 H73.agree H73.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s73 4) 5 (s73.reg 5 + s73.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s73 4) 5)
    rw [R73_5,R73_6,← BitVec.ofNat_add];rfl
  intro m74 s74 H74 M74 R74_5 K74
  have C74 : Filled m a 21 s74.mem := M74.symm ▸ C73
  have R74_14 := (K74 14 (by decide)).trans R73_14
  exact block74 ha he ok H74 C74 R74_5 R74_14

private theorem block50 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m50 : SailMachine} {s50 : CPU} (H50 : Ready e m a 200 m50 s50) (C50 : Filled m a 13 s50.mem)
    (R50_5 : s50.reg 5 = (addr (pos a 6)))
    (R50_13 : s50.reg 13 = (addr (a.node + 3592)))
    (R50_14 : s50.reg 14 = (addr (a.node + 5688)))
    : Runs e m a m50 s50 ((bodyLog e a).drop 47) := by
  refine write ha he ok H50 C50 (by unfold words;omega) 5 12 256
    (by decide) (by decide) (by decide) (decode200 _ H50.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H50]
    exact (BitVec.ofNat_add a.node 256).symm
  · exact R50_5
  intro m51 s51 H51 C51 K51
  have R51_5 := (K51 5).trans R50_5
  have R51_13 := (K51 13).trans R50_13
  have R51_14 := (K51 14).trans R50_14
  refine write ha he ok H51 C51 (by unfold words;omega) 0 12 264
    (by decide) (by decide) (by decide) (decode204 _ H51.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H51]
    exact (BitVec.ofNat_add a.node 264).symm
  · rfl
  intro m52 s52 H52 C52 K52
  have R52_5 := (K52 5).trans R51_5
  have R52_13 := (K52 13).trans R51_13
  have R52_14 := (K52 14).trans R51_14
  refine readRoom ha he ok H52 C52 (by decide) 6 (by decide) .blobs 64 rfl
    (by decide) (by decide) (by decide) (decode208 _ H52.board) _ ?_
  intro m53 s53 H53 C53 R53_6 K53
  have R53_5 := (K53 5 (by decide)).trans R52_5
  have R53_13 := (K53 13 (by decide)).trans R52_13
  have R53_14 := (K53 14 (by decide)).trans R52_14
  refine aluStep ha H53 (addi 7 0 72) (by decide) (by decide) (by decide) (decode212 _ H53.board) rfl 7 (by decide)
    (addr 72) (retireAddi _ s53 H53.agree H53.board 7 0 72) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s53 4) 7 (s53.reg 0 + addr 72) = _
    apply congrArg (cpuPut (cpuAdvance s53 4) 7)
    rfl
  intro m54 s54 H54 M54 R54_7 K54
  have C54 : Filled m a 15 s54.mem := M54.symm ▸ C53
  have R54_5 := (K54 5 (by decide)).trans R53_5
  have R54_6 := (K54 6 (by decide)).trans R53_6
  have R54_13 := (K54 13 (by decide)).trans R53_13
  have R54_14 := (K54 14 (by decide)).trans R53_14
  refine aluStep ha H54 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode216 _ H54.board) rfl 6 (by decide)
    (addr (width a 6)) (retireTimes _ s54 H54.agree H54.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s54 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s54.reg 6) (s54.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s54 4) 6)
    rw [lowMul,R54_6,R54_7,← BitVec.ofNat_mul] <;> rfl
  intro m55 s55 H55 M55 R55_6 K55
  have C55 : Filled m a 15 s55.mem := M55.symm ▸ C54
  have R55_5 := (K55 5 (by decide)).trans R54_5
  have R55_13 := (K55 13 (by decide)).trans R54_13
  have R55_14 := (K55 14 (by decide)).trans R54_14
  refine aluStep ha H55 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode220 _ H55.board) rfl 5 (by decide)
    (addr (pos a 7)) (retireAdd _ s55 H55.agree H55.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s55 4) 5 (s55.reg 5 + s55.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s55 4) 5)
    rw [R55_5,R55_6,← BitVec.ofNat_add];rfl
  intro m56 s56 H56 M56 R56_5 K56
  have C56 : Filled m a 15 s56.mem := M56.symm ▸ C55
  have R56_13 := (K56 13 (by decide)).trans R55_13
  have R56_14 := (K56 14 (by decide)).trans R55_14
  refine write ha he ok H56 C56 (by unfold words;omega) 5 13 0
    (by decide) (by decide) (by decide) (decode224 _ H56.board) ?_ ?_ _ ?_
  · rw [R56_13]
    change (addr (a.node + 3592)) + addr 0 = addr (cell a 15)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · exact R56_5
  intro m57 s57 H57 C57 K57
  have R57_5 := (K57 5).trans R56_5
  have R57_13 := (K57 13).trans R56_13
  have R57_14 := (K57 14).trans R56_14
  refine write ha he ok H57 C57 (by unfold words;omega) 0 13 8
    (by decide) (by decide) (by decide) (decode228 _ H57.board) ?_ ?_ _ ?_
  · rw [R57_13]
    change (addr (a.node + 3592)) + addr 8 = addr (cell a 16)
    rw [← BitVec.ofNat_add,Nat.add_assoc];rfl
  · rfl
  intro m58 s58 H58 C58 K58
  have R58_5 := (K58 5).trans R57_5
  have R58_13 := (K58 13).trans R57_13
  have R58_14 := (K58 14).trans R57_14
  refine readRoom ha he ok H58 C58 (by decide) 6 (by decide) .apiStreams 96 rfl
    (by decide) (by decide) (by decide) (decode232 _ H58.board) _ ?_
  intro m59 s59 H59 C59 R59_6 K59
  have R59_5 := (K59 5 (by decide)).trans R58_5
  have R59_13 := (K59 13 (by decide)).trans R58_13
  have R59_14 := (K59 14 (by decide)).trans R58_14
  refine aluStep ha H59 (addi 7 0 720) (by decide) (by decide) (by decide) (decode236 _ H59.board) rfl 7 (by decide)
    (addr 720) (retireAddi _ s59 H59.agree H59.board 7 0 720) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s59 4) 7 (s59.reg 0 + addr 720) = _
    apply congrArg (cpuPut (cpuAdvance s59 4) 7)
    rfl
  intro m60 s60 H60 M60 R60_7 K60
  have C60 : Filled m a 17 s60.mem := M60.symm ▸ C59
  have R60_5 := (K60 5 (by decide)).trans R59_5
  have R60_6 := (K60 6 (by decide)).trans R59_6
  have R60_13 := (K60 13 (by decide)).trans R59_13
  have R60_14 := (K60 14 (by decide)).trans R59_14
  refine aluStep ha H60 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode240 _ H60.board) rfl 6 (by decide)
    (addr (width a 7)) (retireTimes _ s60 H60.agree H60.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s60 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s60.reg 6) (s60.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s60 4) 6)
    rw [lowMul,R60_6,R60_7,← BitVec.ofNat_mul] <;> rfl
  intro m61 s61 H61 M61 R61_6 K61
  have C61 : Filled m a 17 s61.mem := M61.symm ▸ C60
  have R61_5 := (K61 5 (by decide)).trans R60_5
  have R61_13 := (K61 13 (by decide)).trans R60_13
  have R61_14 := (K61 14 (by decide)).trans R60_14
  refine aluStep ha H61 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode244 _ H61.board) rfl 5 (by decide)
    (addr (pos a 8)) (retireAdd _ s61 H61.agree H61.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s61 4) 5 (s61.reg 5 + s61.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s61 4) 5)
    rw [R61_5,R61_6,← BitVec.ofNat_add];rfl
  intro m62 s62 H62 M62 R62_5 K62
  have C62 : Filled m a 17 s62.mem := M62.symm ▸ C61
  have R62_13 := (K62 13 (by decide)).trans R61_13
  have R62_14 := (K62 14 (by decide)).trans R61_14
  exact block62 ha he ok H62 C62 R62_5 R62_13 R62_14

private theorem block39 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m39 : SailMachine} {s39 : CPU} (H39 : Ready e m a 156 m39 s39) (C39 : Filled m a 9 s39.mem)
    (R39_5 : s39.reg 5 = (addr (pos a 4)))
    (R39_13 : s39.reg 13 = (addr (a.node + 3592)))
    (R39_14 : s39.reg 14 = (addr (a.node + 5688)))
    (R39_28 : s39.reg 28 = (addr (NodeSize.streamStride a.r)))
    : Runs e m a m39 s39 ((bodyLog e a).drop 36) := by
  refine write ha he ok H39 C39 (by unfold words;omega) 5 12 136
    (by decide) (by decide) (by decide) (decode156 _ H39.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H39]
    exact (BitVec.ofNat_add a.node 136).symm
  · exact R39_5
  intro m40 s40 H40 C40 K40
  have R40_5 := (K40 5).trans R39_5
  have R40_13 := (K40 13).trans R39_13
  have R40_14 := (K40 14).trans R39_14
  have R40_28 := (K40 28).trans R39_28
  refine write ha he ok H40 C40 (by unfold words;omega) 0 12 144
    (by decide) (by decide) (by decide) (decode160 _ H40.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H40]
    exact (BitVec.ofNat_add a.node 144).symm
  · rfl
  intro m41 s41 H41 C41 K41
  have R41_5 := (K41 5).trans R40_5
  have R41_13 := (K41 13).trans R40_13
  have R41_14 := (K41 14).trans R40_14
  have R41_28 := (K41 28).trans R40_28
  refine readRoom ha he ok H41 C41 (by decide) 6 (by decide) .streams 32 rfl
    (by decide) (by decide) (by decide) (decode164 _ H41.board) _ ?_
  intro m42 s42 H42 C42 R42_6 K42
  have R42_5 := (K42 5 (by decide)).trans R41_5
  have R42_13 := (K42 13 (by decide)).trans R41_13
  have R42_14 := (K42 14 (by decide)).trans R41_14
  have R42_28 := (K42 28 (by decide)).trans R41_28
  refine aluStep ha H42 (times 6 6 28 lowOp) (by decide) (by decide) (by decide) (decode168 _ H42.board) rfl 6 (by decide)
    (addr (width a 4)) (retireTimes _ s42 H42.agree H42.board 6 6 28 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s42 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s42.reg 6) (s42.reg 28) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s42 4) 6)
    rw [lowMul,R42_6,R42_28,← BitVec.ofNat_mul] <;> rfl
  intro m43 s43 H43 M43 R43_6 K43
  have C43 : Filled m a 11 s43.mem := M43.symm ▸ C42
  have R43_5 := (K43 5 (by decide)).trans R42_5
  have R43_13 := (K43 13 (by decide)).trans R42_13
  have R43_14 := (K43 14 (by decide)).trans R42_14
  refine aluStep ha H43 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode172 _ H43.board) rfl 5 (by decide)
    (addr (pos a 5)) (retireAdd _ s43 H43.agree H43.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s43 4) 5 (s43.reg 5 + s43.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s43 4) 5)
    rw [R43_5,R43_6,← BitVec.ofNat_add];rfl
  intro m44 s44 H44 M44 R44_5 K44
  have C44 : Filled m a 11 s44.mem := M44.symm ▸ C43
  have R44_13 := (K44 13 (by decide)).trans R43_13
  have R44_14 := (K44 14 (by decide)).trans R43_14
  refine write ha he ok H44 C44 (by unfold words;omega) 5 12 224
    (by decide) (by decide) (by decide) (decode176 _ H44.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H44]
    exact (BitVec.ofNat_add a.node 224).symm
  · exact R44_5
  intro m45 s45 H45 C45 K45
  have R45_5 := (K45 5).trans R44_5
  have R45_13 := (K45 13).trans R44_13
  have R45_14 := (K45 14).trans R44_14
  refine write ha he ok H45 C45 (by unfold words;omega) 0 12 232
    (by decide) (by decide) (by decide) (decode180 _ H45.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H45]
    exact (BitVec.ofNat_add a.node 232).symm
  · rfl
  intro m46 s46 H46 C46 K46
  have R46_5 := (K46 5).trans R45_5
  have R46_13 := (K46 13).trans R45_13
  have R46_14 := (K46 14).trans R45_14
  refine readRoom ha he ok H46 C46 (by decide) 6 (by decide) .messages 56 rfl
    (by decide) (by decide) (by decide) (decode184 _ H46.board) _ ?_
  intro m47 s47 H47 C47 R47_6 K47
  have R47_5 := (K47 5 (by decide)).trans R46_5
  have R47_13 := (K47 13 (by decide)).trans R46_13
  have R47_14 := (K47 14 (by decide)).trans R46_14
  refine aluStep ha H47 (addi 7 0 96) (by decide) (by decide) (by decide) (decode188 _ H47.board) rfl 7 (by decide)
    (addr 96) (retireAddi _ s47 H47.agree H47.board 7 0 96) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s47 4) 7 (s47.reg 0 + addr 96) = _
    apply congrArg (cpuPut (cpuAdvance s47 4) 7)
    rfl
  intro m48 s48 H48 M48 R48_7 K48
  have C48 : Filled m a 13 s48.mem := M48.symm ▸ C47
  have R48_5 := (K48 5 (by decide)).trans R47_5
  have R48_6 := (K48 6 (by decide)).trans R47_6
  have R48_13 := (K48 13 (by decide)).trans R47_13
  have R48_14 := (K48 14 (by decide)).trans R47_14
  refine aluStep ha H48 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode192 _ H48.board) rfl 6 (by decide)
    (addr (width a 5)) (retireTimes _ s48 H48.agree H48.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s48 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s48.reg 6) (s48.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s48 4) 6)
    rw [lowMul,R48_6,R48_7,← BitVec.ofNat_mul] <;> rfl
  intro m49 s49 H49 M49 R49_6 K49
  have C49 : Filled m a 13 s49.mem := M49.symm ▸ C48
  have R49_5 := (K49 5 (by decide)).trans R48_5
  have R49_13 := (K49 13 (by decide)).trans R48_13
  have R49_14 := (K49 14 (by decide)).trans R48_14
  refine aluStep ha H49 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode196 _ H49.board) rfl 5 (by decide)
    (addr (pos a 6)) (retireAdd _ s49 H49.agree H49.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s49 4) 5 (s49.reg 5 + s49.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s49 4) 5)
    rw [R49_5,R49_6,← BitVec.ofNat_add];rfl
  intro m50 s50 H50 M50 R50_5 K50
  have C50 : Filled m a 13 s50.mem := M50.symm ▸ C49
  have R50_13 := (K50 13 (by decide)).trans R49_13
  have R50_14 := (K50 14 (by decide)).trans R49_14
  exact block50 ha he ok H50 C50 R50_5 R50_13 R50_14

private theorem block27 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m27 : SailMachine} {s27 : CPU} (H27 : Ready e m a 108 m27 s27) (C27 : Filled m a 5 s27.mem)
    (R27_5 : s27.reg 5 = (addr (pos a 2)))
    (R27_13 : s27.reg 13 = (addr (a.node + 3592)))
    (R27_14 : s27.reg 14 = (addr (a.node + 5688)))
    (R27_28 : s27.reg 28 = (addr (NodeSize.streamStride a.r)))
    : Runs e m a m27 s27 ((bodyLog e a).drop 24) := by
  refine write ha he ok H27 C27 (by unfold words;omega) 5 12 96
    (by decide) (by decide) (by decide) (decode108 _ H27.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H27]
    exact (BitVec.ofNat_add a.node 96).symm
  · exact R27_5
  intro m28 s28 H28 C28 K28
  have R28_5 := (K28 5).trans R27_5
  have R28_13 := (K28 13).trans R27_13
  have R28_14 := (K28 14).trans R27_14
  have R28_28 := (K28 28).trans R27_28
  refine write ha he ok H28 C28 (by unfold words;omega) 0 12 104
    (by decide) (by decide) (by decide) (decode112 _ H28.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H28]
    exact (BitVec.ofNat_add a.node 104).symm
  · rfl
  intro m29 s29 H29 C29 K29
  have R29_5 := (K29 5).trans R28_5
  have R29_13 := (K29 13).trans R28_13
  have R29_14 := (K29 14).trans R28_14
  have R29_28 := (K29 28).trans R28_28
  refine readRoom ha he ok H29 C29 (by decide) 6 (by decide) .powBlocks 16 rfl
    (by decide) (by decide) (by decide) (decode116 _ H29.board) _ ?_
  intro m30 s30 H30 C30 R30_6 K30
  have R30_5 := (K30 5 (by decide)).trans R29_5
  have R30_13 := (K30 13 (by decide)).trans R29_13
  have R30_14 := (K30 14 (by decide)).trans R29_14
  have R30_28 := (K30 28 (by decide)).trans R29_28
  refine aluStep ha H30 (addi 7 0 96) (by decide) (by decide) (by decide) (decode120 _ H30.board) rfl 7 (by decide)
    (addr 96) (retireAddi _ s30 H30.agree H30.board 7 0 96) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s30 4) 7 (s30.reg 0 + addr 96) = _
    apply congrArg (cpuPut (cpuAdvance s30 4) 7)
    rfl
  intro m31 s31 H31 M31 R31_7 K31
  have C31 : Filled m a 7 s31.mem := M31.symm ▸ C30
  have R31_5 := (K31 5 (by decide)).trans R30_5
  have R31_6 := (K31 6 (by decide)).trans R30_6
  have R31_13 := (K31 13 (by decide)).trans R30_13
  have R31_14 := (K31 14 (by decide)).trans R30_14
  have R31_28 := (K31 28 (by decide)).trans R30_28
  refine aluStep ha H31 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode124 _ H31.board) rfl 6 (by decide)
    (addr (width a 2)) (retireTimes _ s31 H31.agree H31.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s31 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s31.reg 6) (s31.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s31 4) 6)
    rw [lowMul,R31_6,R31_7,← BitVec.ofNat_mul] <;> rfl
  intro m32 s32 H32 M32 R32_6 K32
  have C32 : Filled m a 7 s32.mem := M32.symm ▸ C31
  have R32_5 := (K32 5 (by decide)).trans R31_5
  have R32_13 := (K32 13 (by decide)).trans R31_13
  have R32_14 := (K32 14 (by decide)).trans R31_14
  have R32_28 := (K32 28 (by decide)).trans R31_28
  refine aluStep ha H32 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode128 _ H32.board) rfl 5 (by decide)
    (addr (pos a 3)) (retireAdd _ s32 H32.agree H32.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s32 4) 5 (s32.reg 5 + s32.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s32 4) 5)
    rw [R32_5,R32_6,← BitVec.ofNat_add];rfl
  intro m33 s33 H33 M33 R33_5 K33
  have C33 : Filled m a 7 s33.mem := M33.symm ▸ C32
  have R33_13 := (K33 13 (by decide)).trans R32_13
  have R33_14 := (K33 14 (by decide)).trans R32_14
  have R33_28 := (K33 28 (by decide)).trans R32_28
  refine write ha he ok H33 C33 (by unfold words;omega) 5 12 120
    (by decide) (by decide) (by decide) (decode132 _ H33.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H33]
    exact (BitVec.ofNat_add a.node 120).symm
  · exact R33_5
  intro m34 s34 H34 C34 K34
  have R34_5 := (K34 5).trans R33_5
  have R34_13 := (K34 13).trans R33_13
  have R34_14 := (K34 14).trans R33_14
  have R34_28 := (K34 28).trans R33_28
  refine write ha he ok H34 C34 (by unfold words;omega) 0 12 128
    (by decide) (by decide) (by decide) (decode136 _ H34.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H34]
    exact (BitVec.ofNat_add a.node 128).symm
  · rfl
  intro m35 s35 H35 C35 K35
  have R35_5 := (K35 5).trans R34_5
  have R35_13 := (K35 13).trans R34_13
  have R35_14 := (K35 14).trans R34_14
  have R35_28 := (K35 28).trans R34_28
  refine readRoom ha he ok H35 C35 (by decide) 6 (by decide) .peers 24 rfl
    (by decide) (by decide) (by decide) (decode140 _ H35.board) _ ?_
  intro m36 s36 H36 C36 R36_6 K36
  have R36_5 := (K36 5 (by decide)).trans R35_5
  have R36_13 := (K36 13 (by decide)).trans R35_13
  have R36_14 := (K36 14 (by decide)).trans R35_14
  have R36_28 := (K36 28 (by decide)).trans R35_28
  refine aluStep ha H36 (addi 7 0 240) (by decide) (by decide) (by decide) (decode144 _ H36.board) rfl 7 (by decide)
    (addr 240) (retireAddi _ s36 H36.agree H36.board 7 0 240) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s36 4) 7 (s36.reg 0 + addr 240) = _
    apply congrArg (cpuPut (cpuAdvance s36 4) 7)
    rfl
  intro m37 s37 H37 M37 R37_7 K37
  have C37 : Filled m a 9 s37.mem := M37.symm ▸ C36
  have R37_5 := (K37 5 (by decide)).trans R36_5
  have R37_6 := (K37 6 (by decide)).trans R36_6
  have R37_13 := (K37 13 (by decide)).trans R36_13
  have R37_14 := (K37 14 (by decide)).trans R36_14
  have R37_28 := (K37 28 (by decide)).trans R36_28
  refine aluStep ha H37 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode148 _ H37.board) rfl 6 (by decide)
    (addr (width a 3)) (retireTimes _ s37 H37.agree H37.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s37 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s37.reg 6) (s37.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s37 4) 6)
    rw [lowMul,R37_6,R37_7,← BitVec.ofNat_mul] <;> rfl
  intro m38 s38 H38 M38 R38_6 K38
  have C38 : Filled m a 9 s38.mem := M38.symm ▸ C37
  have R38_5 := (K38 5 (by decide)).trans R37_5
  have R38_13 := (K38 13 (by decide)).trans R37_13
  have R38_14 := (K38 14 (by decide)).trans R37_14
  have R38_28 := (K38 28 (by decide)).trans R37_28
  refine aluStep ha H38 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode152 _ H38.board) rfl 5 (by decide)
    (addr (pos a 4)) (retireAdd _ s38 H38.agree H38.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s38 4) 5 (s38.reg 5 + s38.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s38 4) 5)
    rw [R38_5,R38_6,← BitVec.ofNat_add];rfl
  intro m39 s39 H39 M39 R39_5 K39
  have C39 : Filled m a 9 s39.mem := M39.symm ▸ C38
  have R39_13 := (K39 13 (by decide)).trans R38_13
  have R39_14 := (K39 14 (by decide)).trans R38_14
  have R39_28 := (K39 28 (by decide)).trans R38_28
  exact block39 ha he ok H39 C39 R39_5 R39_13 R39_14 R39_28

private theorem block15 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m15 : SailMachine} {s15 : CPU} (H15 : Ready e m a 60 m15 s15) (C15 : Filled m a 1 s15.mem)
    (R15_5 : s15.reg 5 = (addr (pos a 0)))
    (R15_13 : s15.reg 13 = (addr (a.node + 3592)))
    (R15_14 : s15.reg 14 = (addr (a.node + 5688)))
    (R15_28 : s15.reg 28 = (addr (NodeSize.streamStride a.r)))
    : Runs e m a m15 s15 ((bodyLog e a).drop 12) := by
  refine write ha he ok H15 C15 (by unfold words;omega) 5 12 64
    (by decide) (by decide) (by decide) (decode60 _ H15.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H15]
    exact (BitVec.ofNat_add a.node 64).symm
  · exact R15_5
  intro m16 s16 H16 C16 K16
  have R16_5 := (K16 5).trans R15_5
  have R16_13 := (K16 13).trans R15_13
  have R16_14 := (K16 14).trans R15_14
  have R16_28 := (K16 28).trans R15_28
  refine write ha he ok H16 C16 (by unfold words;omega) 0 12 72
    (by decide) (by decide) (by decide) (decode64 _ H16.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H16]
    exact (BitVec.ofNat_add a.node 72).symm
  · rfl
  intro m17 s17 H17 C17 K17
  have R17_5 := (K17 5).trans R16_5
  have R17_13 := (K17 13).trans R16_13
  have R17_14 := (K17 14).trans R16_14
  have R17_28 := (K17 28).trans R16_28
  refine readRoom ha he ok H17 C17 (by decide) 6 (by decide) .blocks 0 rfl
    (by decide) (by decide) (by decide) (decode68 _ H17.board) _ ?_
  intro m18 s18 H18 C18 R18_6 K18
  have R18_5 := (K18 5 (by decide)).trans R17_5
  have R18_13 := (K18 13 (by decide)).trans R17_13
  have R18_14 := (K18 14 (by decide)).trans R17_14
  have R18_28 := (K18 28 (by decide)).trans R17_28
  refine aluStep ha H18 (addi 7 0 248) (by decide) (by decide) (by decide) (decode72 _ H18.board) rfl 7 (by decide)
    (addr 248) (retireAddi _ s18 H18.agree H18.board 7 0 248) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s18 4) 7 (s18.reg 0 + addr 248) = _
    apply congrArg (cpuPut (cpuAdvance s18 4) 7)
    rfl
  intro m19 s19 H19 M19 R19_7 K19
  have C19 : Filled m a 3 s19.mem := M19.symm ▸ C18
  have R19_5 := (K19 5 (by decide)).trans R18_5
  have R19_6 := (K19 6 (by decide)).trans R18_6
  have R19_13 := (K19 13 (by decide)).trans R18_13
  have R19_14 := (K19 14 (by decide)).trans R18_14
  have R19_28 := (K19 28 (by decide)).trans R18_28
  refine aluStep ha H19 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode76 _ H19.board) rfl 6 (by decide)
    (addr (width a 0)) (retireTimes _ s19 H19.agree H19.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s19 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s19.reg 6) (s19.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s19 4) 6)
    rw [lowMul,R19_6,R19_7,← BitVec.ofNat_mul] <;> rfl
  intro m20 s20 H20 M20 R20_6 K20
  have C20 : Filled m a 3 s20.mem := M20.symm ▸ C19
  have R20_5 := (K20 5 (by decide)).trans R19_5
  have R20_13 := (K20 13 (by decide)).trans R19_13
  have R20_14 := (K20 14 (by decide)).trans R19_14
  have R20_28 := (K20 28 (by decide)).trans R19_28
  refine aluStep ha H20 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode80 _ H20.board) rfl 5 (by decide)
    (addr (pos a 1)) (retireAdd _ s20 H20.agree H20.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s20 4) 5 (s20.reg 5 + s20.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s20 4) 5)
    rw [R20_5,R20_6,← BitVec.ofNat_add];rfl
  intro m21 s21 H21 M21 R21_5 K21
  have C21 : Filled m a 3 s21.mem := M21.symm ▸ C20
  have R21_13 := (K21 13 (by decide)).trans R20_13
  have R21_14 := (K21 14 (by decide)).trans R20_14
  have R21_28 := (K21 28 (by decide)).trans R20_28
  refine write ha he ok H21 C21 (by unfold words;omega) 5 12 80
    (by decide) (by decide) (by decide) (decode84 _ H21.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H21]
    exact (BitVec.ofNat_add a.node 80).symm
  · exact R21_5
  intro m22 s22 H22 C22 K22
  have R22_5 := (K22 5).trans R21_5
  have R22_13 := (K22 13).trans R21_13
  have R22_14 := (K22 14).trans R21_14
  have R22_28 := (K22 28).trans R21_28
  refine write ha he ok H22 C22 (by unfold words;omega) 0 12 88
    (by decide) (by decide) (by decide) (decode88 _ H22.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H22]
    exact (BitVec.ofNat_add a.node 88).symm
  · rfl
  intro m23 s23 H23 C23 K23
  have R23_5 := (K23 5).trans R22_5
  have R23_13 := (K23 13).trans R22_13
  have R23_14 := (K23 14).trans R22_14
  have R23_28 := (K23 28).trans R22_28
  refine readRoom ha he ok H23 C23 (by decide) 6 (by decide) .checkpoints 8 rfl
    (by decide) (by decide) (by decide) (decode92 _ H23.board) _ ?_
  intro m24 s24 H24 C24 R24_6 K24
  have R24_5 := (K24 5 (by decide)).trans R23_5
  have R24_13 := (K24 13 (by decide)).trans R23_13
  have R24_14 := (K24 14 (by decide)).trans R23_14
  have R24_28 := (K24 28 (by decide)).trans R23_28
  refine aluStep ha H24 (addi 7 0 48) (by decide) (by decide) (by decide) (decode96 _ H24.board) rfl 7 (by decide)
    (addr 48) (retireAddi _ s24 H24.agree H24.board 7 0 48) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s24 4) 7 (s24.reg 0 + addr 48) = _
    apply congrArg (cpuPut (cpuAdvance s24 4) 7)
    rfl
  intro m25 s25 H25 M25 R25_7 K25
  have C25 : Filled m a 5 s25.mem := M25.symm ▸ C24
  have R25_5 := (K25 5 (by decide)).trans R24_5
  have R25_6 := (K25 6 (by decide)).trans R24_6
  have R25_13 := (K25 13 (by decide)).trans R24_13
  have R25_14 := (K25 14 (by decide)).trans R24_14
  have R25_28 := (K25 28 (by decide)).trans R24_28
  refine aluStep ha H25 (times 6 6 7 lowOp) (by decide) (by decide) (by decide) (decode100 _ H25.board) rfl 6 (by decide)
    (addr (width a 1)) (retireTimes _ s25 H25.agree H25.board 6 6 7 lowOp) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s25 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s25.reg 6) (s25.reg 7) .Low) = _
    apply congrArg (cpuPut (cpuAdvance s25 4) 6)
    rw [lowMul,R25_6,R25_7,← BitVec.ofNat_mul] <;> rfl
  intro m26 s26 H26 M26 R26_6 K26
  have C26 : Filled m a 5 s26.mem := M26.symm ▸ C25
  have R26_5 := (K26 5 (by decide)).trans R25_5
  have R26_13 := (K26 13 (by decide)).trans R25_13
  have R26_14 := (K26 14 (by decide)).trans R25_14
  have R26_28 := (K26 28 (by decide)).trans R25_28
  refine aluStep ha H26 (alu 5 5 6 .ADD) (by decide) (by decide) (by decide) (decode104 _ H26.board) rfl 5 (by decide)
    (addr (pos a 2)) (retireAdd _ s26 H26.agree H26.board 5 5 6) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s26 4) 5 (s26.reg 5 + s26.reg 6) = _
    apply congrArg (cpuPut (cpuAdvance s26 4) 5)
    rw [R26_5,R26_6,← BitVec.ofNat_add];rfl
  intro m27 s27 H27 M27 R27_5 K27
  have C27 : Filled m a 5 s27.mem := M27.symm ▸ C26
  have R27_13 := (K27 13 (by decide)).trans R26_13
  have R27_14 := (K27 14 (by decide)).trans R26_14
  have R27_28 := (K27 28 (by decide)).trans R26_28
  exact block27 ha he ok H27 C27 R27_5 R27_13 R27_14 R27_28

private theorem block3 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {m3 : SailMachine} {s3 : CPU} (H3 : Ready e m a 12 m3 s3) (C3 : Filled m a 0 s3.mem)
    : Runs e m a m3 s3 ((bodyLog e a).drop 0) := by
  refine aluStep ha H3 (addi 13 0 449) (by decide) (by decide) (by decide) (decode12 _ H3.board) rfl 13 (by decide)
    (addr 449) (retireAddi _ s3 H3.agree H3.board 13 0 449) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s3 4) 13 (s3.reg 0 + addr 449) = _
    apply congrArg (cpuPut (cpuAdvance s3 4) 13)
    rfl
  intro m4 s4 H4 M4 R4_13 K4
  have C4 : Filled m a 0 s4.mem := M4.symm ▸ C3
  refine aluStep ha H4 (shift 13 13 3 .SLLI) (by decide) (by decide) (by decide) (decode16 _ H4.board) rfl 13 (by decide)
    (addr 3592) (retireSll _ s4 H4.agree H4.board 13 13 3) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s4 4) 13 (s4.reg 13 <<< (3:Nat)) = _
    apply congrArg (cpuPut (cpuAdvance s4 4) 13)
    rw [R4_13,rootScale] <;> rfl
  intro m5 s5 H5 M5 R5_13 K5
  have C5 : Filled m a 0 s5.mem := M5.symm ▸ C4
  refine aluStep ha H5 (alu 13 12 13 .ADD) (by decide) (by decide) (by decide) (decode20 _ H5.board) rfl 13 (by decide)
    (addr (a.node + 3592)) (retireAdd _ s5 H5.agree H5.board 13 12 13) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s5 4) 13 (s5.reg 12 + s5.reg 13) = _
    apply congrArg (cpuPut (cpuAdvance s5 4) 13)
    rw [ptrOut ha H5,R5_13,← BitVec.ofNat_add]
  intro m6 s6 H6 M6 R6_13 K6
  have C6 : Filled m a 0 s6.mem := M6.symm ▸ C5
  refine aluStep ha H6 (addi 14 0 711) (by decide) (by decide) (by decide) (decode24 _ H6.board) rfl 14 (by decide)
    (addr 711) (retireAddi _ s6 H6.agree H6.board 14 0 711) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s6 4) 14 (s6.reg 0 + addr 711) = _
    apply congrArg (cpuPut (cpuAdvance s6 4) 14)
    rfl
  intro m7 s7 H7 M7 R7_14 K7
  have C7 : Filled m a 0 s7.mem := M7.symm ▸ C6
  have R7_13 := (K7 13 (by decide)).trans R6_13
  refine aluStep ha H7 (shift 14 14 3 .SLLI) (by decide) (by decide) (by decide) (decode28 _ H7.board) rfl 14 (by decide)
    (addr 5688) (retireSll _ s7 H7.agree H7.board 14 14 3) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s7 4) 14 (s7.reg 14 <<< (3:Nat)) = _
    apply congrArg (cpuPut (cpuAdvance s7 4) 14)
    rw [R7_14,rootScale] <;> rfl
  intro m8 s8 H8 M8 R8_14 K8
  have C8 : Filled m a 0 s8.mem := M8.symm ▸ C7
  have R8_13 := (K8 13 (by decide)).trans R7_13
  refine aluStep ha H8 (alu 14 12 14 .ADD) (by decide) (by decide) (by decide) (decode32 _ H8.board) rfl 14 (by decide)
    (addr (a.node + 5688)) (retireAdd _ s8 H8.agree H8.board 14 12 14) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s8 4) 14 (s8.reg 12 + s8.reg 14) = _
    apply congrArg (cpuPut (cpuAdvance s8 4) 14)
    rw [ptrOut ha H8,R8_14,← BitVec.ofNat_add]
  intro m9 s9 H9 M9 R9_14 K9
  have C9 : Filled m a 0 s9.mem := M9.symm ▸ C8
  have R9_13 := (K9 13 (by decide)).trans R8_13
  refine readRoom ha he ok H9 C9 (by decide) 28 (by decide) .requestBytes 40 rfl
    (by decide) (by decide) (by decide) (decode36 _ H9.board) _ ?_
  intro m10 s10 H10 C10 R10_28 K10
  have R10_13 := (K10 13 (by decide)).trans R9_13
  have R10_14 := (K10 14 (by decide)).trans R9_14
  refine aluStep ha H10 (addi 28 28 95) (by decide) (by decide) (by decide) (decode40 _ H10.board) rfl 28 (by decide)
    ((addr (a.r .requestBytes).toNat) + addr 95) (retireAddi _ s10 H10.agree H10.board 28 28 95) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s10 4) 28 (s10.reg 28 + addr 95) = _
    apply congrArg (cpuPut (cpuAdvance s10 4) 28)
    rw [R10_28]
  intro m11 s11 H11 M11 R11_28 K11
  have C11 : Filled m a 0 s11.mem := M11.symm ▸ C10
  have R11_13 := (K11 13 (by decide)).trans R10_13
  have R11_14 := (K11 14 (by decide)).trans R10_14
  refine aluStep ha H11 (immediate 28 28 4088 .ANDI) (by decide) (by decide) (by decide) (decode44 _ H11.board) rfl 28 (by decide)
    (addr (NodeSize.streamStride a.r)) (lantern_seen_size.retireAndi _ s11 H11.agree H11.board 28 28 4088) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s11 4) 28 (s11.reg 28 &&& (-8#64)) = _
    apply congrArg (cpuPut (cpuAdvance s11 4) 28)
    rw [R11_28];exact streamWord a
  intro m12 s12 H12 M12 R12_28 K12
  have C12 : Filled m a 0 s12.mem := M12.symm ▸ C11
  have R12_13 := (K12 13 (by decide)).trans R11_13
  have R12_14 := (K12 14 (by decide)).trans R11_14
  refine write ha he ok H12 C12 (by unfold words;omega) 28 12 168
    (by decide) (by decide) (by decide) (decode48 _ H12.board) ?_ ?_ _ ?_
  · rw [ptrOut ha H12]
    exact (BitVec.ofNat_add a.node 168).symm
  · exact R12_28
  intro m13 s13 H13 C13 K13
  have R13_13 := (K13 13).trans R12_13
  have R13_14 := (K13 14).trans R12_14
  have R13_28 := (K13 28).trans R12_28
  refine aluStep ha H13 (addi 5 0 784) (by decide) (by decide) (by decide) (decode52 _ H13.board) rfl 5 (by decide)
    (addr 784) (retireAddi _ s13 H13.agree H13.board 5 0 784) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s13 4) 5 (s13.reg 0 + addr 784) = _
    apply congrArg (cpuPut (cpuAdvance s13 4) 5)
    rfl
  intro m14 s14 H14 M14 R14_5 K14
  have C14 : Filled m a 1 s14.mem := M14.symm ▸ C13
  have R14_13 := (K14 13 (by decide)).trans R13_13
  have R14_14 := (K14 14 (by decide)).trans R13_14
  have R14_28 := (K14 28 (by decide)).trans R13_28
  refine aluStep ha H14 (shift 5 5 3 .SLLI) (by decide) (by decide) (by decide) (decode56 _ H14.board) rfl 5 (by decide)
    (addr (pos a 0)) (retireSll _ s14 H14.agree H14.board 5 5 3) ?_ rfl _ ?_
  · change cpuPut (cpuAdvance s14 4) 5 (s14.reg 5 <<< (3:Nat)) = _
    apply congrArg (cpuPut (cpuAdvance s14 4) 5)
    rw [R14_5,rootScale] <;> rfl
  intro m15 s15 H15 M15 R15_5 K15
  have C15 : Filled m a 1 s15.mem := M15.symm ▸ C14
  have R15_13 := (K15 13 (by decide)).trans R14_13
  have R15_14 := (K15 14 (by decide)).trans R14_14
  have R15_28 := (K15 28 (by decide)).trans R14_28
  exact block15 ha he ok H15 C15 R15_5 R15_13 R15_14 R15_28

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have mem0 : s0.mem = m := funext h.memory
  have H0 : Ready e m a 0 m0 s0 :=
    ⟨pc0,fun q _ => h.memory q,fun _ _ => rfl,ag0,bd0⟩
  have run : Runs e m a m0 s0 (footprint e a) := by

    simp only [footprint,route,front,List.cons_append,List.nil_append,List.map_cons,eventOf]
    refine putStep ha H0 _ (by decide) (by decide) (by decide) (decode0 _ H0.board) rfl 5 (by decide)
      _ _ (loadField ha H0 5 11 0 a.required (by rw [ptr1 ha H0];exact BitVec.add_zero _)
        he.requiredFit he.requiredAligned ha.2.2.2.1 (fun _ hw => Or.inr (Or.inl hw))
        (need a) (by rw [mem0,he.requiredEq])) _ ?_
    intro m1 s1 H1 M1 R1 _
    have fit : Fits a.node 8 := by have := he.nodeFit;have := he.header;unfold Fits at *;omega
    have win : RAMWindow (addr a.node) 8 := by
      have w := ha.2.2.2.2.offset (show 0+8 ≤ a.extent from he.header)
      simpa [addr] using w
    refine putStep ha H1 _ (by decide) (by decide) (by decide) (decode4 _ H1.board) rfl 6 (by decide)
      _ _ (loadField ha H1 6 12 0 a.node (by rw [ptrOut ha H1];exact BitVec.add_zero _)
        fit he.nodeAligned win (fun _ hw => Or.inr (Or.inr hw)) a.extent
        (by rw [M1,mem0,he.sizeEq])) _ ?_
    intro m2 s2 H2 M2 R2 K2
    have eq : ((s2.reg 6).toNat < (s2.reg 5).toNat) ↔ a.extent < need a := by
      have hcap : a.extent < 2^64 := he.sizeEq ▸ SeenSize.u64At_lt m a.node
      rw [R2,K2 5 (by decide),R1,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show need a < 2^64 from he.valid.2),Nat.mod_eq_of_lt hcap]
    have taken : s2.pc + (604 : BitVec 13).signExtend 64 = pcAt e 612 := by
      rw [H2.pc,pcAt,BitVec.add_assoc];rfl
    have rt := lantern_store_size.retireBltu _ s2 H2.agree H2.board 6 5 604 (by
      change Sail.BitVec.access (s2.pc + (604 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken];apply access0_of_mod2
      have := (H2.code ha).aligned
      unfold pcAt;rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega)
    have keep : s2.mem = m := M2.trans (M1.trans mem0)
    split
    next small =>
      refine jump ha H2 _ (by decide) (by decide) (by decide) (decode8 _ H2.board) rt rfl 612 ?_ rfl _ ?_
      · change (if decide ((s2.reg 6).toNat < (s2.reg 5).toNat) then
          {s2 with pc := s2.pc + (604 : BitVec 13).signExtend 64} else cpuAdvance s2 4) = _
        simp only [decide_eq_true_eq,eq,small,taken,ite_true]
      intro u hu
      exact finish1 ha hu (failure small (congrFun keep)).1
    next ok =>
      refine jump ha H2 _ (by decide) (by decide) (by decide) (decode8 _ H2.board) rt rfl 12 ?_ rfl _ ?_
      · change (if decide ((s2.reg 6).toNat < (s2.reg 5).toNat) then
          {s2 with pc := s2.pc + (604 : BitVec 13).signExtend 64} else cpuAdvance s2 4) = _
        simp only [decide_eq_true_eq,eq,ok,ite_false]
        exact congrArg (fun p => {s2 with pc := p}) (advanceAt (s := s2) H2.pc 4)
      intro u hu
      exact block3 ha he (Nat.le_of_not_lt ok) hu (initial a (congrFun keep))
  obtain ⟨f,wk,abi,sys,ok,frame⟩ := run
  exact ⟨⟨f,wk,⟨abi,sys⟩,ok,frame⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_layout
