import LanternProofs.ARM64.BeaconStateCopy.Facts

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend State where
  mem := fun s => s.mem.read8
  segment := Prefix e
  chain := fun x y => x.join y
  start s :=
    Ready e m a 0 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    s.mem.read8 = m
  row b h pos s :=
    Ready e m a 12 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    s.mem.read8 = b
  field b h pos z s :=
    Ready e m a (if z.row.stride = 0 then 20 else 18) s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    get s 5 = addr (a.state+z.row.field) ∧
    get s 6 = addr z.count ∧
    get s 7 = addr z.row.stride ∧
    s.mem.read8 = b
  scan b h pos z i n s :=
    Ready e m a 23 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    get s 5 = addr (a.state+z.offset+ i) ∧
    get s 6 = addr n ∧
    get s 8 = addr i ∧
    s.mem.read8 = b
  amount b h pos z s :=
    Ready e m a 29 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    get s 8 = addr z.used ∧
    s.mem.read8 = b
  ready b h pos z s :=
    Ready e m a 71 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    get s 8 = addr z.used ∧
    s.mem.read8 = b
  check b h pos z s :=
    Ready e m a 77 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    get s 8 = addr z.used ∧
    get s 6 = addr z.extra ∧
    s.mem.read8 = b
  plus b h pos z s :=
    Ready e m a 81 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    get s 8 = addr (z.used+z.request) ∧
    s.mem.read8 = b
  round b h pos z s :=
    Ready e m a 86 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    get s 8 = addr (z.allotted+7) ∧
    s.mem.read8 = b
  turnAt b h pos s :=
    Ready e m a 90 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    s.mem.read8 = b
  failed b s :=
    Ready e m a 99 s ∧
    s.mem.read8 = b
  done n s :=
    Ready e m a (if n = 0 then 96 else if n = 1 then 98 else 100) s ∧
    get s 0 = addr n

def firstRow (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h pos : Nat) (s : State) :=
    Ready e m a 4 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    s.mem.read8 = m

theorem openTable (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ t, firstRow e m a 8 a.fixed t ∧ (backend e m a).segment s t (beginAt a .arm64) := by
  intro s hs
  let s0 := s
  obtain ⟨h0,r0,r1,r2,mem⟩ := hs
  obtain ⟨s4,h4,w0,v0,k0,m0⟩ := register ha h0 (by decide) (show (ops e a)[0]! = .adr true (r 3) (((delta e a).signExtend 64) <<< 12) from rfl) rfl rfl
    3 (by decide) (page s0.pc + ((delta e a).signExtend 64 <<< 12)) (by rfl)
    .none (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  obtain ⟨s8,h8,w4,v4,k4,m4⟩ := register ha h4 (by decide) (show (ops e a)[1]! = .addSubImm .W64 .ADD (r 3) (r 3) (offset a) false from rfl) rfl rfl
    3 (by decide) (addr a.table) (by
      rw [show e.prog.evalInst (.addSubImm .W64 .ADD (r 3) (r 3) (offset a) false) s4 =
          (put s4 3 (get s4 3 + (offset a).zeroExtend 64)).advancePC from addImm _ _ _ _ _, v0]
      apply congrArg (fun x => (put s4 3 x).advancePC)
      rw [show s0.pc = e.base from h0.pc.trans (BitVec.add_zero _)]
      rw [ha.1.reach,BitVec.add_comm (page e.base),BitVec.sub_add_cancel]
      unfold page offset
      generalize addr a.table = q
      rw [BitVec.add_eq_or_of_and_eq_zero]
      · apply BitVec.eq_of_getElem_eq
        intro i hi
        by_cases h : i < 12
        · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = false by
            revert hi h;revert i;decide]
          rfl
        · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = true by
            revert hi h;revert i;decide]
      · apply BitVec.eq_of_getElem_eq
        intro i hi
        by_cases h : i < 12
        · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = false by
            revert hi h;revert i;decide]
        · simp [BitVec.getElem_setWidth,h])
    .none (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  obtain ⟨s12,h12,w8,v8,k8,m8⟩ := readAt ha he h8 (by decide) 4 3 0 (by decide) rfl
    (he.layout.fixedWord) (by rw [v4,addrPlus]; exact congrArg addr (Nat.add_zero _)) a.fixed he.layout.fixedEq
  obtain ⟨s16,h16,w12,v12,k12,m12⟩ := register ha h12 (by decide) (show (ops e a)[3]! = immOp .ADD 3 3 8 from rfl) rfl rfl
    3 (by decide) (addr (a.table+8)) (by rw [addImm,((k8 3 (by decide) (by decide)).trans v4)]; exact congrArg (fun x => (put s12 3 x).advancePC) (addrPlus a.table 8))
    .none (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  exact ⟨s16,⟨h16,
    ((k12 0 (by decide) (by decide)).trans ((k8 0 (by decide) (by decide)).trans ((k4 0 (by decide) (by decide)).trans ((k0 0 (by decide) (by decide)).trans r0)))),
    ((k12 1 (by decide) (by decide)).trans ((k8 1 (by decide) (by decide)).trans ((k4 1 (by decide) (by decide)).trans ((k0 1 (by decide) (by decide)).trans r1)))),
    ((k12 2 (by decide) (by decide)).trans ((k8 2 (by decide) (by decide)).trans ((k4 2 (by decide) (by decide)).trans ((k0 2 (by decide) (by decide)).trans r2)))),
    v12,
    ((k12 4 (by decide) (by decide)).trans v8),
    (congrArg (fun b : Arm64.Memory => b.read8) ((m12).trans ((m8).trans ((m4).trans m0)))).trans mem⟩,
    ((w0).join ((w4).join ((w8).join w12)))⟩

theorem blockLoad (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → (backend e m a).row b h pos s →
    ∃ t, (backend e m a).field b h pos z t ∧ (backend e m a).segment s t (Lantern.Proofs.BeaconStateCopy.fetch a h .arm64 ++ fields a h z .arm64) := by
  intro b s h pos z rs _stable cur hs
  let s16 := s
  obtain ⟨h16,r0,r1,r2,r3,r4,mem⟩ := hs
  obtain ⟨s20,h20,w16,v16,k16,m16⟩ := readAt ha he h16 (by decide) 5 3 0 (by decide) rfl
    (cur.firstWord he.layout) (by rw [r3,addrPlus]; exact congrArg addr (Nat.add_zero _)) z.row.field cur.loaded.field
  have ne := notZero (Nat.pos_of_ne_zero cur.valid.nonzero) (cur.loaded.field ▸ SaturatingSub.u64At_lt m (a.table+h))
  let s24 := s20.advancePC
  have h24 : Ready e m a 14 s24 := h20.inc
  have w20 := one (t:=s24) ha h20 (by decide) (show (ops e a)[13]! = .cbz .W64 false (r 5) 316 from rfl) rfl rfl
    (by rw [cbz,v16,ite_eq_right ne]) .none (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have k20 (k : Nat) : get s24 k = get s20 k := rfl
  obtain ⟨s28,h28,w24,v24,k24,m24⟩ := register ha h24 (by decide) (show (ops e a)[14]! = sumReg 5 0 5 from rfl) rfl rfl
    5 (by decide) (addr (a.state+z.row.field)) (by change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) _ = _; rw [addRegStep,((k20 0).trans ((k16 0 (by decide) (by decide)).trans r0)),((k20 5).trans v16),addrPlus])
    .none (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  obtain ⟨s32,h32,w28,v28,k28,m28⟩ := readAt ha he h28 (by decide) 6 5 8 (by decide) rfl
    (cur.countWord he.layout) (by rw [v24,addrPlus]) z.count cur.valid.countEq
  obtain ⟨s36,h36,w32,v32,k32,m32⟩ := readAt ha he h32 (by decide) 7 3 8 (by decide) rfl
    (cur.tableWord (i:=8) he.layout (by decide) (by decide)) (by rw [((k28 3 (by decide) (by decide)).trans ((k24 3 (by decide) (by decide)).trans ((k20 3).trans ((k16 3 (by decide) (by decide)).trans r3)))),addrPlus]) z.row.stride cur.loaded.stride
  by_cases hz : z.row.stride = 0
  · have h0 : addr z.row.stride = 0 := by rw [hz];rfl
    let s48 := s36.setPC (s36.pc+12)
    have h48 : Ready e m a 20 s48 := h36.hop 12 (j:=20) rfl
    have w36 := one (t:=s48) ha h36 (by decide) (show (ops e a)[17]! = .cbz .W64 false (r 7) 12 from rfl) rfl rfl
      (by rw [cbz,v32,ite_eq_left h0]) .none (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
    exact ⟨s48,⟨by rw [ite_eq_left hz];exact h48,
      ((k32 0 (by decide) (by decide)).trans ((k28 0 (by decide) (by decide)).trans ((k24 0 (by decide) (by decide)).trans ((k20 0).trans ((k16 0 (by decide) (by decide)).trans r0))))),
      ((k32 1 (by decide) (by decide)).trans ((k28 1 (by decide) (by decide)).trans ((k24 1 (by decide) (by decide)).trans ((k20 1).trans ((k16 1 (by decide) (by decide)).trans r1))))),
      ((k32 2 (by decide) (by decide)).trans ((k28 2 (by decide) (by decide)).trans ((k24 2 (by decide) (by decide)).trans ((k20 2).trans ((k16 2 (by decide) (by decide)).trans r2))))),
      ((k32 3 (by decide) (by decide)).trans ((k28 3 (by decide) (by decide)).trans ((k24 3 (by decide) (by decide)).trans ((k20 3).trans ((k16 3 (by decide) (by decide)).trans r3))))),
      ((k32 4 (by decide) (by decide)).trans ((k28 4 (by decide) (by decide)).trans ((k24 4 (by decide) (by decide)).trans ((k20 4).trans ((k16 4 (by decide) (by decide)).trans r4))))),
      ((k32 5 (by decide) (by decide)).trans ((k28 5 (by decide) (by decide)).trans v24)),
      ((k32 6 (by decide) (by decide)).trans v28),
      v32,
      (congrArg (fun b : Arm64.Memory => b.read8) ((m32).trans ((m28).trans ((m24).trans m16)))).trans mem⟩,
      ((w16).join ((w20).join ((w24).join ((w28).join ((w32).join w36)))))⟩
  · have hn := notZero (Nat.pos_of_ne_zero hz) (cur.loaded.stride ▸ SaturatingSub.u64At_lt m (a.table+h+8))
    let s40 := s36.advancePC
    have h40 : Ready e m a 18 s40 := h36.inc
    have w36 := one (t:=s40) ha h36 (by decide) (show (ops e a)[17]! = .cbz .W64 false (r 7) 12 from rfl) rfl rfl
      (by rw [cbz,v32,ite_eq_right hn]) .none (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
    exact ⟨s40,⟨by rw [ite_eq_right hz];exact h40,
      ((k32 0 (by decide) (by decide)).trans ((k28 0 (by decide) (by decide)).trans ((k24 0 (by decide) (by decide)).trans ((k20 0).trans ((k16 0 (by decide) (by decide)).trans r0))))),
      ((k32 1 (by decide) (by decide)).trans ((k28 1 (by decide) (by decide)).trans ((k24 1 (by decide) (by decide)).trans ((k20 1).trans ((k16 1 (by decide) (by decide)).trans r1))))),
      ((k32 2 (by decide) (by decide)).trans ((k28 2 (by decide) (by decide)).trans ((k24 2 (by decide) (by decide)).trans ((k20 2).trans ((k16 2 (by decide) (by decide)).trans r2))))),
      ((k32 3 (by decide) (by decide)).trans ((k28 3 (by decide) (by decide)).trans ((k24 3 (by decide) (by decide)).trans ((k20 3).trans ((k16 3 (by decide) (by decide)).trans r3))))),
      ((k32 4 (by decide) (by decide)).trans ((k28 4 (by decide) (by decide)).trans ((k24 4 (by decide) (by decide)).trans ((k20 4).trans ((k16 4 (by decide) (by decide)).trans r4))))),
      ((k32 5 (by decide) (by decide)).trans ((k28 5 (by decide) (by decide)).trans v24)),
      ((k32 6 (by decide) (by decide)).trans v28),
      v32,
      (congrArg (fun b : Arm64.Memory => b.read8) ((m32).trans ((m28).trans ((m24).trans m16)))).trans mem⟩,
      ((w16).join ((w20).join ((w24).join ((w28).join ((w32).join w36)))))⟩

theorem blockSimple (ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.row.stride ≠ 0 → (backend e m a).field b h pos z s →
    ∃ t, (backend e m a).amount b h pos z t ∧ (backend e m a).segment s t (flat .arm64) := by
  intro b s h pos z rs _stable cur nz hs
  let s40 := s
  obtain ⟨h40,r0,r1,r2,r3,r4,r5,r6,r7,mem⟩ := hs
  rw [ite_eq_right nz] at h40
  obtain ⟨s44,h44,w40,v40,k40,m40⟩ := register ha h40 (by decide) (show (ops e a)[18]! = .dataProc3 .W64 .MADD (r 8) (r 6) (r 7) .xzr from rfl) rfl rfl
    8 (by decide) (addr z.used) (by rw [mulStep,r6,r7,addrMul,Part.used,ite_eq_right nz])
    .none (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  let s84 := s44.setPC (s44.pc+40)
  have h84 : Ready e m a 29 s84 := h44.hop 40 (j:=29) rfl
  have w44 := one (t:=s84) ha h44 (by decide) (show (ops e a)[19]! = .b 40 from rfl) rfl rfl
    (by rfl) .none (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  exact ⟨s84,⟨h84,
    ((k40 0 (by decide) (by decide)).trans r0),
    ((k40 1 (by decide) (by decide)).trans r1),
    ((k40 2 (by decide) (by decide)).trans r2),
    ((k40 3 (by decide) (by decide)).trans r3),
    ((k40 4 (by decide) (by decide)).trans r4),
    v40,
    (congrArg (fun b : Arm64.Memory => b.read8) m40).trans mem⟩,
    ((w40).join w44)⟩

theorem blockBeginscan (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.row.stride = 0 → (backend e m a).field b h pos z s →
    ∃ t, (backend e m a).scan b h pos z 0 z.sizes.length t ∧ (backend e m a).segment s t (nested a z .arm64) := by
  intro b s h pos z rs _stable cur zero hs
  let s48 := s
  obtain ⟨h48,r0,r1,r2,r3,r4,r5,r6,r7,mem⟩ := hs
  rw [ite_eq_left zero] at h48
  obtain ⟨s52,h52,w48,v48,k48,m48⟩ := readAt ha he h48 (by decide) 5 5 0 (by decide) rfl
    (cur.offsetWord he.layout) (by rw [r5,addrPlus]; exact congrArg addr (Nat.add_zero _)) z.offset cur.valid.offsetEq
  obtain ⟨s56,h56,w52,v52,k52,m52⟩ := register ha h52 (by decide) (show (ops e a)[21]! = sumReg 5 0 5 from rfl) rfl rfl
    5 (by decide) (addr (a.state+z.offset)) (by change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) _ = _; rw [addRegStep,((k48 0 (by decide) (by decide)).trans r0),v48,addrPlus])
    .none (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  obtain ⟨s60,h60,w56,v56,k56,m56⟩ := register ha h56 (by decide) (show (ops e a)[22]! = movZ 8 0 from rfl) rfl rfl
    8 (by decide) (addr 0) (by exact movZStep ..)
    .none (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  exact ⟨s60,⟨h60,
    ((k56 0 (by decide) (by decide)).trans ((k52 0 (by decide) (by decide)).trans ((k48 0 (by decide) (by decide)).trans r0))),
    ((k56 1 (by decide) (by decide)).trans ((k52 1 (by decide) (by decide)).trans ((k48 1 (by decide) (by decide)).trans r1))),
    ((k56 2 (by decide) (by decide)).trans ((k52 2 (by decide) (by decide)).trans ((k48 2 (by decide) (by decide)).trans r2))),
    ((k56 3 (by decide) (by decide)).trans ((k52 3 (by decide) (by decide)).trans ((k48 3 (by decide) (by decide)).trans r3))),
    ((k56 4 (by decide) (by decide)).trans ((k52 4 (by decide) (by decide)).trans ((k48 4 (by decide) (by decide)).trans r4))),
    ((k56 5 (by decide) (by decide)).trans v52),
    (((k56 6 (by decide) (by decide)).trans ((k52 6 (by decide) (by decide)).trans ((k48 6 (by decide) (by decide)).trans r6)))).trans (by rw [(cur.valid.nested zero).1]),
    v56,
    (congrArg (fun b : Arm64.Memory => b.read8) ((m56).trans ((m52).trans m48))).trans mem⟩,
    ((w48).join ((w52).join w56))⟩

theorem blockMore (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs i n ns}, Stable m a b → Cursor m a.plan h (z::rs) → Scan m a.plan z i (n::ns) →
    (backend e m a).scan b h pos z i (ns.length+1) s → ∃ t, (backend e m a).scan b h pos z (i+n) ns.length t ∧
      (backend e m a).segment s t (scanTest .arm64 ++ scanStep a z i .arm64) := by
  intro b s h pos z rs i n ns _stable cur scan hs
  let s60 := s
  obtain ⟨h60,r0,r1,r2,r3,r4,r5,r6,r8,mem⟩ := hs
  have ne := notZero (Nat.succ_pos ns.length) (Nat.lt_of_le_of_lt scan.length cur.valid.countLt)
  let s64 := s60.advancePC
  have h64 : Ready e m a 24 s64 := h60.inc
  have w60 := one (t:=s64) ha h60 (by decide) (show (ops e a)[23]! = .cbz .W64 false (r 6) 24 from rfl) rfl rfl
    (by rw [cbz,r6,ite_eq_right ne]) .none (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have k60 (k : Nat) : get s64 k = get s60 k := rfl
  obtain ⟨s68,h68,w64,v64,k64,m64⟩ := readAt ha he h64 (by decide) 7 5 0 (by decide) rfl
    (scan.word he.layout cur.valid) (by rw [((k60 5).trans r5),addrPlus]; exact congrArg addr (Nat.add_zero _)) n scan.read
  obtain ⟨s72,h72,w68,v68,k68,m68⟩ := register ha h68 (by decide) (show (ops e a)[25]! = sumReg 8 8 7 from rfl) rfl rfl
    8 (by decide) (addr (i+n)) (by change e.prog.evalInst (regOp .ADD (r 8) (r 8) (r 7)) _ = _; rw [addRegStep,((k64 8 (by decide) (by decide)).trans ((k60 8).trans r8)),v64,addrPlus])
    .none (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  obtain ⟨s76,h76,w72,v72,k72,m72⟩ := register ha h72 (by decide) (show (ops e a)[26]! = sumReg 5 5 7 from rfl) rfl rfl
    5 (by decide) (addr (a.state+z.offset+(i+n))) (by change e.prog.evalInst (regOp .ADD (r 5) (r 5) (r 7)) _ = _; rw [addRegStep,((k68 5 (by decide) (by decide)).trans ((k64 5 (by decide) (by decide)).trans ((k60 5).trans r5))),((k68 7 (by decide) (by decide)).trans v64),addrPlus,Nat.add_assoc (a.state+z.offset)])
    .none (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  obtain ⟨s80,h80,w76,v76,k76,m76⟩ := register ha h76 (by decide) (show (ops e a)[27]! = immOp .SUB 6 6 1 from rfl) rfl rfl
    6 (by decide) (addr ns.length) (by rw [subImm,((k72 6 (by decide) (by decide)).trans ((k68 6 (by decide) (by decide)).trans ((k64 6 (by decide) (by decide)).trans ((k60 6).trans r6))))]; exact congrArg (fun x => (put s76 6 x).advancePC) ((addrMinus (show 1 ≤ ns.length+1 by omega)).trans (by rw [Nat.add_sub_cancel])))
    .none (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  let s60out := s80.setPC (s80.pc+(-20))
  have h60 : Ready e m a 23 s60out := h80.hop (-20) (j:=23) rfl
  have w80 := one (t:=s60out) ha h80 (by decide) (show (ops e a)[28]! = .b (-20) from rfl) rfl rfl
    (by rfl) .none (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  have k80 (k : Nat) : get s60out k = get s80 k := getPc _ _ _
  exact ⟨s60out,⟨h60,
    ((k80 0).trans ((k76 0 (by decide) (by decide)).trans ((k72 0 (by decide) (by decide)).trans ((k68 0 (by decide) (by decide)).trans ((k64 0 (by decide) (by decide)).trans ((k60 0).trans r0)))))),
    ((k80 1).trans ((k76 1 (by decide) (by decide)).trans ((k72 1 (by decide) (by decide)).trans ((k68 1 (by decide) (by decide)).trans ((k64 1 (by decide) (by decide)).trans ((k60 1).trans r1)))))),
    ((k80 2).trans ((k76 2 (by decide) (by decide)).trans ((k72 2 (by decide) (by decide)).trans ((k68 2 (by decide) (by decide)).trans ((k64 2 (by decide) (by decide)).trans ((k60 2).trans r2)))))),
    ((k80 3).trans ((k76 3 (by decide) (by decide)).trans ((k72 3 (by decide) (by decide)).trans ((k68 3 (by decide) (by decide)).trans ((k64 3 (by decide) (by decide)).trans ((k60 3).trans r3)))))),
    ((k80 4).trans ((k76 4 (by decide) (by decide)).trans ((k72 4 (by decide) (by decide)).trans ((k68 4 (by decide) (by decide)).trans ((k64 4 (by decide) (by decide)).trans ((k60 4).trans r4)))))),
    ((k80 5).trans ((k76 5 (by decide) (by decide)).trans v72)),
    ((k80 6).trans v76),
    ((k80 8).trans ((k76 8 (by decide) (by decide)).trans ((k72 8 (by decide) (by decide)).trans v68))),
    (congrArg (fun b : Arm64.Memory => b.read8) ((show s60out.mem = s80.mem from memPC _ _).trans ((m76).trans ((m72).trans ((m68).trans m64))))).trans mem⟩,
    ((w60).join ((w64).join ((w68).join ((w72).join ((w76).join w80)))))⟩

theorem blockLast (ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s h pos} {z : Part} {i}, Stable m a b → i = z.used → (backend e m a).scan b h pos z i 0 s →
    ∃ t, (backend e m a).amount b h pos z t ∧ (backend e m a).segment s t (scanTest .arm64) := by
  intro b s h pos z i _stable hi hs
  let s60 := s
  obtain ⟨h60,r0,r1,r2,r3,r4,r5,r6,r8,mem⟩ := hs
  let s84 := s60.setPC (s60.pc+24)
  have h84 : Ready e m a 29 s84 := h60.hop 24 (j:=29) rfl
  have w60 := one (t:=s84) ha h60 (by decide) (show (ops e a)[23]! = .cbz .W64 false (r 6) 24 from rfl) rfl rfl
    (by rw [cbz,r6,ite_eq_left (show addr 0 = 0 from rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  exact ⟨s84,⟨h84,
    r0,
    r1,
    r2,
    r3,
    r4,
    (r8).trans (congrArg addr hi),
    mem⟩,
    w60⟩


end Lantern.ARM64.BeaconStateCopy
