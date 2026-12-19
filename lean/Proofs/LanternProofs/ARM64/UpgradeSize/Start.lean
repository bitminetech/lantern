import LanternProofs.ARM64.UpgradeSize.Facts

namespace Lantern.ARM64.UpgradeSize

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.UpgradeSize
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
  row h pos s :=
    Ready e m a 4 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    s.mem.read8 = m
  choose h pos s :=
    Ready e m a 33 s ∧
    get s 2 = addr a.size ∧
    get s 4 = addr pos ∧
    get s 0 = addr a.state ∧
    get s 3 = addr (a.table+h) ∧
    get s 5 = addr a.field ∧
    s.mem.read8 = m
  publishAt pos s :=
    Ready e m a 68 s ∧
    get s 2 = addr a.size ∧
    get s 4 = addr pos ∧
    s.mem.read8 = m
  scan pos i n s :=
    Ready e m a (if a.other = 0 then 59 else 43) s ∧
    get s 2 = addr a.size ∧
    get s 4 = addr pos ∧
    get s 7 = addr (a.item i) ∧
    get s 6 = addr n ∧
    (a.other ≠ 0 → get s 5 = addr (a.pay i)) ∧
    (a.other ≠ 0 → get s 8 = addr a.threshold) ∧
    s.mem.read8 = m
  advanceAt pos i n s :=
    Ready e m a (if a.other = 0 then 65 else 55) s ∧
    get s 2 = addr a.size ∧
    get s 4 = addr pos ∧
    get s 7 = addr (a.item i) ∧
    get s 6 = addr n ∧
    (a.other ≠ 0 → get s 5 = addr (a.pay i)) ∧
    (a.other ≠ 0 → get s 8 = addr a.threshold) ∧
    s.mem.read8 = m
  amount h pos z s :=
    Ready e m a 10 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    get s 8 = addr z.used ∧
    s.mem.read8 = m
  check h pos z s :=
    Ready e m a 16 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    get s 8 = addr z.used ∧
    get s 6 = addr z.extra ∧
    s.mem.read8 = m
  plus h pos z s :=
    Ready e m a 20 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    get s 8 = addr (z.used+z.request) ∧
    s.mem.read8 = m
  round h pos z s :=
    Ready e m a 25 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    get s 8 = addr (z.allotted+7) ∧
    s.mem.read8 = m
  turnAt h pos s :=
    Ready e m a 29 s ∧
    get s 0 = addr a.state ∧
    get s 1 = addr a.room ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.table+h) ∧
    get s 4 = addr pos ∧
    s.mem.read8 = m
  failed s :=
    Ready e m a 71 s ∧
    s.mem.read8 = m
  done n s :=
    Ready e m a (if n = 0 then 70 else 72) s ∧
    get s 0 = addr n

theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ t, (backend e m a).row 8 a.fixed t ∧ (backend e m a).segment s t (opening a .arm64) := by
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
    (he.fixedWord) (by rw [v4,addrPlus]; exact congrArg addr (Nat.add_zero _)) a.fixed he.fixedEq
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
    ∀ {s h pos z rs}, Cursor m a h (z::rs) → (backend e m a).row h pos s →
    ∃ t, (backend e m a).amount h pos z t ∧ (backend e m a).segment s t (Lantern.Reference.UpgradeSize.fetch a h .arm64 ++ fields a h z .arm64) := by
  intro s h pos z rs cur hs
  let s16 := s
  obtain ⟨h16,r0,r1,r2,r3,r4,mem⟩ := hs
  obtain ⟨s20,h20,w16,v16,k16,m16⟩ := readAt ha he h16 (by decide) 5 3 0 (by decide) rfl
    (cur.firstWord he) (by rw [r3,addrPlus]; exact congrArg addr (Nat.add_zero _)) z.row.field cur.loaded.field
  have ne := notZero (Nat.pos_of_ne_zero cur.valid.nonzero) (cur.loaded.field ▸ SaturatingSub.u64At_lt m (a.table+h))
  let s24 := s20.advancePC
  have h24 : Ready e m a 6 s24 := h20.inc
  have w20 := one (t:=s24) ha h20 (by decide) (show (ops e a)[5]! = .cbz .W64 false (r 5) 104 from rfl) rfl rfl
    (by rw [cbz,v16,ite_eq_right ne]) .none (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have k20 (k : Nat) : get s24 k = get s20 k := rfl
  obtain ⟨s28,h28,w24,v24,k24,m24⟩ := register ha h24 (by decide) (show (ops e a)[6]! = sumReg 5 0 5 from rfl) rfl rfl
    5 (by decide) (addr (a.state+z.row.field)) (by change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) _ = _; rw [addRegStep,((k20 0).trans ((k16 0 (by decide) (by decide)).trans r0)),((k20 5).trans v16),addrPlus])
    .none (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  obtain ⟨s32,h32,w28,v28,k28,m28⟩ := readAt ha he h28 (by decide) 6 5 8 (by decide) rfl
    (cur.countWord he) (by rw [v24,addrPlus]) z.count cur.valid.countEq
  obtain ⟨s36,h36,w32,v32,k32,m32⟩ := readAt ha he h32 (by decide) 7 3 8 (by decide) rfl
    (cur.tableWord (i:=8) he (by decide) (by decide)) (by rw [((k28 3 (by decide) (by decide)).trans ((k24 3 (by decide) (by decide)).trans ((k20 3).trans ((k16 3 (by decide) (by decide)).trans r3)))),addrPlus]) z.row.stride cur.loaded.stride
  obtain ⟨s40,h40,w36,v36,k36,m36⟩ := register ha h36 (by decide) (show (ops e a)[9]! = .dataProc3 .W64 .MADD (r 8) (r 6) (r 7) .xzr from rfl) rfl rfl
    8 (by decide) (addr z.used) (by rw [mulStep,((k32 6 (by decide) (by decide)).trans v28),v32,addrMul,Part.used])
    .none (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  exact ⟨s40,⟨h40,
    ((k36 0 (by decide) (by decide)).trans ((k32 0 (by decide) (by decide)).trans ((k28 0 (by decide) (by decide)).trans ((k24 0 (by decide) (by decide)).trans ((k20 0).trans ((k16 0 (by decide) (by decide)).trans r0)))))),
    ((k36 1 (by decide) (by decide)).trans ((k32 1 (by decide) (by decide)).trans ((k28 1 (by decide) (by decide)).trans ((k24 1 (by decide) (by decide)).trans ((k20 1).trans ((k16 1 (by decide) (by decide)).trans r1)))))),
    ((k36 2 (by decide) (by decide)).trans ((k32 2 (by decide) (by decide)).trans ((k28 2 (by decide) (by decide)).trans ((k24 2 (by decide) (by decide)).trans ((k20 2).trans ((k16 2 (by decide) (by decide)).trans r2)))))),
    ((k36 3 (by decide) (by decide)).trans ((k32 3 (by decide) (by decide)).trans ((k28 3 (by decide) (by decide)).trans ((k24 3 (by decide) (by decide)).trans ((k20 3).trans ((k16 3 (by decide) (by decide)).trans r3)))))),
    ((k36 4 (by decide) (by decide)).trans ((k32 4 (by decide) (by decide)).trans ((k28 4 (by decide) (by decide)).trans ((k24 4 (by decide) (by decide)).trans ((k20 4).trans ((k16 4 (by decide) (by decide)).trans r4)))))),
    v36,
    (congrArg (fun b : Arm64.Memory => b.read8) ((((m36.trans m32).trans m28).trans m24).trans m16)).trans mem⟩,(w16.join (w20.join (w24.join (w28.join (w32.join w36)))))⟩

end Lantern.ARM64.UpgradeSize
