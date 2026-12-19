import LanternProofs.ARM64.BeaconStateCopy.Start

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

theorem blockQuery (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → (backend e m a).ready b h pos z s →
    ∃ t, (if z.extra ≤ z.row.limit then (backend e m a).check b h pos z t else (backend e m a).failed b t) ∧
      (backend e m a).segment s t (Lantern.Proofs.BeaconStateCopy.query a h z .arm64) := by
  intro b s h pos z rs _stable cur hs
  let s84 := s
  obtain ⟨h84,r0,r1,r2,r3,r4,r8,mem⟩ := hs
  obtain ⟨s88,h88,w84,v84,k84,m84⟩ := readAt ha he h84 (by decide) 5 3 16 (by decide) rfl
    (cur.tableWord (i:=16) he.layout (by decide) (by decide)) (by rw [r3,addrPlus]) z.row.room cur.loaded.room
  obtain ⟨s92,h92,w88,v88,k88,m88⟩ := register ha h88 (by decide) (show (ops e a)[72]! = sumReg 5 1 5 from rfl) rfl rfl
    5 (by decide) (addr (a.room+z.row.room)) (by change e.prog.evalInst (regOp .ADD (r 5) (r 1) (r 5)) _ = _; rw [addRegStep,((k84 1 (by decide) (by decide)).trans r1),v84,addrPlus])
    .none (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  obtain ⟨s96,h96,w92,v92,k92,m92⟩ := readAt ha he h92 (by decide) 6 5 0 (by decide) rfl
    (cur.roomWord he.layout) (by rw [v88,addrPlus]; exact congrArg addr (Nat.add_zero _)) z.extra cur.valid.extraEq
  obtain ⟨s100,h100,w96,v96,k96,m96⟩ := readAt ha he h96 (by decide) 7 3 40 (by decide) rfl
    (cur.tableWord (i:=40) he.layout (by decide) (by decide)) (by rw [((k92 3 (by decide) (by decide)).trans ((k88 3 (by decide) (by decide)).trans ((k84 3 (by decide) (by decide)).trans r3))),addrPlus]) z.row.limit cur.loaded.limit
  let s104 := flags s100 (addr z.row.limit) (addr z.extra)
  have h104 : Ready e m a 76 s104 := h100.flags (addr z.row.limit) (addr z.extra)
  have w100 := one (t:=s104) ha h100 (by decide) (show (ops e a)[75]! = regOp .SUBS .xzr (r 7) (r 6) from rfl) rfl rfl
    (by rw [cmpStep,v96,((k96 6 (by decide) (by decide)).trans v92)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  have test : ConditionHolds .CC s104.pstate = decide (z.row.limit < z.extra) := by
    change ConditionHolds .CC (AddWithCarry64 (addr z.row.limit) (~~~(addr z.extra)) true).2 = _
    rw [condCC]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,BitVec.lt_def,addrNat (show z.row.limit < cap from
      cur.loaded.limit ▸ SaturatingSub.u64At_lt m (a.table+h+40)),
      addrNat (show z.extra < cap from cur.valid.extraEq ▸ SaturatingSub.u64At_lt m (a.room+z.row.room))]
  by_cases hz : z.extra ≤ z.row.limit
  · simp only [ite_eq_left hz]
    let s108 := s104.advancePC
    have h108 : Ready e m a 77 s108 := h104.inc
    have w104 := one (t:=s108) ha h104 (by decide) (show (ops e a)[76]! = .bCond .CC 92 from rfl) rfl rfl
      (by rw [branch _ _ _ _ _ test,decide_eq_false (Nat.not_lt.mpr hz)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
    exact ⟨s108,⟨h108,
      ((k96 0 (by decide) (by decide)).trans ((k92 0 (by decide) (by decide)).trans ((k88 0 (by decide) (by decide)).trans ((k84 0 (by decide) (by decide)).trans r0)))),
      ((k96 1 (by decide) (by decide)).trans ((k92 1 (by decide) (by decide)).trans ((k88 1 (by decide) (by decide)).trans ((k84 1 (by decide) (by decide)).trans r1)))),
      ((k96 2 (by decide) (by decide)).trans ((k92 2 (by decide) (by decide)).trans ((k88 2 (by decide) (by decide)).trans ((k84 2 (by decide) (by decide)).trans r2)))),
      ((k96 3 (by decide) (by decide)).trans ((k92 3 (by decide) (by decide)).trans ((k88 3 (by decide) (by decide)).trans ((k84 3 (by decide) (by decide)).trans r3)))),
      ((k96 4 (by decide) (by decide)).trans ((k92 4 (by decide) (by decide)).trans ((k88 4 (by decide) (by decide)).trans ((k84 4 (by decide) (by decide)).trans r4)))),
      ((k96 8 (by decide) (by decide)).trans ((k92 8 (by decide) (by decide)).trans ((k88 8 (by decide) (by decide)).trans ((k84 8 (by decide) (by decide)).trans r8)))),
      ((k96 6 (by decide) (by decide)).trans v92),
      (congrArg (fun b : Arm64.Memory => b.read8) ((m96).trans ((m92).trans ((m88).trans m84)))).trans mem⟩,
      ((w84).join ((w88).join ((w92).join ((w96).join ((w100).join w104)))))⟩
  · simp only [ite_eq_right hz]
    let s180 := s104.setPC (s104.pc+92)
    have h180 : Ready e m a 99 s180 := h104.hop 92 (j:=99) rfl
    have w104 := one (t:=s180) ha h104 (by decide) (show (ops e a)[76]! = .bCond .CC 92 from rfl) rfl rfl
      (by rw [branch _ _ _ _ _ test,decide_eq_true (Nat.lt_of_not_le hz)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
    exact ⟨s180,⟨h180,
      (congrArg (fun b : Arm64.Memory => b.read8) ((m96).trans ((m92).trans ((m88).trans m84)))).trans mem⟩,
      ((w84).join ((w88).join ((w92).join ((w96).join ((w100).join w104)))))⟩

theorem blockMultiply (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.extra ≤ z.row.limit → (backend e m a).check b h pos z s →
    ∃ t, (if z.used+z.request < cap then (backend e m a).plus b h pos z t else (backend e m a).failed b t) ∧
      (backend e m a).segment s t (product a h .arm64) := by
  intro b s h pos z rs _stable cur limit hs
  let s108 := s
  obtain ⟨h108,r0,r1,r2,r3,r4,r8,r6,mem⟩ := hs
  obtain ⟨s112,h112,w108,v108,k108,m108⟩ := readAt ha he h108 (by decide) 7 3 24 (by decide) rfl
    (cur.tableWord (i:=24) he.layout (by decide) (by decide)) (by rw [r3,addrPlus]) z.row.width cur.loaded.width
  obtain ⟨s116,h116,w112,v112,k112,m112⟩ := register ha h112 (by decide) (show (ops e a)[78]! = .dataProc3 .W64 .MADD (r 6) (r 6) (r 7) .xzr from rfl) rfl rfl
    6 (by decide) (addr z.request) (by rw [mulStep,((k108 6 (by decide) (by decide)).trans r6),v108,addrMul,Part.request])
    .none (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
  let s120 := adds s116 8 (addr z.used) (addr z.request)
  have h120 : Ready e m a 80 s120 := h116.adds 8 (by decide) (addr z.used) (addr z.request)
  have w116 := one (t:=s120) ha h116 (by decide) (show (ops e a)[79]! = regOp .ADDS (r 8) (r 8) (r 6) from rfl) rfl rfl
    (by rw [addsReg,((k112 8 (by decide) (by decide)).trans ((k108 8 (by decide) (by decide)).trans r8)),v112]) .none (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  have v116 : get s120 8 = addr (z.used+z.request) := by
    change get (put s116 8 (addr z.used+addr z.request)) 8 = _
    rw [getPutSame _ _ _ (by decide),addrPlus]
  have k116 (b : Nat) (hb : b < 31) (hne : b ≠ 8) : get s120 b = get s116 b := by
    change get (put s116 8 _) b = _
    rw [getPutOther _ _ _ _ (by intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega)]
  have m116 : s120.mem = s116.mem := rfl
  have test : ConditionHolds .CS s120.pstate = decide (cap ≤ z.used+z.request) :=
    carry s116 8 z.used z.request (cur.valid.usedLt he.layout) ((limitTest cur.valid).mp limit)
  by_cases hz : z.used+z.request < cap
  · simp only [ite_eq_left hz]
    let s124 := s120.advancePC
    have h124 : Ready e m a 81 s124 := h120.inc
    have w120 := one (t:=s124) ha h120 (by decide) (show (ops e a)[80]! = .bCond .CS 76 from rfl) rfl rfl
      (by rw [branch _ _ _ _ _ test,decide_eq_false (Nat.not_le.mpr hz)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
    exact ⟨s124,⟨h124,
      ((k116 0 (by decide) (by decide)).trans ((k112 0 (by decide) (by decide)).trans ((k108 0 (by decide) (by decide)).trans r0))),
      ((k116 1 (by decide) (by decide)).trans ((k112 1 (by decide) (by decide)).trans ((k108 1 (by decide) (by decide)).trans r1))),
      ((k116 2 (by decide) (by decide)).trans ((k112 2 (by decide) (by decide)).trans ((k108 2 (by decide) (by decide)).trans r2))),
      ((k116 3 (by decide) (by decide)).trans ((k112 3 (by decide) (by decide)).trans ((k108 3 (by decide) (by decide)).trans r3))),
      ((k116 4 (by decide) (by decide)).trans ((k112 4 (by decide) (by decide)).trans ((k108 4 (by decide) (by decide)).trans r4))),
      v116,
      (congrArg (fun b : Arm64.Memory => b.read8) ((m116).trans ((m112).trans m108))).trans mem⟩,
      ((w108).join ((w112).join ((w116).join w120)))⟩
  · simp only [ite_eq_right hz]
    let s180 := s120.setPC (s120.pc+76)
    have h180 : Ready e m a 99 s180 := h120.hop 76 (j:=99) rfl
    have w120 := one (t:=s180) ha h120 (by decide) (show (ops e a)[80]! = .bCond .CS 76 from rfl) rfl rfl
      (by rw [branch _ _ _ _ _ test,decide_eq_true (Nat.le_of_not_lt hz)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
    exact ⟨s180,⟨h180,
      (congrArg (fun b : Arm64.Memory => b.read8) ((m116).trans ((m112).trans m108))).trans mem⟩,
      ((w108).join ((w112).join ((w116).join w120)))⟩

theorem blockMinimum (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.used+z.request < cap → (backend e m a).plus b h pos z s →
    ∃ t, (if z.allotted+7 < cap then (backend e m a).round b h pos z t else (backend e m a).failed b t) ∧
      (backend e m a).segment s t (reserve a h z .arm64) := by
  intro b s h pos z rs _stable cur small hs
  let s124 := s
  obtain ⟨h124,r0,r1,r2,r3,r4,r8,mem⟩ := hs
  obtain ⟨s128,h128,w124,v124,k124,m124⟩ := readAt ha he h124 (by decide) 5 3 32 (by decide) rfl
    (cur.tableWord (i:=32) he.layout (by decide) (by decide)) (by rw [r3,addrPlus]) z.row.minimum cur.loaded.minimum
  let s132 := flags s128 (addr (z.used+z.request)) (addr z.row.minimum)
  have h132 : Ready e m a 83 s132 := h128.flags (addr (z.used+z.request)) (addr z.row.minimum)
  have w128 := one (t:=s132) ha h128 (by decide) (show (ops e a)[82]! = regOp .SUBS .xzr (r 8) (r 5) from rfl) rfl rfl
    (by rw [cmpStep,((k124 8 (by decide) (by decide)).trans r8),v124] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  have mn : z.row.minimum < cap := cur.loaded.minimum ▸ SaturatingSub.u64At_lt m (a.table+h+32)
  obtain ⟨s136,h136,w132,v132,k132,m132⟩ := register ha h132 (by decide) (show (ops e a)[83]! = .condSelect .W64 .CSEL (r 8) (r 5) (r 8) .CC from rfl) rfl rfl
    8 (by decide) (addr z.allotted) (by
      have hh := secondSelect e.prog s128 _ _ (((k124 8 (by decide) (by decide)).trans r8)) (v124)
      change e.prog.evalInst chooseMin (flags s128 _ _) = _
      rw [hh,addrNat small,addrNat mn,Part.allotted]
      split
      · rename_i less;rw [Nat.max_eq_right (Nat.le_of_lt less)]
      · rename_i less;rw [Nat.max_eq_left (Nat.le_of_not_lt less)])
    .none (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  let s140 := adds s136 8 (addr z.allotted) (addr 7)
  have h140 : Ready e m a 85 s140 := h136.adds 8 (by decide) (addr z.allotted) (addr 7)
  have w136 := one (t:=s140) ha h136 (by decide) (show (ops e a)[84]! = immOp .ADDS 8 8 7 from rfl) rfl rfl
    (by rw [addsImm,v132]) .none (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
  have v136 : get s140 8 = addr (z.allotted+7) := by
    change get (put s136 8 (addr z.allotted+addr 7)) 8 = _
    rw [getPutSame _ _ _ (by decide),addrPlus]
  have k136 (b : Nat) (hb : b < 31) (hne : b ≠ 8) : get s140 b = get s136 b := by
    change get (put s136 8 _) b = _
    rw [getPutOther _ _ _ _ (by intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega)]
  have m136 : s140.mem = s136.mem := rfl
  have test : ConditionHolds .CS s140.pstate = decide (cap ≤ z.allotted+7) :=
    carry s136 8 z.allotted 7 (allottedLt cur.loaded small) (by decide)
  by_cases hz : z.allotted+7 < cap
  · simp only [ite_eq_left hz]
    let s144 := s140.advancePC
    have h144 : Ready e m a 86 s144 := h140.inc
    have w140 := one (t:=s144) ha h140 (by decide) (show (ops e a)[85]! = .bCond .CS 56 from rfl) rfl rfl
      (by rw [branch _ _ _ _ _ test,decide_eq_false (Nat.not_le.mpr hz)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
    exact ⟨s144,⟨h144,
      ((k136 0 (by decide) (by decide)).trans ((k132 0 (by decide) (by decide)).trans ((k124 0 (by decide) (by decide)).trans r0))),
      ((k136 1 (by decide) (by decide)).trans ((k132 1 (by decide) (by decide)).trans ((k124 1 (by decide) (by decide)).trans r1))),
      ((k136 2 (by decide) (by decide)).trans ((k132 2 (by decide) (by decide)).trans ((k124 2 (by decide) (by decide)).trans r2))),
      ((k136 3 (by decide) (by decide)).trans ((k132 3 (by decide) (by decide)).trans ((k124 3 (by decide) (by decide)).trans r3))),
      ((k136 4 (by decide) (by decide)).trans ((k132 4 (by decide) (by decide)).trans ((k124 4 (by decide) (by decide)).trans r4))),
      v136,
      (congrArg (fun b : Arm64.Memory => b.read8) ((m136).trans ((m132).trans m124))).trans mem⟩,
      ((w124).join ((w128).join ((w132).join ((w136).join w140))))⟩
  · simp only [ite_eq_right hz]
    let s180 := s140.setPC (s140.pc+56)
    have h180 : Ready e m a 99 s180 := h140.hop 56 (j:=99) rfl
    have w140 := one (t:=s180) ha h140 (by decide) (show (ops e a)[85]! = .bCond .CS 56 from rfl) rfl rfl
      (by rw [branch _ _ _ _ _ test,decide_eq_true (Nat.le_of_not_lt hz)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
    exact ⟨s180,⟨h180,
      (congrArg (fun b : Arm64.Memory => b.read8) ((m136).trans ((m132).trans m124))).trans mem⟩,
      ((w124).join ((w128).join ((w132).join ((w136).join w140))))⟩

theorem blockAdd (ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s h pos} {z : Part}, Stable m a b → pos < cap → z.allotted+7 < cap → (backend e m a).round b h pos z s →
    ∃ t, (if pos+z.space < cap then (backend e m a).turnAt b h (pos+z.space) t else (backend e m a).failed b t) ∧
      (backend e m a).segment s t (advance .arm64) := by
  intro b s h pos z _stable hp good hs
  let s144 := s
  obtain ⟨h144,r0,r1,r2,r3,r4,r8,mem⟩ := hs
  obtain ⟨s148,h148,w144,v144,k144,m144⟩ := register ha h144 (by decide) (show (ops e a)[86]! = shr 8 8 3 from rfl) rfl rfl
    8 (by decide) (addr (z.allotted+7) >>> 3) (by have hh : e.prog.evalInst (shr 8 8 3) s144 = (put s144 8 (get s144 8 >>> 3)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lsrStep e.prog s144 8 8 3 (by decide);rw [hh,r8])
    .none (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
  obtain ⟨s152,h152,w148,v148,k148,m148⟩ := register ha h148 (by decide) (show (ops e a)[87]! = shl 8 8 3 from rfl) rfl rfl
    8 (by decide) (addr z.space) (by have hh : e.prog.evalInst (shl 8 8 3) s148 = (put s148 8 (get s148 8 <<< 3)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lslStep e.prog s148 8 8 3 (by decide) (by decide);rw [hh,v144,rounded _ good])
    .none (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
  let s156 := adds s152 4 (addr pos) (addr z.space)
  have h156 : Ready e m a 89 s156 := h152.adds 4 (by decide) (addr pos) (addr z.space)
  have w152 := one (t:=s156) ha h152 (by decide) (show (ops e a)[88]! = regOp .ADDS (r 4) (r 4) (r 8) from rfl) rfl rfl
    (by rw [addsReg,((k148 4 (by decide) (by decide)).trans ((k144 4 (by decide) (by decide)).trans r4)),v148]) .none (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
  have v152 : get s156 4 = addr (pos+z.space) := by
    change get (put s152 4 (addr pos+addr z.space)) 4 = _
    rw [getPutSame _ _ _ (by decide),addrPlus]
  have k152 (b : Nat) (hb : b < 31) (hne : b ≠ 4) : get s156 b = get s152 b := by
    change get (put s152 4 _) b = _
    rw [getPutOther _ _ _ _ (by intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega)]
  have m152 : s156.mem = s152.mem := rfl
  have test : ConditionHolds .CS s156.pstate = decide (cap ≤ pos+z.space) :=
    carry s152 4 pos z.space hp (spaceLt good)
  by_cases hz : pos+z.space < cap
  · simp only [ite_eq_left hz]
    let s160 := s156.advancePC
    have h160 : Ready e m a 90 s160 := h156.inc
    have w156 := one (t:=s160) ha h156 (by decide) (show (ops e a)[89]! = .bCond .CS 40 from rfl) rfl rfl
      (by rw [branch _ _ _ _ _ test,decide_eq_false (Nat.not_le.mpr hz)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
    exact ⟨s160,⟨h160,
      ((k152 0 (by decide) (by decide)).trans ((k148 0 (by decide) (by decide)).trans ((k144 0 (by decide) (by decide)).trans r0))),
      ((k152 1 (by decide) (by decide)).trans ((k148 1 (by decide) (by decide)).trans ((k144 1 (by decide) (by decide)).trans r1))),
      ((k152 2 (by decide) (by decide)).trans ((k148 2 (by decide) (by decide)).trans ((k144 2 (by decide) (by decide)).trans r2))),
      ((k152 3 (by decide) (by decide)).trans ((k148 3 (by decide) (by decide)).trans ((k144 3 (by decide) (by decide)).trans r3))),
      v152,
      (congrArg (fun b : Arm64.Memory => b.read8) ((m152).trans ((m148).trans m144))).trans mem⟩,
      ((w144).join ((w148).join ((w152).join w156)))⟩
  · simp only [ite_eq_right hz]
    let s180 := s156.setPC (s156.pc+40)
    have h180 : Ready e m a 99 s180 := h156.hop 40 (j:=99) rfl
    have w156 := one (t:=s180) ha h156 (by decide) (show (ops e a)[89]! = .bCond .CS 40 from rfl) rfl rfl
      (by rw [branch _ _ _ _ _ test,decide_eq_true (Nat.le_of_not_lt hz)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
    exact ⟨s180,⟨h180,
      (congrArg (fun b : Arm64.Memory => b.read8) ((m152).trans ((m148).trans m144))).trans mem⟩,
      ((w144).join ((w148).join ((w152).join w156)))⟩

theorem blockTurn (ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s h pos}, Stable m a b → (backend e m a).turnAt b h pos s → ∃ t, (backend e m a).row b (h+48) pos t ∧ (backend e m a).segment s t (Lantern.Proofs.BeaconStateCopy.turn .arm64) := by
  intro b s h pos _stable hs
  let s160 := s
  obtain ⟨h160,r0,r1,r2,r3,r4,mem⟩ := hs
  obtain ⟨s164,h164,w160,v160,k160,m160⟩ := register ha h160 (by decide) (show (ops e a)[90]! = immOp .ADD 3 3 48 from rfl) rfl rfl
    3 (by decide) (addr (a.table+(h+48))) (by rw [addImm,r3]; exact congrArg (fun x => (put s160 3 x).advancePC) ((addrPlus (a.table+h) 48).trans (by rw [Nat.add_assoc])))
    .none (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  let s16 := s164.setPC (s164.pc+(-316))
  have h16 : Ready e m a 12 s16 := h164.hop (-316) (j:=12) rfl
  have w164 := one (t:=s16) ha h164 (by decide) (show (ops e a)[91]! = .b (-316) from rfl) rfl rfl
    (by rfl) .none (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  exact ⟨s16,⟨h16,
    (getPc s164 0 _).trans (((k160 0 (by decide) (by decide)).trans r0)),
    (getPc s164 1 _).trans (((k160 1 (by decide) (by decide)).trans r1)),
    (getPc s164 2 _).trans (((k160 2 (by decide) (by decide)).trans r2)),
    (getPc s164 3 _).trans (v160),
    (getPc s164 4 _).trans (((k160 4 (by decide) (by decide)).trans r4)),
    (congrArg (fun b : Arm64.Memory => b.read8) ((memPC s164 _).trans m160)).trans mem⟩,
    ((w160).join w164)⟩


end Lantern.ARM64.BeaconStateCopy
