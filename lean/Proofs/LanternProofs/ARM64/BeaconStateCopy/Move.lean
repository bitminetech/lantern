import LanternProofs.ARM64.BeaconStateCopy.Tail
import LanternProofs.ARM64.BeaconStateCopy.Copy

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

open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}


open Lantern.Proofs.ARM64.lantern_app_store_slot (subsRegStep)

private theorem keepFlag (p : Program) (s : State) :
    p.evalInst (copyReg 12 8) s = (put s 12 (get s 8)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,copyReg,evalLogical,State.readReg,State.writeReg,shiftVal,shift64,
    show s.readReg64 .xzr = 0#64 from rfl] <;> rfl

abbrev subtractFlag (s : State) (d : Nat) (x y : BitVec 64) :=
  ((put s d (x-y)).setPState (AddWithCarry64 x (~~~y) true).2).advancePC

theorem Ready.subtractFlag (h : Ready e m a i s) (d : Nat) (hd : d < 18) (x y : BitVec 64) :
    Ready e m a (i+1) (BeaconStateCopy.subtractFlag s d x y) := by
  refine ⟨advancePcAt (s := (put s d (x-y)).setPState _) h.pc,h.running,h.sp,⟨h.vectors.1,h.vectors.2⟩,?_,
    h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩
  intro k lo hi
  change get (put s d (x-y)) k = _
  rw [getPutOther _ _ _ _ (by
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega),h.saved _ lo hi]


theorem blockMove (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Place m a h pos (z::rs) → pos < cap →
    (backend e m a).amount b h pos z s → ∃ c t, (backend e m a).ready c h pos z t ∧ Stable m a c ∧
    (pos + z.used ≤ a.capacity → Update m b c a z pos) ∧
    (backend e m a).segment s t (relocate .arm64 a h pos z) := by
  intro b s h pos z rs stable pl hp hs
  obtain ⟨h0,r0,r1,r2,r3,r4,r5,mem⟩ := hs
  have hu := pl.cur.valid.usedLt he.layout
  have hc := capLt he
  obtain ⟨s120,h120,p116,v116,k116,m116⟩ := readAtSpan ha he h0 (by decide) 9 2 0 (by decide) rfl
    (header he) (by rw [r2];exact BitVec.add_zero _) a.capacity he.capacity
  let s124 := subtractFlag s120 9 (addr a.capacity) (addr pos)
  have h124 : Ready e m a 31 s124 := h120.subtractFlag 9 (by decide) _ _
  have p120 := one (t:=s124) ha h120 (by decide)
    (show (ops e a)[30]! = regOp .SUBS (r 9) (r 9) (r 4) from rfl) rfl rfl
    (by rw [subsRegStep,v116,((k116 4 (by decide) (by decide)).trans r4)])
    .none (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  have k120 : ∀ d, d < 31 → d ≠ 9 → get s124 d = get s120 d := by
    intro d hd ne
    exact getPutOther s120 d 9 _ (by intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega)
  have v120 : get s124 9 = addr a.capacity - addr pos := getPutSame s120 9 _ (by decide)
  have m120 : s124.mem = s120.mem := rfl
  rw [relocate]
  by_cases fit : pos ≤ a.capacity
  case neg =>
    rw [ite_eq_right fit]
    let s284 := s124.setPC (s124.pc+(160))
    have h284 : Ready e m a 71 s284 := h124.hop (160) (j:=71) rfl
    have p124 := one (t:=s284) ha h124 (by decide) (show (ops e a)[31]! = .bCond .CC (160) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s124.pstate = true from (lowerCC (x:=a.capacity) (y:=pos) (hc) (hp)).trans (decide_eq_true (Nat.lt_of_not_ge fit)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
    have k124 : ∀ d, get s284 d = get s124 d := fun d => getPc s124 d _
    have m124 : s284.mem = s124.mem := memPC s124 _
    exact ⟨b,s284,⟨h284,((k124 0).trans ((k120 0 (by decide) (by decide)).trans ((k116 0 (by decide) (by decide)).trans r0))),
          ((k124 1).trans ((k120 1 (by decide) (by decide)).trans ((k116 1 (by decide) (by decide)).trans r1))),
          ((k124 2).trans ((k120 2 (by decide) (by decide)).trans ((k116 2 (by decide) (by decide)).trans r2))),
          ((k124 3).trans ((k120 3 (by decide) (by decide)).trans ((k116 3 (by decide) (by decide)).trans r3))),
          ((k124 4).trans ((k120 4 (by decide) (by decide)).trans ((k116 4 (by decide) (by decide)).trans r4))),
          ((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans r5))),((congrArg (fun c : Arm64.Memory => c.read8) (m124.trans (m120.trans m116))).trans mem)⟩,stable,
      fun ok => (by omega),(p116.join (p120.join p124))⟩
  rw [ite_eq_left fit]
  let s128 := s124.advancePC
  have h128 : Ready e m a 32 s128 := h124.inc
  have p124 := one (t:=s128) ha h124 (by decide) (show (ops e a)[31]! = .bCond .CC (160) from rfl) rfl rfl
    (by rw [branch _ _ _ _ false (show ConditionHolds .CC s124.pstate = false from (lowerCC (x:=a.capacity) (y:=pos) (hc) (hp)).trans (decide_eq_false (Nat.not_lt.mpr fit)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
  have k124 : ∀ d, get s128 d = get s124 d := fun d => getPc s124 d _
  have m124 : s128.mem = s124.mem := memPC s124 _
  have left : a.capacity-pos < cap := by omega
  by_cases ok : pos+z.used ≤ a.capacity
  case neg =>
    rw [ite_eq_right ok]
    let s132 := flags s128 (addr (a.capacity-pos)) (addr (z.used))
    have h132 : Ready e m a 33 s132 := h128.flags _ _
    have p128 := one (t:=s132) ha h128 (by decide) (show (ops e a)[32]! = regOp .SUBS .xzr (r 9) (r 8) from rfl) rfl rfl
      (by rw [cmpStep,(((k124 9).trans v120).trans (addrMinus fit)),((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans r5)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
    let s284 := s132.setPC (s132.pc+(152))
    have h284 : Ready e m a 71 s284 := h132.hop (152) (j:=71) rfl
    have p132 := one (t:=s284) ha h132 (by decide) (show (ops e a)[33]! = .bCond .CC (152) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s132.pstate = true from (lowerCC (x:=a.capacity-pos) (y:=z.used) (left) (hu)).trans (decide_eq_true (by omega)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
    have k132 : ∀ d, get s284 d = get s132 d := fun d => getPc s132 d _
    have m132 : s284.mem = s132.mem := memPC s132 _
    exact ⟨b,s284,⟨h284,((k132 0).trans ((k124 0).trans ((k120 0 (by decide) (by decide)).trans ((k116 0 (by decide) (by decide)).trans r0)))),
          ((k132 1).trans ((k124 1).trans ((k120 1 (by decide) (by decide)).trans ((k116 1 (by decide) (by decide)).trans r1)))),
          ((k132 2).trans ((k124 2).trans ((k120 2 (by decide) (by decide)).trans ((k116 2 (by decide) (by decide)).trans r2)))),
          ((k132 3).trans ((k124 3).trans ((k120 3 (by decide) (by decide)).trans ((k116 3 (by decide) (by decide)).trans r3)))),
          ((k132 4).trans ((k124 4).trans ((k120 4 (by decide) (by decide)).trans ((k116 4 (by decide) (by decide)).trans r4)))),
          ((k132 8).trans ((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans r5)))),((congrArg (fun c : Arm64.Memory => c.read8) (m132.trans (m124.trans (m120.trans m116)))).trans mem)⟩,stable,
      fun ok => (by omega),(p116.join (p120.join (p124.join (p128.join p132))))⟩
  rw [ite_eq_left ok]
  let s132 := flags s128 (addr (a.capacity-pos)) (addr (z.used))
  have h132 : Ready e m a 33 s132 := h128.flags _ _
  have p128 := one (t:=s132) ha h128 (by decide) (show (ops e a)[32]! = regOp .SUBS .xzr (r 9) (r 8) from rfl) rfl rfl
    (by rw [cmpStep,(((k124 9).trans v120).trans (addrMinus fit)),((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans r5)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  let s136 := s132.advancePC
  have h136 : Ready e m a 34 s136 := h132.inc
  have p132 := one (t:=s136) ha h132 (by decide) (show (ops e a)[33]! = .bCond .CC (152) from rfl) rfl rfl
    (by rw [branch _ _ _ _ false (show ConditionHolds .CC s132.pstate = false from (lowerCC (x:=a.capacity-pos) (y:=z.used) (left) (hu)).trans (decide_eq_false (by omega)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  have k132 : ∀ d, get s136 d = get s132 d := fun d => getPc s132 d _
  have m132 : s136.mem = s132.mem := memPC s132 _
  obtain ⟨s140,h140,p136,v136,k136,m136⟩ := readAt ha he h136 (by decide) 5 3 0 (by decide) rfl
    (pl.cur.firstWord he.layout) (by rw [((k132 3).trans ((k124 3).trans ((k120 3 (by decide) (by decide)).trans ((k116 3 (by decide) (by decide)).trans r3))))];exact BitVec.add_zero _) z.row.field pl.cur.loaded.field
  obtain ⟨s144,h144,p140,v140,k140,m140⟩ := register ha h140 (by decide) (show (ops e a)[35]! = .addSubShift .W64 .ADD (r 6) (r 2) (r 5) .LSL 0 from rfl) rfl rfl
    6 (by decide) (addr (a.size+z.row.field)) (by change e.prog.evalInst (regOp .ADD (r 6) (r 2) (r 5)) _ = _; rw [addRegStep,((k136 2 (by decide) (by decide)).trans ((k132 2).trans ((k124 2).trans ((k120 2 (by decide) (by decide)).trans ((k116 2 (by decide) (by decide)).trans r2))))),v136,addrPlus]) .none (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  obtain ⟨sp,hp1,pw,kw,wr⟩ := writeAt ha h144 (by decide) 4 6 0 rfl (patchGrant he pl ok)
    (by rw [v140];exact BitVec.add_zero _) pos hp ((k140 4 (by decide) (by decide)).trans ((k136 4 (by decide) (by decide)).trans ((k132 4).trans ((k124 4).trans ((k120 4 (by decide) (by decide)).trans ((k116 4 (by decide) (by decide)).trans r4))))))
  rw [(m140.trans (m136.trans (m132.trans (m124.trans (m120.trans m116))))),mem] at wr
  by_cases empty : z.used = 0
  · rw [ite_eq_left empty]
    let s284 := sp.setPC (sp.pc+(136))
    have h284 : Ready e m a 71 s284 := hp1.hop (136) (j:=71) rfl
    have p148 := one (t:=s284) ha hp1 (by decide) (show (ops e a)[37]! = .cbz .W64 false (r 8) (136) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (show get sp 8 = 0 by rw [((kw 8).trans ((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans ((k132 8).trans ((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans r5))))))),empty];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨hp1.pc,hp1.sp,rfl,rfl⟩)
    have k148 : ∀ d, get s284 d = get sp d := fun d => getPc sp d _
    have m148 : s284.mem = sp.mem := memPC sp _
    have mf : Moved sp.mem.read8 s284.mem.read8 (a.state+z.offset) (a.out+pos) z.used := by rw [empty,m148];exact Moved.empty ..
    have done := update he pl ok stable wr mf
    exact ⟨_,s284,⟨h284,((k148 0).trans ((kw 0).trans ((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans ((k132 0).trans ((k124 0).trans ((k120 0 (by decide) (by decide)).trans ((k116 0 (by decide) (by decide)).trans r0)))))))),
          ((k148 1).trans ((kw 1).trans ((k140 1 (by decide) (by decide)).trans ((k136 1 (by decide) (by decide)).trans ((k132 1).trans ((k124 1).trans ((k120 1 (by decide) (by decide)).trans ((k116 1 (by decide) (by decide)).trans r1)))))))),
          ((k148 2).trans ((kw 2).trans ((k140 2 (by decide) (by decide)).trans ((k136 2 (by decide) (by decide)).trans ((k132 2).trans ((k124 2).trans ((k120 2 (by decide) (by decide)).trans ((k116 2 (by decide) (by decide)).trans r2)))))))),
          ((k148 3).trans ((kw 3).trans ((k140 3 (by decide) (by decide)).trans ((k136 3 (by decide) (by decide)).trans ((k132 3).trans ((k124 3).trans ((k120 3 (by decide) (by decide)).trans ((k116 3 (by decide) (by decide)).trans r3)))))))),
          ((k148 4).trans ((kw 4).trans ((k140 4 (by decide) (by decide)).trans ((k136 4 (by decide) (by decide)).trans ((k132 4).trans ((k124 4).trans ((k120 4 (by decide) (by decide)).trans ((k116 4 (by decide) (by decide)).trans r4)))))))),
          ((k148 8).trans ((kw 8).trans ((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans ((k132 8).trans ((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans r5)))))))),rfl⟩,done.1,fun _ => done.2,(p116.join (p120.join (p124.join (p128.join (p132.join (p136.join (p140.join (pw.join p148))))))))⟩
  have nz := empty
  rw [ite_eq_right nz]
  let s152 := sp.advancePC
  have h152 : Ready e m a 38 s152 := hp1.inc
  have p148 := one (t:=s152) ha hp1 (by decide) (show (ops e a)[37]! = .cbz .W64 false (r 8) (136) from rfl) rfl rfl
    (by rw [cbz,ite_eq_right (show get sp 8 ≠ 0 by rw [((kw 8).trans ((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans ((k132 8).trans ((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans r5)))))))];exact notZero (Nat.pos_of_ne_zero nz) hu)]) .none (Event.mk.injEq .. |>.mpr ⟨hp1.pc,hp1.sp,rfl,rfl⟩)
  have k148 : ∀ d, get s152 d = get sp d := fun d => getPc sp d _
  have m148 : s152.mem = sp.mem := memPC sp _
  obtain ⟨s156,h156,p152,v152,k152,m152⟩ := register ha h152 (by decide) (show (ops e a)[38]! = .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0 from rfl) rfl rfl
    5 (by decide) (addr (a.state+z.row.field)) (by change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) _ = _; rw [addRegStep,((k148 0).trans ((kw 0).trans ((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans ((k132 0).trans ((k124 0).trans ((k120 0 (by decide) (by decide)).trans ((k116 0 (by decide) (by decide)).trans r0)))))))),((k148 5).trans ((kw 5).trans ((k140 5 (by decide) (by decide)).trans v136))),addrPlus]) .none (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
  obtain ⟨s160,h160,p156,v156,k156,m156⟩ := readAt ha he h156 (by decide) 10 5 0 (by decide) rfl
    (pl.cur.offsetWord he.layout) (by rw [v152];exact BitVec.add_zero _) z.offset pl.cur.valid.offsetEq
  obtain ⟨s164,h164,p160,v160,k160,m160⟩ := register ha h160 (by decide) (show (ops e a)[40]! = .addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0 from rfl) rfl rfl
    10 (by decide) (addr (a.state+z.offset)) (by change e.prog.evalInst (regOp .ADD (r 10) (r 0) (r 10)) _ = _; rw [addRegStep,((k156 0 (by decide) (by decide)).trans ((k152 0 (by decide) (by decide)).trans ((k148 0).trans ((kw 0).trans ((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans ((k132 0).trans ((k124 0).trans ((k120 0 (by decide) (by decide)).trans ((k116 0 (by decide) (by decide)).trans r0)))))))))),v156,addrPlus]) .none (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  obtain ⟨s168,h168,p164,v164,k164,m164⟩ := register ha h164 (by decide) (show (ops e a)[41]! = .addSubShift .W64 .ADD (r 11) (r 2) (r 4) .LSL 0 from rfl) rfl rfl
    11 (by decide) (addr (a.size+pos)) (by change e.prog.evalInst (regOp .ADD (r 11) (r 2) (r 4)) _ = _; rw [addRegStep,((k160 2 (by decide) (by decide)).trans ((k156 2 (by decide) (by decide)).trans ((k152 2 (by decide) (by decide)).trans ((k148 2).trans ((kw 2).trans ((k140 2 (by decide) (by decide)).trans ((k136 2 (by decide) (by decide)).trans ((k132 2).trans ((k124 2).trans ((k120 2 (by decide) (by decide)).trans ((k116 2 (by decide) (by decide)).trans r2))))))))))),((k160 4 (by decide) (by decide)).trans ((k156 4 (by decide) (by decide)).trans ((k152 4 (by decide) (by decide)).trans ((k148 4).trans ((kw 4).trans ((k140 4 (by decide) (by decide)).trans ((k136 4 (by decide) (by decide)).trans ((k132 4).trans ((k124 4).trans ((k120 4 (by decide) (by decide)).trans ((k116 4 (by decide) (by decide)).trans r4))))))))))),addrPlus]) .none (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  obtain ⟨s172,h172,p168,v168,k168,m168⟩ := register ha h168 (by decide) (show (ops e a)[42]! = .logicalShift .W64 .ORR (r 12) .xzr (r 8) .LSL 0 from rfl) rfl rfl
    12 (by decide) (addr z.used) (by change e.prog.evalInst (copyReg 12 8) _ = _;rw [keepFlag,((k164 8 (by decide) (by decide)).trans ((k160 8 (by decide) (by decide)).trans ((k156 8 (by decide) (by decide)).trans ((k152 8 (by decide) (by decide)).trans ((k148 8).trans ((kw 8).trans ((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans ((k132 8).trans ((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans r5))))))))))))]) .none (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  obtain ⟨sf,hf,pf,mf,kf⟩ := runCopy ha he (pl.transfer he ok) h172 ⟨((k168 10 (by decide) (by decide)).trans ((k164 10 (by decide) (by decide)).trans v160)),
        ((k168 11 (by decide) (by decide)).trans v164),
        v168⟩ ((k168 8 (by decide) (by decide)).trans ((k164 8 (by decide) (by decide)).trans ((k160 8 (by decide) (by decide)).trans ((k156 8 (by decide) (by decide)).trans ((k152 8 (by decide) (by decide)).trans ((k148 8).trans ((kw 8).trans ((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans ((k132 8).trans ((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans r5))))))))))))) (hu)
  rw [ite_eq_right nz] at hf
  rw [(m168.trans (m164.trans (m160.trans (m156.trans (m152.trans m148)))))] at mf
  have done := update he pl ok stable wr mf
  exact ⟨_,sf,⟨hf,(kf.r0.trans ((k168 0 (by decide) (by decide)).trans ((k164 0 (by decide) (by decide)).trans ((k160 0 (by decide) (by decide)).trans ((k156 0 (by decide) (by decide)).trans ((k152 0 (by decide) (by decide)).trans ((k148 0).trans ((kw 0).trans ((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans ((k132 0).trans ((k124 0).trans ((k120 0 (by decide) (by decide)).trans ((k116 0 (by decide) (by decide)).trans r0)))))))))))))),
        (kf.r1.trans ((k168 1 (by decide) (by decide)).trans ((k164 1 (by decide) (by decide)).trans ((k160 1 (by decide) (by decide)).trans ((k156 1 (by decide) (by decide)).trans ((k152 1 (by decide) (by decide)).trans ((k148 1).trans ((kw 1).trans ((k140 1 (by decide) (by decide)).trans ((k136 1 (by decide) (by decide)).trans ((k132 1).trans ((k124 1).trans ((k120 1 (by decide) (by decide)).trans ((k116 1 (by decide) (by decide)).trans r1)))))))))))))),
        (kf.r2.trans ((k168 2 (by decide) (by decide)).trans ((k164 2 (by decide) (by decide)).trans ((k160 2 (by decide) (by decide)).trans ((k156 2 (by decide) (by decide)).trans ((k152 2 (by decide) (by decide)).trans ((k148 2).trans ((kw 2).trans ((k140 2 (by decide) (by decide)).trans ((k136 2 (by decide) (by decide)).trans ((k132 2).trans ((k124 2).trans ((k120 2 (by decide) (by decide)).trans ((k116 2 (by decide) (by decide)).trans r2)))))))))))))),
        (kf.r3.trans ((k168 3 (by decide) (by decide)).trans ((k164 3 (by decide) (by decide)).trans ((k160 3 (by decide) (by decide)).trans ((k156 3 (by decide) (by decide)).trans ((k152 3 (by decide) (by decide)).trans ((k148 3).trans ((kw 3).trans ((k140 3 (by decide) (by decide)).trans ((k136 3 (by decide) (by decide)).trans ((k132 3).trans ((k124 3).trans ((k120 3 (by decide) (by decide)).trans ((k116 3 (by decide) (by decide)).trans r3)))))))))))))),
        (kf.r4.trans ((k168 4 (by decide) (by decide)).trans ((k164 4 (by decide) (by decide)).trans ((k160 4 (by decide) (by decide)).trans ((k156 4 (by decide) (by decide)).trans ((k152 4 (by decide) (by decide)).trans ((k148 4).trans ((kw 4).trans ((k140 4 (by decide) (by decide)).trans ((k136 4 (by decide) (by decide)).trans ((k132 4).trans ((k124 4).trans ((k120 4 (by decide) (by decide)).trans ((k116 4 (by decide) (by decide)).trans r4)))))))))))))),
        (kf.r8.trans ((k168 8 (by decide) (by decide)).trans ((k164 8 (by decide) (by decide)).trans ((k160 8 (by decide) (by decide)).trans ((k156 8 (by decide) (by decide)).trans ((k152 8 (by decide) (by decide)).trans ((k148 8).trans ((kw 8).trans ((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans ((k132 8).trans ((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans r5)))))))))))))),rfl⟩,done.1,fun _ => done.2,(p116.join (p120.join (p124.join (p128.join (p132.join (p136.join (p140.join (pw.join (p148.join (p152.join (p156.join (p160.join (p164.join (p168.join pf))))))))))))))⟩

end Lantern.ARM64.BeaconStateCopy
