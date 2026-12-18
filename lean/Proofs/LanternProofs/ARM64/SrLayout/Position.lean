import LanternProofs.ARM64.SrLayout.Level

namespace Lantern.ARM64.SrLayout

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SrLayout
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Row} {rs : List Row}

theorem blockPosition (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → (backend e m a).total h pos z s →
    ∃ t, (backend e m a).mode h pos z t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (position z .arm64) := by
  intro s h pos z rs cur hs
  let s120 := s
  obtain ⟨h120,r0,r1,r2,r3,r4,r5,r6,r7,r8,r10,r11⟩ := hs
  obtain ⟨s124,h124,w120,v120,k120,m120⟩ := register ha h120 (by decide) (show instrs[30]! = copyReg 9 4 from rfl) rfl rfl
    9 (by decide) (addr pos) (by rw [copyStep,r4])
    .none (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  obtain ⟨s128,h128,w124,v124,k124,m124⟩ := register ha h124 (by decide) (show instrs[31]! = shl 10 10 5 from rfl) rfl rfl
    10 (by decide) (addr (32*(levels (z.cap a.count)).1)) (by have hh : e.prog.evalInst (shl 10 10 5) s124 = (put s124 10 (get s124 10 <<< 5)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lslStep e.prog s124 10 10 5 (by decide) (by decide); rw [hh,((k120 10 (by decide) (by decide)).trans r10),leftShift _ 5] <;> rfl)
    .none (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
  obtain ⟨s132,h132,w128,v128,k128,m128⟩ := register ha h128 (by decide) (show instrs[32]! = sumReg 10 4 10 from rfl) rfl rfl
    10 (by decide) (addr (z.dirty a.count pos)) (by change e.prog.evalInst (regOp .ADD (r 10) (r 4) (r 10)) _ = _; rw [addRegStep,((k124 4 (by decide) (by decide)).trans ((k120 4 (by decide) (by decide)).trans r4)),v124,addrPlus] <;> rfl)
    .none (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  obtain ⟨s136,h136,w132,v132,k132,m132⟩ := register ha h132 (by decide) (show instrs[33]! = shl 12 11 3 from rfl) rfl rfl
    12 (by decide) (addr (8*(levels (z.cap a.count)).2)) (by have hh : e.prog.evalInst (shl 12 11 3) s132 = (put s132 12 (get s132 11 <<< 3)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lslStep e.prog s132 12 11 3 (by decide) (by decide); rw [hh,((k128 11 (by decide) (by decide)).trans ((k124 11 (by decide) (by decide)).trans ((k120 11 (by decide) (by decide)).trans r11))),leftShift _ 3] <;> rfl)
    .none (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  obtain ⟨s140,h140,w136,v136,k136,m136⟩ := register ha h136 (by decide) (show instrs[34]! = sumReg 4 10 12 from rfl) rfl rfl
    4 (by decide) (addr (z.afterBits a.count pos)) (by change e.prog.evalInst (regOp .ADD (r 4) (r 10) (r 12)) _ = _; rw [addRegStep,((k132 10 (by decide) (by decide)).trans v128),v132,addrPlus] <;> rfl)
    .none (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
  obtain ⟨s144,h144,w140,v140,k140,m140⟩ := register ha h140 (by decide) (show instrs[35]! = movZ 12 0 from rfl) rfl rfl
    12 (by decide) (addr 0) (by exact movZStep ..)
    .none (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  rw [position]
  by_cases hz : z.width = 0
  · rw [ite_eq_left hz]
    let s160 := s144.setPC (s144.pc+16)
    have h160 : Ready e m a 40 s160 := h144.hop 16 (j:=40) rfl
    have w144 := one (t:=s160) ha h144 (by decide) (show instrs[36]! = .cbz .W64 false (r 8) 16 from rfl) rfl rfl
      (by rw [cbz,((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans ((k132 8 (by decide) (by decide)).trans ((k128 8 (by decide) (by decide)).trans ((k124 8 (by decide) (by decide)).trans ((k120 8 (by decide) (by decide)).trans r8)))))),ite_eq_left (show addr z.width = 0 by rw [hz];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
    have m144 : s160.mem = s144.mem := hopMem _ _
    have k144 (b : Nat) : get s160 b = get s144 b := getPc _ _ _
    exact ⟨s160,⟨h160,
      ((k144 0).trans ((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans ((k132 0 (by decide) (by decide)).trans ((k128 0 (by decide) (by decide)).trans ((k124 0 (by decide) (by decide)).trans ((k120 0 (by decide) (by decide)).trans r0))))))),
      ((k144 1).trans ((k140 1 (by decide) (by decide)).trans ((k136 1 (by decide) (by decide)).trans ((k132 1 (by decide) (by decide)).trans ((k128 1 (by decide) (by decide)).trans ((k124 1 (by decide) (by decide)).trans ((k120 1 (by decide) (by decide)).trans r1))))))),
      ((k144 2).trans ((k140 2 (by decide) (by decide)).trans ((k136 2 (by decide) (by decide)).trans ((k132 2 (by decide) (by decide)).trans ((k128 2 (by decide) (by decide)).trans ((k124 2 (by decide) (by decide)).trans ((k120 2 (by decide) (by decide)).trans r2))))))),
      ((k144 3).trans ((k140 3 (by decide) (by decide)).trans ((k136 3 (by decide) (by decide)).trans ((k132 3 (by decide) (by decide)).trans ((k128 3 (by decide) (by decide)).trans ((k124 3 (by decide) (by decide)).trans ((k120 3 (by decide) (by decide)).trans r3))))))),
      (((k144 4).trans ((k140 4 (by decide) (by decide)).trans v136))).trans (by rw [Row.next,hz,Nat.mul_zero,Nat.add_zero]),
      ((k144 5).trans ((k140 5 (by decide) (by decide)).trans ((k136 5 (by decide) (by decide)).trans ((k132 5 (by decide) (by decide)).trans ((k128 5 (by decide) (by decide)).trans ((k124 5 (by decide) (by decide)).trans ((k120 5 (by decide) (by decide)).trans r5))))))),
      ((k144 6).trans ((k140 6 (by decide) (by decide)).trans ((k136 6 (by decide) (by decide)).trans ((k132 6 (by decide) (by decide)).trans ((k128 6 (by decide) (by decide)).trans ((k124 6 (by decide) (by decide)).trans ((k120 6 (by decide) (by decide)).trans r6))))))),
      ((k144 7).trans ((k140 7 (by decide) (by decide)).trans ((k136 7 (by decide) (by decide)).trans ((k132 7 (by decide) (by decide)).trans ((k128 7 (by decide) (by decide)).trans ((k124 7 (by decide) (by decide)).trans ((k120 7 (by decide) (by decide)).trans r7))))))),
      ((k144 8).trans ((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans ((k132 8 (by decide) (by decide)).trans ((k128 8 (by decide) (by decide)).trans ((k124 8 (by decide) (by decide)).trans ((k120 8 (by decide) (by decide)).trans r8))))))),
      ((k144 9).trans ((k140 9 (by decide) (by decide)).trans ((k136 9 (by decide) (by decide)).trans ((k132 9 (by decide) (by decide)).trans ((k128 9 (by decide) (by decide)).trans ((k124 9 (by decide) (by decide)).trans v120)))))),
      ((k144 10).trans ((k140 10 (by decide) (by decide)).trans ((k136 10 (by decide) (by decide)).trans ((k132 10 (by decide) (by decide)).trans v128)))),
      ((k144 11).trans ((k140 11 (by decide) (by decide)).trans ((k136 11 (by decide) (by decide)).trans ((k132 11 (by decide) (by decide)).trans ((k128 11 (by decide) (by decide)).trans ((k124 11 (by decide) (by decide)).trans ((k120 11 (by decide) (by decide)).trans r11))))))),
      (((k144 12).trans v140)).trans (by rw [Row.copies,ite_eq_left hz])⟩,
      congrArg (fun b : Arm64.Memory => b.read8) ((m144).trans ((m140).trans ((m136).trans ((m132).trans ((m128).trans ((m124).trans m120)))))),
      ((w120).join ((w124).join ((w128).join ((w132).join ((w136).join ((w140).join w144))))))⟩
  · rw [ite_eq_right hz]
    have nz : addr z.width ≠ 0 := notZero (by omega) (Nat.lt_of_le_of_lt cur.good.2.2.1 (by decide))
    let s148 := s144.advancePC
    have h148 : Ready e m a 37 s148 := h144.inc
    have w144 := one (t:=s148) ha h144 (by decide) (show instrs[36]! = .cbz .W64 false (r 8) 16 from rfl) rfl rfl
      (by rw [cbz,((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans ((k132 8 (by decide) (by decide)).trans ((k128 8 (by decide) (by decide)).trans ((k124 8 (by decide) (by decide)).trans ((k120 8 (by decide) (by decide)).trans r8)))))),ite_eq_right nz]) .none (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
    have m144 : s148.mem = s144.mem := rfl
    have k144 (b : Nat) : get s148 b = get s144 b := rfl
    obtain ⟨s152,h152,w148,v148,k148,m148⟩ := register ha h148 (by decide) (show instrs[37]! = copyReg 12 4 from rfl) rfl rfl
      12 (by decide) (addr (z.afterBits a.count pos)) (by rw [copyStep,((k144 4).trans ((k140 4 (by decide) (by decide)).trans v136))])
      .none (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
    obtain ⟨s156,h156,w152,v152,k152,m152⟩ := register ha h152 (by decide) (show instrs[38]! = .dataProc3 .W64 .MADD (r 13) (r 7) (r 8) .xzr from rfl) rfl rfl
      13 (by decide) (addr (z.cap a.count*z.width)) (by rw [mulStep,((k148 7 (by decide) (by decide)).trans ((k144 7).trans ((k140 7 (by decide) (by decide)).trans ((k136 7 (by decide) (by decide)).trans ((k132 7 (by decide) (by decide)).trans ((k128 7 (by decide) (by decide)).trans ((k124 7 (by decide) (by decide)).trans ((k120 7 (by decide) (by decide)).trans r7)))))))),((k148 8 (by decide) (by decide)).trans ((k144 8).trans ((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans ((k132 8 (by decide) (by decide)).trans ((k128 8 (by decide) (by decide)).trans ((k124 8 (by decide) (by decide)).trans ((k120 8 (by decide) (by decide)).trans r8)))))))),addrMul])
      .none (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
    obtain ⟨s160,h160,w156,v156,k156,m156⟩ := register ha h156 (by decide) (show instrs[39]! = sumReg 4 4 13 from rfl) rfl rfl
      4 (by decide) (addr (z.next a.count pos)) (by change e.prog.evalInst (regOp .ADD (r 4) (r 4) (r 13)) _ = _; rw [addRegStep,((k152 4 (by decide) (by decide)).trans ((k148 4 (by decide) (by decide)).trans ((k144 4).trans ((k140 4 (by decide) (by decide)).trans v136)))),v152,addrPlus] <;> rfl)
      .none (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
    exact ⟨s160,⟨h160,
      ((k156 0 (by decide) (by decide)).trans ((k152 0 (by decide) (by decide)).trans ((k148 0 (by decide) (by decide)).trans ((k144 0).trans ((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans ((k132 0 (by decide) (by decide)).trans ((k128 0 (by decide) (by decide)).trans ((k124 0 (by decide) (by decide)).trans ((k120 0 (by decide) (by decide)).trans r0)))))))))),
      ((k156 1 (by decide) (by decide)).trans ((k152 1 (by decide) (by decide)).trans ((k148 1 (by decide) (by decide)).trans ((k144 1).trans ((k140 1 (by decide) (by decide)).trans ((k136 1 (by decide) (by decide)).trans ((k132 1 (by decide) (by decide)).trans ((k128 1 (by decide) (by decide)).trans ((k124 1 (by decide) (by decide)).trans ((k120 1 (by decide) (by decide)).trans r1)))))))))),
      ((k156 2 (by decide) (by decide)).trans ((k152 2 (by decide) (by decide)).trans ((k148 2 (by decide) (by decide)).trans ((k144 2).trans ((k140 2 (by decide) (by decide)).trans ((k136 2 (by decide) (by decide)).trans ((k132 2 (by decide) (by decide)).trans ((k128 2 (by decide) (by decide)).trans ((k124 2 (by decide) (by decide)).trans ((k120 2 (by decide) (by decide)).trans r2)))))))))),
      ((k156 3 (by decide) (by decide)).trans ((k152 3 (by decide) (by decide)).trans ((k148 3 (by decide) (by decide)).trans ((k144 3).trans ((k140 3 (by decide) (by decide)).trans ((k136 3 (by decide) (by decide)).trans ((k132 3 (by decide) (by decide)).trans ((k128 3 (by decide) (by decide)).trans ((k124 3 (by decide) (by decide)).trans ((k120 3 (by decide) (by decide)).trans r3)))))))))),
      v156,
      ((k156 5 (by decide) (by decide)).trans ((k152 5 (by decide) (by decide)).trans ((k148 5 (by decide) (by decide)).trans ((k144 5).trans ((k140 5 (by decide) (by decide)).trans ((k136 5 (by decide) (by decide)).trans ((k132 5 (by decide) (by decide)).trans ((k128 5 (by decide) (by decide)).trans ((k124 5 (by decide) (by decide)).trans ((k120 5 (by decide) (by decide)).trans r5)))))))))),
      ((k156 6 (by decide) (by decide)).trans ((k152 6 (by decide) (by decide)).trans ((k148 6 (by decide) (by decide)).trans ((k144 6).trans ((k140 6 (by decide) (by decide)).trans ((k136 6 (by decide) (by decide)).trans ((k132 6 (by decide) (by decide)).trans ((k128 6 (by decide) (by decide)).trans ((k124 6 (by decide) (by decide)).trans ((k120 6 (by decide) (by decide)).trans r6)))))))))),
      ((k156 7 (by decide) (by decide)).trans ((k152 7 (by decide) (by decide)).trans ((k148 7 (by decide) (by decide)).trans ((k144 7).trans ((k140 7 (by decide) (by decide)).trans ((k136 7 (by decide) (by decide)).trans ((k132 7 (by decide) (by decide)).trans ((k128 7 (by decide) (by decide)).trans ((k124 7 (by decide) (by decide)).trans ((k120 7 (by decide) (by decide)).trans r7)))))))))),
      ((k156 8 (by decide) (by decide)).trans ((k152 8 (by decide) (by decide)).trans ((k148 8 (by decide) (by decide)).trans ((k144 8).trans ((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans ((k132 8 (by decide) (by decide)).trans ((k128 8 (by decide) (by decide)).trans ((k124 8 (by decide) (by decide)).trans ((k120 8 (by decide) (by decide)).trans r8)))))))))),
      ((k156 9 (by decide) (by decide)).trans ((k152 9 (by decide) (by decide)).trans ((k148 9 (by decide) (by decide)).trans ((k144 9).trans ((k140 9 (by decide) (by decide)).trans ((k136 9 (by decide) (by decide)).trans ((k132 9 (by decide) (by decide)).trans ((k128 9 (by decide) (by decide)).trans ((k124 9 (by decide) (by decide)).trans v120))))))))),
      ((k156 10 (by decide) (by decide)).trans ((k152 10 (by decide) (by decide)).trans ((k148 10 (by decide) (by decide)).trans ((k144 10).trans ((k140 10 (by decide) (by decide)).trans ((k136 10 (by decide) (by decide)).trans ((k132 10 (by decide) (by decide)).trans v128))))))),
      ((k156 11 (by decide) (by decide)).trans ((k152 11 (by decide) (by decide)).trans ((k148 11 (by decide) (by decide)).trans ((k144 11).trans ((k140 11 (by decide) (by decide)).trans ((k136 11 (by decide) (by decide)).trans ((k132 11 (by decide) (by decide)).trans ((k128 11 (by decide) (by decide)).trans ((k124 11 (by decide) (by decide)).trans ((k120 11 (by decide) (by decide)).trans r11)))))))))),
      (((k156 12 (by decide) (by decide)).trans ((k152 12 (by decide) (by decide)).trans v148))).trans (by rw [Row.copies,ite_eq_right hz])⟩,
      congrArg (fun b : Arm64.Memory => b.read8) ((m156).trans ((m152).trans ((m148).trans ((m144).trans ((m140).trans ((m136).trans ((m132).trans ((m128).trans ((m124).trans m120))))))))),
      ((w120).join ((w124).join ((w128).join ((w132).join ((w136).join ((w140).join ((w144).join ((w148).join ((w152).join w156)))))))))⟩

end Lantern.ARM64.SrLayout
