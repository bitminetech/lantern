import LanternProofs.ARM64.SrLayout.Position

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

theorem blockSkip (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → a.trees = 0 → (backend e m a).mode h pos z s →
    ∃ t, (backend e m a).turnAt h (z.next a.count pos) t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (selectOut .arm64) := by
  intro s h pos z rs cur nz hs
  let s160 := s
  obtain ⟨h160,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ := hs
  let s216 := s160.setPC (s160.pc+56)
  have h216 : Ready e m a 54 s216 := h160.hop 56 (j:=54) rfl
  have w160 := one (t:=s216) ha h160 (by decide) (show instrs[40]! = .cbz .W64 false (r 3) 56 from rfl) rfl rfl
    (by rw [cbz,r3,Args.dest,ite_eq_left nz,ite_eq_left (show addr 0 = 0 from rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  have m160 : s216.mem = s160.mem := hopMem _ _
  have k160 (b : Nat) : get s216 b = get s160 b := getPc _ _ _
  exact ⟨s216,⟨h216,
    ((k160 0).trans r0),
    ((k160 1).trans r1),
    ((k160 2).trans r2),
    (k160 3).trans (r3.trans (by rw [Args.dest,Args.dest,ite_eq_left nz,ite_eq_left nz])),
    ((k160 4).trans r4),
    ((k160 5).trans r5),
    ((k160 6).trans r6)⟩,
    congrArg (fun b : Arm64.Memory => b.read8) m160,
    w160⟩

theorem blockHeader (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → a.trees ≠ 0 → (backend e m a).mode h pos z s →
    ∃ t, (backend e m a).bits h pos z 0 (levels (z.cap a.count)).2 t ∧
      Fill a ((backend e m a).mem s) ((backend e m a).mem t) (a.base+h) (z.fields a.count pos) ∧
      (backend e m a).segment s t (selectOut .arm64 ++ writeRow a h .arm64) := by
  intro s h pos z rs cur nz hs
  let s160 := s
  obtain ⟨h160,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ := hs
  have small := (needBounds a).2
  obtain ⟨_,p1,p2,p3⟩ := cur.bitsBounds
  have hcap := cur.good.cap a.count
  have hw := cur.good.2.2.1
  have hc : z.copies a.count pos < 2^64 := by
    unfold Row.copies Row.afterBits;split <;> omega
  let s164 := s160.advancePC
  have h164 : Ready e m a 41 s164 := h160.inc
  have w160 := one (t:=s164) ha h160 (by decide) (show instrs[40]! = .cbz .W64 false (r 3) 56 from rfl) rfl rfl
    (by rw [cbz,r3,ite_eq_right (cur.destNe he nz)]) .none (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  have m160 : s164.mem = s160.mem := rfl
  have k160 (b : Nat) : get s164 b = get s160 b := rfl
  obtain ⟨s168,h168,w164,k164,put164⟩ := writeAt ha h164 (by decide) 7 3 0 rfl
    (cur.headerWord (i:=0) he nz (by decide) (by decide)) (by rw [((k160 3).trans r3),destCell h nz]) (z.cap a.count) (by omega) (((k160 7).trans r7))
  obtain ⟨s172,h172,w168,k168,put168⟩ := writeAt ha h168 (by decide) 31 3 8 rfl
    (cur.headerWord (i:=8) he nz (by decide) (by decide)) (by rw [((k164 3).trans ((k160 3).trans r3)),destCell h nz]) 0 (by omega) (rfl)
  obtain ⟨s176,h176,w172,k172,put172⟩ := writeAt ha h172 (by decide) 9 3 16 rfl
    (cur.headerWord (i:=16) he nz (by decide) (by decide)) (by rw [((k168 3).trans ((k164 3).trans ((k160 3).trans r3))),destCell h nz]) pos (by omega) (((k168 9).trans ((k164 9).trans ((k160 9).trans r9))))
  obtain ⟨s180,h180,w176,k176,put176⟩ := writeAt ha h176 (by decide) 10 3 24 rfl
    (cur.headerWord (i:=24) he nz (by decide) (by decide)) (by rw [((k172 3).trans ((k168 3).trans ((k164 3).trans ((k160 3).trans r3)))),destCell h nz]) (z.dirty a.count pos) (by omega) (((k172 10).trans ((k168 10).trans ((k164 10).trans ((k160 10).trans r10)))))
  obtain ⟨s184,h184,w180,k180,put180⟩ := writeAt ha h180 (by decide) 12 3 32 rfl
    (cur.headerWord (i:=32) he nz (by decide) (by decide)) (by rw [((k176 3).trans ((k172 3).trans ((k168 3).trans ((k164 3).trans ((k160 3).trans r3))))),destCell h nz]) (z.copies a.count pos) (by omega) (((k176 12).trans ((k172 12).trans ((k168 12).trans ((k164 12).trans ((k160 12).trans r12))))))
  obtain ⟨s188,h188,w184,k184,put184⟩ := writeAt ha h184 (by decide) 8 3 40 rfl
    (cur.headerWord (i:=40) he nz (by decide) (by decide)) (by rw [((k180 3).trans ((k176 3).trans ((k172 3).trans ((k168 3).trans ((k164 3).trans ((k160 3).trans r3)))))),destCell h nz]) z.width (by omega) (((k180 8).trans ((k176 8).trans ((k172 8).trans ((k168 8).trans ((k164 8).trans ((k160 8).trans r8)))))))
  obtain ⟨s192,h192,w188,v188,k188,m188⟩ := register ha h188 (by decide) (show instrs[47]! = immOp .ADD 3 3 48 from rfl) rfl rfl
    3 (by decide) (addr (a.dest (h+48))) (by rw [addImm,((k184 3).trans ((k180 3).trans ((k176 3).trans ((k172 3).trans ((k168 3).trans ((k164 3).trans ((k160 3).trans r3)))))))]; exact congrArg (fun x => (put s188 3 x).advancePC) ((destCell h nz 48).trans (by rw [Args.dest,ite_eq_right nz,Nat.add_assoc])))
    .none (Event.mk.injEq .. |>.mpr ⟨h188.pc,h188.sp,rfl,rfl⟩)
  obtain ⟨s196,h196,w192,v192,k192,m192⟩ := register ha h192 (by decide) (show instrs[48]! = sumReg 12 6 10 from rfl) rfl rfl
    12 (by decide) (addr (a.base+z.dirty a.count pos+8*0)) (by change e.prog.evalInst (regOp .ADD (r 12) (r 6) (r 10)) _ = _; rw [addRegStep,((k188 6 (by decide) (by decide)).trans ((k184 6).trans ((k180 6).trans ((k176 6).trans ((k172 6).trans ((k168 6).trans ((k164 6).trans ((k160 6).trans r6)))))))),((k188 10 (by decide) (by decide)).trans ((k184 10).trans ((k180 10).trans ((k176 10).trans ((k172 10).trans ((k168 10).trans ((k164 10).trans ((k160 10).trans r10)))))))),he.baseWord nz,addrPlus,Nat.mul_zero,Nat.add_zero])
    .none (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  have filled : Fill a s160.mem.read8 s196.mem.read8 (a.base+h) (z.fields a.count pos) := by
    rw [m192,m188,← m160]
    exact put164.cons (put168.cons (put172.cons (put176.cons (put180.cons (put184.cons (Fill.nil ..))))))
  exact ⟨s196,⟨h196,
    ((k192 0 (by decide) (by decide)).trans ((k188 0 (by decide) (by decide)).trans ((k184 0).trans ((k180 0).trans ((k176 0).trans ((k172 0).trans ((k168 0).trans ((k164 0).trans ((k160 0).trans r0))))))))),
    ((k192 1 (by decide) (by decide)).trans ((k188 1 (by decide) (by decide)).trans ((k184 1).trans ((k180 1).trans ((k176 1).trans ((k172 1).trans ((k168 1).trans ((k164 1).trans ((k160 1).trans r1))))))))),
    ((k192 2 (by decide) (by decide)).trans ((k188 2 (by decide) (by decide)).trans ((k184 2).trans ((k180 2).trans ((k176 2).trans ((k172 2).trans ((k168 2).trans ((k164 2).trans ((k160 2).trans r2))))))))),
    ((k192 3 (by decide) (by decide)).trans v188),
    ((k192 4 (by decide) (by decide)).trans ((k188 4 (by decide) (by decide)).trans ((k184 4).trans ((k180 4).trans ((k176 4).trans ((k172 4).trans ((k168 4).trans ((k164 4).trans ((k160 4).trans r4))))))))),
    ((k192 5 (by decide) (by decide)).trans ((k188 5 (by decide) (by decide)).trans ((k184 5).trans ((k180 5).trans ((k176 5).trans ((k172 5).trans ((k168 5).trans ((k164 5).trans ((k160 5).trans r5))))))))),
    ((k192 6 (by decide) (by decide)).trans ((k188 6 (by decide) (by decide)).trans ((k184 6).trans ((k180 6).trans ((k176 6).trans ((k172 6).trans ((k168 6).trans ((k164 6).trans ((k160 6).trans r6))))))))),
    ((k192 11 (by decide) (by decide)).trans ((k188 11 (by decide) (by decide)).trans ((k184 11).trans ((k180 11).trans ((k176 11).trans ((k172 11).trans ((k168 11).trans ((k164 11).trans ((k160 11).trans r11))))))))),
    v192⟩,
    filled,
    ((w160).join ((w164).join ((w168).join ((w172).join ((w176).join ((w180).join ((w184).join ((w188).join w192))))))))⟩

end Lantern.ARM64.SrLayout
