import LanternProofs.ARM64.SrLayout.Header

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

theorem blockCleared (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs i}, Cursor m a h pos (z::rs) → a.trees ≠ 0 →
    i = (levels (z.cap a.count)).2 → (backend e m a).bits h pos z i 0 s →
    ∃ t, (backend e m a).turnAt h (z.next a.count pos) t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (clearTest .arm64) := by
  intro s h pos z rs i cur nz eq hs
  let s196 := s
  obtain ⟨h196,r0,r1,r2,r3,r4,r5,r6,r11,r12⟩ := hs
  let s216 := s196.setPC (s196.pc+20)
  have h216 : Ready e m a 54 s216 := h196.hop 20 (j:=54) rfl
  have w196 := one (t:=s216) ha h196 (by decide) (show instrs[49]! = .cbz .W64 false (r 11) 20 from rfl) rfl rfl
    (by rw [cbz,r11,ite_eq_left (show addr 0 = 0 from rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h196.pc,h196.sp,rfl,rfl⟩)
  have m196 : s216.mem = s196.mem := hopMem _ _
  have k196 (b : Nat) : get s216 b = get s196 b := getPc _ _ _
  exact ⟨s216,⟨h216,
    ((k196 0).trans r0),
    ((k196 1).trans r1),
    ((k196 2).trans r2),
    ((k196 3).trans r3),
    ((k196 4).trans r4),
    ((k196 5).trans r5),
    ((k196 6).trans r6)⟩,
    congrArg (fun b : Arm64.Memory => b.read8) m196,
    w196⟩

theorem blockClear (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs i n}, Cursor m a h pos (z::rs) → a.trees ≠ 0 →
    i+(n+1) = (levels (z.cap a.count)).2 → (backend e m a).bits h pos z i (n+1) s →
    ∃ t, (backend e m a).bits h pos z (i+1) n t ∧ Put a ((backend e m a).mem s) ((backend e m a).mem t) (a.base+z.dirty a.count pos+8*i) 0 ∧
      (backend e m a).segment s t (clearTest .arm64 ++ clearWord (a.base+z.dirty a.count pos+8*i) .arm64) := by
  intro s h pos z rs i n cur nz eq hs
  let s196 := s
  obtain ⟨h196,r0,r1,r2,r3,r4,r5,r6,r11,r12⟩ := hs
  have b := levelBounds (z.cap a.count)
  have c := cur.good.cap a.count
  have ne : addr (n+1) ≠ 0 := notZero (by omega) (by omega)
  let s200 := s196.advancePC
  have h200 : Ready e m a 50 s200 := h196.inc
  have w196 := one (t:=s200) ha h196 (by decide) (show instrs[49]! = .cbz .W64 false (r 11) 20 from rfl) rfl rfl
    (by rw [cbz,r11,ite_eq_right ne]) .none (Event.mk.injEq .. |>.mpr ⟨h196.pc,h196.sp,rfl,rfl⟩)
  have m196 : s200.mem = s196.mem := rfl
  have k196 (b : Nat) : get s200 b = get s196 b := rfl
  obtain ⟨s204,h204,w200,k200,put200⟩ := writeAt ha h200 (by decide) 31 12 0 rfl
    (cur.dirtyWord (i:=i) he nz (by omega)) (by rw [((k196 12).trans r12),addrPlus,Nat.add_zero]) 0 (by decide) (rfl)
  obtain ⟨s208,h208,w204,v204,k204,m204⟩ := register ha h204 (by decide) (show instrs[51]! = immOp .ADD 12 12 8 from rfl) rfl rfl
    12 (by decide) (addr (a.base+z.dirty a.count pos+8*(i+1))) (by rw [addImm,((k200 12).trans ((k196 12).trans r12))]; exact congrArg (fun x => (put s204 12 x).advancePC) ((addrPlus (a.base+z.dirty a.count pos+8*i) 8).trans (congrArg addr (by omega))))
    .none (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  obtain ⟨s212,h212,w208,v208,k208,m208⟩ := register ha h208 (by decide) (show instrs[52]! = immOp .SUB 11 11 1 from rfl) rfl rfl
    11 (by decide) (addr n) (by rw [subImm,((k204 11 (by decide) (by decide)).trans ((k200 11).trans ((k196 11).trans r11)))]; exact congrArg (fun x => (put s208 11 x).advancePC) ((addrMinus (show 1 ≤ n+1 by omega)).trans (congrArg addr (by omega))))
    .none (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
  let s196 := s212.setPC (s212.pc+(-16))
  have h196 : Ready e m a 49 s196 := h212.hop (-16) (j:=49) rfl
  have w212 := one (t:=s196) ha h212 (by decide) (show instrs[53]! = .b (-16) from rfl) rfl rfl
    (by rfl) .none (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
  have m212 : s196.mem = s212.mem := hopMem _ _
  have k212 (b : Nat) : get s196 b = get s212 b := getPc _ _ _
  have cleared : Put a s200.mem.read8 s196.mem.read8 (a.base+z.dirty a.count pos+8*i) 0 := by rw [m212,m208,m204];exact put200
  exact ⟨s196,⟨h196,
    ((k212 0).trans ((k208 0 (by decide) (by decide)).trans ((k204 0 (by decide) (by decide)).trans ((k200 0).trans ((k196 0).trans r0))))),
    ((k212 1).trans ((k208 1 (by decide) (by decide)).trans ((k204 1 (by decide) (by decide)).trans ((k200 1).trans ((k196 1).trans r1))))),
    ((k212 2).trans ((k208 2 (by decide) (by decide)).trans ((k204 2 (by decide) (by decide)).trans ((k200 2).trans ((k196 2).trans r2))))),
    ((k212 3).trans ((k208 3 (by decide) (by decide)).trans ((k204 3 (by decide) (by decide)).trans ((k200 3).trans ((k196 3).trans r3))))),
    ((k212 4).trans ((k208 4 (by decide) (by decide)).trans ((k204 4 (by decide) (by decide)).trans ((k200 4).trans ((k196 4).trans r4))))),
    ((k212 5).trans ((k208 5 (by decide) (by decide)).trans ((k204 5 (by decide) (by decide)).trans ((k200 5).trans ((k196 5).trans r5))))),
    ((k212 6).trans ((k208 6 (by decide) (by decide)).trans ((k204 6 (by decide) (by decide)).trans ((k200 6).trans ((k196 6).trans r6))))),
    ((k212 11).trans v208),
    ((k212 12).trans ((k208 12 (by decide) (by decide)).trans v204))⟩,
    cleared,
    ((w196).join ((w200).join ((w204).join ((w208).join w212))))⟩

theorem blockTurn (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → (backend e m a).turnAt h (z.next a.count pos) s →
    ∃ t, (backend e m a).atRows (h+48) (z.next a.count pos) rs t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (turn .arm64) := by
  intro s h pos z rs cur hs
  let s216 := s
  obtain ⟨h216,r0,r1,r2,r3,r4,r5,r6⟩ := hs
  obtain ⟨s220,h220,w216,v216,k216,m216⟩ := register ha h216 (by decide) (show instrs[54]! = immOp .ADD 1 1 48 from rfl) rfl rfl
    1 (by decide) (addr (a.table+h+48)) (by rw [addImm,r1]; exact congrArg (fun x => (put s216 1 x).advancePC) (addrPlus _ 48))
    .none (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  let s224 := flags s220 (addr (a.table+h+48)) (addr (a.table+header a.rows))
  have h224 : Ready e m a 56 s224 := h220.flags (addr (a.table+h+48)) (addr (a.table+header a.rows))
  have w220 := one (t:=s224) ha h220 (by decide) (show instrs[55]! = regOp .SUBS .xzr (r 1) (r 5) from rfl) rfl rfl
    (by rw [cmpStep,v216,((k216 5 (by decide) (by decide)).trans r5)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
  have m220 : s224.mem = s220.mem := rfl
  have k220 (b : Nat) : get s224 b = get s220 b := rfl
  unfold Backend.atRows
  by_cases hz : rs = []
  · simp only [ite_eq_left hz]
    have need : z.next a.count pos = a.need := by have t := cur.next.endEq;rw [hz,finish] at t;exact t
    let s228 := s224.advancePC
    have h228 : Ready e m a 57 s228 := h224.inc
    have w224 := one (t:=s228) ha h224 (by decide) (show instrs[56]! = .bCond .NE (-204) from rfl) rfl rfl
      (by rw [show s224 = flags s220 (addr (a.table+h+48)) (addr (a.table+header a.rows)) from rfl,neStep,ite_eq_left (cur.last.mpr hz)]) .none (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
    have m224 : s228.mem = s224.mem := rfl
    have k224 (b : Nat) : get s228 b = get s224 b := rfl
    exact ⟨s228,⟨h228,
      ((k224 2).trans ((k220 2).trans ((k216 2 (by decide) (by decide)).trans r2))),
      (((k224 4).trans ((k220 4).trans ((k216 4 (by decide) (by decide)).trans r4)))).trans (congrArg addr need)⟩,
      congrArg (fun b : Arm64.Memory => b.read8) ((m224).trans ((m220).trans m216)),
      ((w216).join ((w220).join w224))⟩
  · simp only [ite_eq_right hz]
    let s20 := s224.setPC (s224.pc+(-204))
    have h20 : Ready e m a 5 s20 := h224.hop (-204) (j:=5) rfl
    have w224 := one (t:=s20) ha h224 (by decide) (show instrs[56]! = .bCond .NE (-204) from rfl) rfl rfl
      (by rw [show s224 = flags s220 (addr (a.table+h+48)) (addr (a.table+header a.rows)) from rfl,neStep,ite_eq_right (mt cur.last.mp hz)]) .none (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
    have m224 : s20.mem = s224.mem := hopMem _ _
    have k224 (b : Nat) : get s20 b = get s224 b := getPc _ _ _
    exact ⟨s20,⟨h20,
      ((k224 0).trans ((k220 0).trans ((k216 0 (by decide) (by decide)).trans r0))),
      (((k224 1).trans ((k220 1).trans v216))).trans (congrArg addr (Nat.add_assoc ..)),
      ((k224 2).trans ((k220 2).trans ((k216 2 (by decide) (by decide)).trans r2))),
      ((k224 3).trans ((k220 3).trans ((k216 3 (by decide) (by decide)).trans r3))),
      ((k224 4).trans ((k220 4).trans ((k216 4 (by decide) (by decide)).trans r4))),
      ((k224 5).trans ((k220 5).trans ((k216 5 (by decide) (by decide)).trans r5))),
      ((k224 6).trans ((k220 6).trans ((k216 6 (by decide) (by decide)).trans r6)))⟩,
      congrArg (fun b : Arm64.Memory => b.read8) ((m224).trans ((m220).trans m216)),
      ((w216).join ((w220).join w224))⟩

theorem blockFinal (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).reportAt s →
    ∃ t, (backend e m a).done t ∧ Put a ((backend e m a).mem s) ((backend e m a).mem t) a.size a.need ∧ (backend e m a).segment s t (report a .arm64) := by
  intro s hs
  let s228 := s
  obtain ⟨h228,r2,r4⟩ := hs
  obtain ⟨s232,h232,w228,k228,put228⟩ := writeAt ha h228 (by decide) 4 2 0 rfl
    (he.sizeWord) (by rw [r2,addrPlus,Nat.add_zero]) a.need (Nat.lt_trans (needBounds a).2 (by decide)) (r4)
  exact ⟨s232,h232,
    put228,
    w228⟩

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .arm64 (backend e m a) :=
  ⟨blockInit ha he,
    blockPrepare ha he,
    blockMore ha he,
    blockLast ha he,
    blockPosition ha he,
    blockSkip ha he,
    blockHeader ha he,
    blockClear ha he,
    blockCleared ha he,
    blockTurn ha he,
    blockFinal ha he⟩

end Lantern.ARM64.SrLayout
