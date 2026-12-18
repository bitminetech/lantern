import LanternProofs.ARM64.SrLayout.Start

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

open Lantern.Proofs.ARM64.lantern_app_store_slot (subsRegStep)

def roundedAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h pos : Nat) (z : Row) (s : State) :=
    Ready e m a 11 s ∧
    get s 0 = addr a.count ∧
    get s 1 = addr (a.table+h) ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.dest h) ∧
    get s 4 = addr pos ∧
    get s 5 = addr (a.table+header a.rows) ∧
    get s 6 = addr a.trees - 24 ∧
    get s 7 = addr (z.leaves a.count)

theorem loadDynamic (ha : admitted e m a) (he : Entry m a)
    (cur : Cursor m a h pos (z::rs)) (hf : z.fixed = 0) (hs : (backend e m a).row h pos s) :
    ∃ t, roundedAt e m a h pos z t ∧ t.mem.read8 = s.mem.read8 ∧
      Prefix e s t (Lantern.Reference.SrLayout.fetch a h .arm64 ++ rounding a h .arm64) := by
  let s20 := s
  obtain ⟨h20,r0,r1,r2,r3,r4,r5,r6⟩ := hs
  obtain ⟨s24,h24,w20,v20,k20,m20⟩ := readAt ha he h20 (by decide) 7 1 16 (by decide) rfl
    (cur.tableWord (i:=16) he (by decide) (by decide)) (by rw [r1,addrPlus]) z.fixed cur.head.2.2.1
  let s28 := s24.advancePC
  have h28 : Ready e m a 7 s28 := h24.inc
  have w24 := one (t:=s28) ha h24 (by decide) (show instrs[6]! = .cbz .W64 true (r 7) 20 from rfl) rfl rfl
    (by rw [cbnz,v20,ite_eq_left (show addr z.fixed = 0 by rw [hf];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have k24 (b : Nat) : get s28 b = get s24 b := rfl
  obtain ⟨s32,h32,w28,v28,k28,m28⟩ := readAt ha he h28 (by decide) 8 1 0 (by decide) rfl
    (cur.tableWord (i:=0) he (by decide) (by decide)) (by rw [((k24 1).trans ((k20 1 (by decide) (by decide)).trans r1)),addrPlus]) z.bias cur.head.1
  obtain ⟨s36,h36,w32,v32,k32,m32⟩ := register ha h32 (by decide) (show instrs[8]! = sumReg 7 0 8 from rfl) rfl rfl
    7 (by decide) (addr a.count + addr z.bias) (by change e.prog.evalInst (regOp .ADD (r 7) (r 0) (r 8)) _ = _; rw [addRegStep,((k28 0 (by decide) (by decide)).trans ((k24 0).trans ((k20 0 (by decide) (by decide)).trans r0))),v28])
    .none (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  obtain ⟨s40,h40,w36,v36,k36,m36⟩ := readAt ha he h36 (by decide) 8 1 8 (by decide) rfl
    (cur.tableWord (i:=8) he (by decide) (by decide)) (by rw [((k32 1 (by decide) (by decide)).trans ((k28 1 (by decide) (by decide)).trans ((k24 1).trans ((k20 1 (by decide) (by decide)).trans r1)))),addrPlus]) z.shift cur.head.2.1
  have shift := cur.good.1
  have shiftVal : (addr z.shift).toNat % 64 = z.shift := by rw [addrNat (by omega),Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s44,h44,w40,v40,k40,m40⟩ := register ha h40 (by decide) (show instrs[10]! = .dataProc2 .W64 .LSRV (r 7) (r 7) (r 8) from rfl) rfl rfl
    7 (by decide) (addr (z.leaves a.count)) (by rw [varStep,v36,((k36 7 (by decide) (by decide)).trans v32),shiftVal,rounded cur.good he hf])
    .none (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  exact ⟨s44,⟨h44,
    ((k40 0 (by decide) (by decide)).trans ((k36 0 (by decide) (by decide)).trans ((k32 0 (by decide) (by decide)).trans ((k28 0 (by decide) (by decide)).trans ((k24 0).trans ((k20 0 (by decide) (by decide)).trans r0)))))),
    ((k40 1 (by decide) (by decide)).trans ((k36 1 (by decide) (by decide)).trans ((k32 1 (by decide) (by decide)).trans ((k28 1 (by decide) (by decide)).trans ((k24 1).trans ((k20 1 (by decide) (by decide)).trans r1)))))),
    ((k40 2 (by decide) (by decide)).trans ((k36 2 (by decide) (by decide)).trans ((k32 2 (by decide) (by decide)).trans ((k28 2 (by decide) (by decide)).trans ((k24 2).trans ((k20 2 (by decide) (by decide)).trans r2)))))),
    ((k40 3 (by decide) (by decide)).trans ((k36 3 (by decide) (by decide)).trans ((k32 3 (by decide) (by decide)).trans ((k28 3 (by decide) (by decide)).trans ((k24 3).trans ((k20 3 (by decide) (by decide)).trans r3)))))),
    ((k40 4 (by decide) (by decide)).trans ((k36 4 (by decide) (by decide)).trans ((k32 4 (by decide) (by decide)).trans ((k28 4 (by decide) (by decide)).trans ((k24 4).trans ((k20 4 (by decide) (by decide)).trans r4)))))),
    ((k40 5 (by decide) (by decide)).trans ((k36 5 (by decide) (by decide)).trans ((k32 5 (by decide) (by decide)).trans ((k28 5 (by decide) (by decide)).trans ((k24 5).trans ((k20 5 (by decide) (by decide)).trans r5)))))),
    ((k40 6 (by decide) (by decide)).trans ((k36 6 (by decide) (by decide)).trans ((k32 6 (by decide) (by decide)).trans ((k28 6 (by decide) (by decide)).trans ((k24 6).trans ((k20 6 (by decide) (by decide)).trans r6)))))),
    v40⟩,
    congrArg (fun b : Arm64.Memory => b.read8) ((m40).trans ((m36).trans ((m32).trans ((m28).trans m20)))),
    ((w20).join ((w24).join ((w28).join ((w32).join ((w36).join w40)))))⟩

theorem loadFixed (ha : admitted e m a) (he : Entry m a)
    (cur : Cursor m a h pos (z::rs)) (hf : z.fixed ≠ 0) (hs : (backend e m a).row h pos s) :
    ∃ t, roundedAt e m a h pos z t ∧ t.mem.read8 = s.mem.read8 ∧
      Prefix e s t (Lantern.Reference.SrLayout.fetch a h .arm64) := by
  let s20 := s
  obtain ⟨h20,r0,r1,r2,r3,r4,r5,r6⟩ := hs
  obtain ⟨s24,h24,w20,v20,k20,m20⟩ := readAt ha he h20 (by decide) 7 1 16 (by decide) rfl
    (cur.tableWord (i:=16) he (by decide) (by decide)) (by rw [r1,addrPlus]) z.fixed cur.head.2.2.1
  have hn : addr z.fixed ≠ 0 := notZero (by omega) (Nat.lt_of_le_of_lt cur.good.2.1 (by decide))
  let s44 := s24.setPC (s24.pc+20)
  have h44 : Ready e m a 11 s44 := h24.hop 20 (j:=11) rfl
  have w24 := one (t:=s44) ha h24 (by decide) (show instrs[6]! = .cbz .W64 true (r 7) 20 from rfl) rfl rfl
    (by rw [cbnz,v20,ite_eq_right hn]) .none (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have k24 (b : Nat) : get s44 b = get s24 b := rfl
  exact ⟨s44,⟨h44,
    ((k24 0).trans ((k20 0 (by decide) (by decide)).trans r0)),
    ((k24 1).trans ((k20 1 (by decide) (by decide)).trans r1)),
    ((k24 2).trans ((k20 2 (by decide) (by decide)).trans r2)),
    ((k24 3).trans ((k20 3 (by decide) (by decide)).trans r3)),
    ((k24 4).trans ((k20 4 (by decide) (by decide)).trans r4)),
    ((k24 5).trans ((k20 5 (by decide) (by decide)).trans r5)),
    ((k24 6).trans ((k20 6 (by decide) (by decide)).trans r6)),
    v20.trans (fixedLeaves _ hf)⟩,
    congrArg (fun b : Arm64.Memory => b.read8) m20,
    ((w20).join w24)⟩

theorem clip (ha : admitted e m a) (he : Entry m a)
    (cur : Cursor m a h pos (z::rs)) (hs : roundedAt e m a h pos z s) :
    ∃ t, (backend e m a).level h pos z (z.cap a.count) 0 0 t ∧ t.mem.read8 = s.mem.read8 ∧
      Prefix e s t (clipping a h z .arm64) := by
  let s44 := s
  obtain ⟨h44,r0,r1,r2,r3,r4,r5,r6,r7⟩ := hs
  obtain ⟨s48,h48,w44,v44,k44,m44⟩ := readAt ha he h44 (by decide) 8 1 32 (by decide) rfl
    (cur.tableWord (i:=32) he (by decide) (by decide)) (by rw [r1,addrPlus]) z.prior cur.head.2.2.2.2.1
  let s52 := flags (put s48 7 (addr (z.leaves a.count) - addr z.prior)) (addr (z.leaves a.count)) (addr z.prior)
  have h52 : Ready e m a 13 s52 := h48.subs (addr (z.leaves a.count)) (addr z.prior)
  have w48 := one (t:=s52) ha h48 (by decide) (show instrs[12]! = regOp .SUBS (r 7) (r 7) (r 8) from rfl) rfl rfl
    (by rw [subsRegStep,((k44 7 (by decide) (by decide)).trans r7),v44] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  have k48 (b : Nat) (ne : BitVec.ofNat 5 b ≠ BitVec.ofNat 5 7) : get s52 b = get s48 b := getPutOther _ _ _ _ ne
  obtain ⟨s56,h56,w52,v52,k52,m52⟩ := register ha h52 (by decide) (show instrs[13]! = sel1 from rfl) rfl rfl
    7 (by decide) (addr (z.leaves a.count-z.prior)) (by exact (firstSelect e.prog s48 (addr (z.leaves a.count)) (addr z.prior)).trans (congrArg (fun v => (put s52 7 v).advancePC) (clipFirst cur.good he)))
    .none (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  obtain ⟨s60,h60,w56,v56,k56,m56⟩ := readAt ha he h56 (by decide) 8 1 40 (by decide) rfl
    (cur.tableWord (i:=40) he (by decide) (by decide)) (by rw [((k52 1 (by decide) (by decide)).trans ((k48 1 (by decide)).trans ((k44 1 (by decide) (by decide)).trans r1))),addrPlus]) z.limit cur.head.2.2.2.2.2
  let s64 := flags s60 (addr (z.leaves a.count-z.prior)) (addr z.limit)
  have h64 : Ready e m a 16 s64 := h60.flags (addr (z.leaves a.count-z.prior)) (addr z.limit)
  have w60 := one (t:=s64) ha h60 (by decide) (show instrs[15]! = regOp .SUBS .xzr (r 7) (r 8) from rfl) rfl rfl
    (by rw [cmpStep,((k56 7 (by decide) (by decide)).trans v52),v56] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have k60 (b : Nat) : get s64 b = get s60 b := rfl
  obtain ⟨s68,h68,w64,v64,k64,m64⟩ := register ha h64 (by decide) (show instrs[16]! = sel2 from rfl) rfl rfl
    7 (by decide) (addr (z.cap a.count)) (by exact (secondSelect e.prog s60 (addr (z.leaves a.count-z.prior)) (addr z.limit) ((k56 7 (by decide) (by decide)).trans v52) v56).trans (congrArg (fun v => (put s64 7 v).advancePC) (clipLast cur.good he)))
    .none (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  obtain ⟨s72,h72,w68,v68,k68,m68⟩ := readAt ha he h68 (by decide) 8 1 24 (by decide) rfl
    (cur.tableWord (i:=24) he (by decide) (by decide)) (by rw [((k64 1 (by decide) (by decide)).trans ((k60 1).trans ((k56 1 (by decide) (by decide)).trans ((k52 1 (by decide) (by decide)).trans ((k48 1 (by decide)).trans ((k44 1 (by decide) (by decide)).trans r1)))))),addrPlus]) z.width cur.head.2.2.2.1
  obtain ⟨s76,h76,w72,v72,k72,m72⟩ := register ha h72 (by decide) (show instrs[18]! = copyReg 9 7 from rfl) rfl rfl
    9 (by decide) (addr (z.cap a.count)) (by rw [copyStep,((k68 7 (by decide) (by decide)).trans v64)])
    .none (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  obtain ⟨s80,h80,w76,v76,k76,m76⟩ := register ha h76 (by decide) (show instrs[19]! = movZ 10 0 from rfl) rfl rfl
    10 (by decide) (addr 0) (by exact movZStep ..)
    .none (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  obtain ⟨s84,h84,w80,v80,k80,m80⟩ := register ha h80 (by decide) (show instrs[20]! = movZ 11 0 from rfl) rfl rfl
    11 (by decide) (addr 0) (by exact movZStep ..)
    .none (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  exact ⟨s84,⟨h84,
    ((k80 0 (by decide) (by decide)).trans ((k76 0 (by decide) (by decide)).trans ((k72 0 (by decide) (by decide)).trans ((k68 0 (by decide) (by decide)).trans ((k64 0 (by decide) (by decide)).trans ((k60 0).trans ((k56 0 (by decide) (by decide)).trans ((k52 0 (by decide) (by decide)).trans ((k48 0 (by decide)).trans ((k44 0 (by decide) (by decide)).trans r0)))))))))),
    ((k80 1 (by decide) (by decide)).trans ((k76 1 (by decide) (by decide)).trans ((k72 1 (by decide) (by decide)).trans ((k68 1 (by decide) (by decide)).trans ((k64 1 (by decide) (by decide)).trans ((k60 1).trans ((k56 1 (by decide) (by decide)).trans ((k52 1 (by decide) (by decide)).trans ((k48 1 (by decide)).trans ((k44 1 (by decide) (by decide)).trans r1)))))))))),
    ((k80 2 (by decide) (by decide)).trans ((k76 2 (by decide) (by decide)).trans ((k72 2 (by decide) (by decide)).trans ((k68 2 (by decide) (by decide)).trans ((k64 2 (by decide) (by decide)).trans ((k60 2).trans ((k56 2 (by decide) (by decide)).trans ((k52 2 (by decide) (by decide)).trans ((k48 2 (by decide)).trans ((k44 2 (by decide) (by decide)).trans r2)))))))))),
    ((k80 3 (by decide) (by decide)).trans ((k76 3 (by decide) (by decide)).trans ((k72 3 (by decide) (by decide)).trans ((k68 3 (by decide) (by decide)).trans ((k64 3 (by decide) (by decide)).trans ((k60 3).trans ((k56 3 (by decide) (by decide)).trans ((k52 3 (by decide) (by decide)).trans ((k48 3 (by decide)).trans ((k44 3 (by decide) (by decide)).trans r3)))))))))),
    ((k80 4 (by decide) (by decide)).trans ((k76 4 (by decide) (by decide)).trans ((k72 4 (by decide) (by decide)).trans ((k68 4 (by decide) (by decide)).trans ((k64 4 (by decide) (by decide)).trans ((k60 4).trans ((k56 4 (by decide) (by decide)).trans ((k52 4 (by decide) (by decide)).trans ((k48 4 (by decide)).trans ((k44 4 (by decide) (by decide)).trans r4)))))))))),
    ((k80 5 (by decide) (by decide)).trans ((k76 5 (by decide) (by decide)).trans ((k72 5 (by decide) (by decide)).trans ((k68 5 (by decide) (by decide)).trans ((k64 5 (by decide) (by decide)).trans ((k60 5).trans ((k56 5 (by decide) (by decide)).trans ((k52 5 (by decide) (by decide)).trans ((k48 5 (by decide)).trans ((k44 5 (by decide) (by decide)).trans r5)))))))))),
    ((k80 6 (by decide) (by decide)).trans ((k76 6 (by decide) (by decide)).trans ((k72 6 (by decide) (by decide)).trans ((k68 6 (by decide) (by decide)).trans ((k64 6 (by decide) (by decide)).trans ((k60 6).trans ((k56 6 (by decide) (by decide)).trans ((k52 6 (by decide) (by decide)).trans ((k48 6 (by decide)).trans ((k44 6 (by decide) (by decide)).trans r6)))))))))),
    ((k80 7 (by decide) (by decide)).trans ((k76 7 (by decide) (by decide)).trans ((k72 7 (by decide) (by decide)).trans ((k68 7 (by decide) (by decide)).trans v64)))),
    ((k80 8 (by decide) (by decide)).trans ((k76 8 (by decide) (by decide)).trans ((k72 8 (by decide) (by decide)).trans v68))),
    ((k80 9 (by decide) (by decide)).trans ((k76 9 (by decide) (by decide)).trans v72)),
    ((k80 10 (by decide) (by decide)).trans v76),
    v80⟩,
    congrArg (fun b : Arm64.Memory => b.read8) ((m80).trans ((m76).trans ((m72).trans ((m68).trans ((m64).trans ((m56).trans ((m52).trans m44))))))),
    ((w44).join ((w48).join ((w52).join ((w56).join ((w60).join ((w64).join ((w68).join ((w72).join ((w76).join w80)))))))))⟩

theorem blockPrepare (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → (backend e m a).row h pos s →
    ∃ t, (backend e m a).level h pos z (z.cap a.count) 0 0 t ∧ (backend e m a).mem t = (backend e m a).mem s ∧
      (backend e m a).segment s t (prepare a h z .arm64) := by
  intro s h pos z rs cur hs
  rw [prepare]
  by_cases hf : z.fixed = 0
  · rw [ite_eq_left hf]
    obtain ⟨u,hu,mu,wu⟩ := loadDynamic ha he cur hf hs
    obtain ⟨t,ht,mt,wt⟩ := clip ha he cur hu
    exact ⟨t,ht,mt.trans mu,wu.join wt⟩
  · rw [ite_eq_right hf,List.append_nil]
    obtain ⟨u,hu,mu,wu⟩ := loadFixed ha he cur hf hs
    obtain ⟨t,ht,mt,wt⟩ := clip ha he cur hu
    exact ⟨t,ht,mt.trans mu,wu.join wt⟩

end Lantern.ARM64.SrLayout
