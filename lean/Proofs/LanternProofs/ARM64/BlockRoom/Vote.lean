import LanternProofs.BlockRoom.Backend
import LanternProofs.ARM64.BlockRoom.Frame

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockVote (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).vote s →
    ∃ t, (if a.room 0 72 1 then (backend e m a).legacy t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksVote a .arm64) := by
  intro s  hs
  let s8 := s
  obtain ⟨h8,arg0,arg1,arg2,mem⟩ := hs
  have vp := he.vote
  have capacity : a.room 0 72 1 ↔ (a.count 0+1)*9 ≤ a.space 0 / 8 := (wordCapacity a 0 9 1).symm
  simp only [capacity]
  obtain ⟨s12,h12,p8,v8,k8,m8⟩ := register ha h8 (by decide) (show (ops e a)[2]! = movZ 3 0x1 from rfl) rfl rfl
    3 (by decide) (addr 1) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  obtain ⟨s16,h16,p12,v12,k12,m12⟩ := readAt ha he h12 (by decide) 4 5 0 (by decide) rfl
    (he.tableWord 0 (by decide) (by decide)) (by rw [((k8 5 (by decide) (by decide)).trans arg2)];exact BitVec.add_zero _) (a.field 0) (he.layout 0 (by decide) (by decide))
  obtain ⟨s20,h20,p16,v16,k16,m16⟩ := register ha h16 (by decide) (show (ops e a)[4]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 0)) (by rw [addRegStep,v12,((k12 0 (by decide) (by decide)).trans ((k8 0 (by decide) (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  obtain ⟨s24,h24,p20,v20,k20,m20⟩ := readAt ha he h20 (by decide) 6 5 8 (by decide) rfl
    (he.tableWord 8 (by decide) (by decide)) (by rw [((k16 5 (by decide) (by decide)).trans ((k12 5 (by decide) (by decide)).trans ((k8 5 (by decide) (by decide)).trans arg2)))];exact addrPlus _ 8) (a.field 8) (he.layout 8 (by decide) (by decide))
  obtain ⟨s28,h28,p24,v24,k24,m24⟩ := register ha h24 (by decide) (show (ops e a)[6]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 8)) (by rw [addRegStep,v20,((k20 0 (by decide) (by decide)).trans ((k16 0 (by decide) (by decide)).trans ((k12 0 (by decide) (by decide)).trans ((k8 0 (by decide) (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  obtain ⟨s32,h32,p28,v28,k28,m28⟩ := readAt ha he h28 (by decide) 6 6 0 (by decide) rfl
    (vp.stop.word he) (by rw [v24];exact BitVec.add_zero _) (a.first 8) (vp.stop.value)
  obtain ⟨s36,h36,p32,v32,k32,m32⟩ := readAt ha he h32 (by decide) 7 4 0 (by decide) rfl
    (vp.start.word he) (by rw [((k28 4 (by decide) (by decide)).trans ((k24 4 (by decide) (by decide)).trans ((k20 4 (by decide) (by decide)).trans v16)))];exact BitVec.add_zero _) (a.first 0) (vp.start.value)
  obtain ⟨s40,h40,p36,v36,k36,m36⟩ := register ha h36 (by decide) (show (ops e a)[9]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 0)) (by rw [subRegStep,((k32 6 (by decide) (by decide)).trans v28),v32,addrMinus (vp.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  obtain ⟨s44,h44,p40,v40,k40,m40⟩ := readAt ha he h40 (by decide) 7 4 8 (by decide) rfl
    (vp.word he) (by rw [((k36 4 (by decide) (by decide)).trans ((k32 4 (by decide) (by decide)).trans ((k28 4 (by decide) (by decide)).trans ((k24 4 (by decide) (by decide)).trans ((k20 4 (by decide) (by decide)).trans v16)))))];exact addrPlus _ 8) (a.count 0) (vp.count)
  obtain ⟨s48,h48,p44,v44,k44,m44⟩ := register ha h44 (by decide) (show (ops e a)[11]! = regOp .ADD (r 7) (r 7) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.count 0+1)) (by rw [addRegStep,v40,((k40 3 (by decide) (by decide)).trans ((k36 3 (by decide) (by decide)).trans ((k32 3 (by decide) (by decide)).trans ((k28 3 (by decide) (by decide)).trans ((k24 3 (by decide) (by decide)).trans ((k20 3 (by decide) (by decide)).trans ((k16 3 (by decide) (by decide)).trans ((k12 3 (by decide) (by decide)).trans v8)))))))),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  obtain ⟨s52,h52,p48,v48,k48,m48⟩ := register ha h48 (by decide) (show (ops e a)[12]! = .bitfield .W64 .UBFM (r 6) (r 6) 3 63 from rfl) rfl rfl
    6 (by decide) (addr (a.space 0 / 8)) (by have hh : e.prog.evalInst (shr 6 6 3) s48 = (put s48 6 (get s48 6 >>> 3)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lsrStep e.prog s48 6 6 3 (by decide);rw [hh,((k44 6 (by decide) (by decide)).trans ((k40 6 (by decide) (by decide)).trans v36)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  obtain ⟨s56,h56,p52,v52,k52,m52⟩ := register ha h52 (by decide) (show (ops e a)[13]! = movZ 4 0x9 from rfl) rfl rfl
    4 (by decide) (addr 9) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  obtain ⟨s60,h60,p56,v56,k56,m56⟩ := register ha h56 (by decide) (show (ops e a)[14]! = .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr from rfl) rfl rfl
    7 (by decide) (addr ((a.count 0+1)*9)) (by rw [product,((k52 7 (by decide) (by decide)).trans ((k48 7 (by decide) (by decide)).trans v44)),v52,addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  let s64 := flags s60 (addr (a.space 0 / 8)) (addr ((a.count 0+1)*9))
  have h64 : Ready e m a 16 s64 := h60.flags _ _
  have p60 := one (t:=s64) ha h60 (by decide) (show (ops e a)[15]! = regOp .SUBS .xzr (r 6) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k56 6 (by decide) (by decide)).trans ((k52 6 (by decide) (by decide)).trans v48)),v56] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  by_cases ok : (a.count 0+1)*9 ≤ a.space 0 / 8
  · simp only [ite_eq_left ok]
    let s68 := s64.advancePC
    have h68 : Ready e m a 17 s68 := h64.inc
    have p64 := one (t:=s68) ha h64 (by decide) (show (ops e a)[16]! = .bCond .CC (860) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s64.pstate = false from (condCC (addr (a.space 0 / 8)) (addr ((a.count 0+1)*9))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need0 he vp)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
    have k64 : ∀ d, get s68 d = get s64 d := fun d => getPc s64 d _
    have m64 : s68.mem = s64.mem := memPC s64 _
    exact ⟨s68,⟨h68,
        ((k64 0).trans ((k56 0 (by decide) (by decide)).trans ((k52 0 (by decide) (by decide)).trans ((k48 0 (by decide) (by decide)).trans ((k44 0 (by decide) (by decide)).trans ((k40 0 (by decide) (by decide)).trans ((k36 0 (by decide) (by decide)).trans ((k32 0 (by decide) (by decide)).trans ((k28 0 (by decide) (by decide)).trans ((k24 0 (by decide) (by decide)).trans ((k20 0 (by decide) (by decide)).trans ((k16 0 (by decide) (by decide)).trans ((k12 0 (by decide) (by decide)).trans ((k8 0 (by decide) (by decide)).trans arg0)))))))))))))),
        ((k64 1).trans ((k56 1 (by decide) (by decide)).trans ((k52 1 (by decide) (by decide)).trans ((k48 1 (by decide) (by decide)).trans ((k44 1 (by decide) (by decide)).trans ((k40 1 (by decide) (by decide)).trans ((k36 1 (by decide) (by decide)).trans ((k32 1 (by decide) (by decide)).trans ((k28 1 (by decide) (by decide)).trans ((k24 1 (by decide) (by decide)).trans ((k20 1 (by decide) (by decide)).trans ((k16 1 (by decide) (by decide)).trans ((k12 1 (by decide) (by decide)).trans ((k8 1 (by decide) (by decide)).trans arg1)))))))))))))),
        ((k64 5).trans ((k56 5 (by decide) (by decide)).trans ((k52 5 (by decide) (by decide)).trans ((k48 5 (by decide) (by decide)).trans ((k44 5 (by decide) (by decide)).trans ((k40 5 (by decide) (by decide)).trans ((k36 5 (by decide) (by decide)).trans ((k32 5 (by decide) (by decide)).trans ((k28 5 (by decide) (by decide)).trans ((k24 5 (by decide) (by decide)).trans ((k20 5 (by decide) (by decide)).trans ((k16 5 (by decide) (by decide)).trans ((k12 5 (by decide) (by decide)).trans ((k8 5 (by decide) (by decide)).trans arg2)))))))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m64.trans (m56.trans (m52.trans (m48.trans (m44.trans (m40.trans (m36.trans (m32.trans (m28.trans (m24.trans (m20.trans (m16.trans (m12.trans m8)))))))))))))).trans mem⟩,
      (p8.join (p12.join (p16.join (p20.join (p24.join (p28.join (p32.join (p36.join (p40.join (p44.join (p48.join (p52.join (p56.join (p60.join p64))))))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s64.setPC (s64.pc+(860))
    have h924 : Ready e m a 231 s924 := h64.hop (860) (j:=231) rfl
    have p64 := one (t:=s924) ha h64 (by decide) (show (ops e a)[16]! = .bCond .CC (860) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s64.pstate = true from (condCC (addr (a.space 0 / 8)) (addr ((a.count 0+1)*9))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need0 he vp)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
    have k64 : ∀ d, get s924 d = get s64 d := fun d => getPc s64 d _
    have m64 : s924.mem = s64.mem := memPC s64 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m64.trans (m56.trans (m52.trans (m48.trans (m44.trans (m40.trans (m36.trans (m32.trans (m28.trans (m24.trans (m20.trans (m16.trans (m12.trans m8)))))))))))))).trans mem⟩,
      (p8.join (p12.join (p16.join (p20.join (p24.join (p28.join (p32.join (p36.join (p40.join (p44.join (p48.join (p52.join (p56.join (p60.join p64))))))))))))))⟩

end Lantern.ARM64.BlockRoom
