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

theorem blockLegacy (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).legacy s →
    ∃ t, (if a.legacy then (backend e m a).registry t else (backend e m a).execution t) ∧ (backend e m a).segment s t (ticksLegacy a .arm64) := by
  intro s  hs
  let s68 := s
  obtain ⟨h68,arg0,arg1,arg2,mem⟩ := hs
  obtain ⟨s72,h72,p68,v68,k68,m68⟩ := register ha h68 (by decide) (show (ops e a)[17]! = movZ 3 0x0 from rfl) rfl rfl
    3 (by decide) (addr 0) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  obtain ⟨s76,h76,p72,v72,k72,m72⟩ := readAt ha he h72 (by decide) 4 5 16 (by decide) rfl
    (he.tableWord 16 (by decide) (by decide)) (by rw [((k68 5 (by decide) (by decide)).trans arg2)];exact addrPlus _ 16) (a.field 16) (he.layout 16 (by decide) (by decide))
  by_cases ok : a.legacy
  · simp only [ite_eq_left ok]
    let s80 := s76.advancePC
    have h80 : Ready e m a 20 s80 := h76.inc
    have p76 := one (t:=s80) ha h76 (by decide) (show (ops e a)[19]! = .cbz .W64 false (r 4) (260) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [v72];exact notZero (Nat.pos_of_ne_zero (fun eq => (zero16 a).mp eq ok)) (show a.field 16 < cap by rw [← he.layout 16 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _))]) .none (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
    have k76 : ∀ d, get s80 d = get s76 d := fun d => getPc s76 d _
    have m76 : s80.mem = s76.mem := memPC s76 _
    exact ⟨s80,⟨h80,
        ((k76 0).trans ((k72 0 (by decide) (by decide)).trans ((k68 0 (by decide) (by decide)).trans arg0))),
        ((k76 1).trans ((k72 1 (by decide) (by decide)).trans ((k68 1 (by decide) (by decide)).trans arg1))),
        ((k76 5).trans ((k72 5 (by decide) (by decide)).trans ((k68 5 (by decide) (by decide)).trans arg2))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m76.trans (m72.trans m68))).trans mem⟩,
      (p68.join (p72.join p76))⟩
  · simp only [ite_eq_right ok]
    have empty : a.extra = 0 := by simp [Args.extra,ok]
    let s336 := s76.setPC (s76.pc+(260))
    have h336 : Ready e m a 84 s336 := h76.hop (260) (j:=84) rfl
    have p76 := one (t:=s336) ha h76 (by decide) (show (ops e a)[19]! = .cbz .W64 false (r 4) (260) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [v72,(zero16 a).mpr ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
    have k76 : ∀ d, get s336 d = get s76 d := fun d => getPc s76 d _
    have m76 : s336.mem = s76.mem := memPC s76 _
    exact ⟨s336,⟨h336,
        ((k76 0).trans ((k72 0 (by decide) (by decide)).trans ((k68 0 (by decide) (by decide)).trans arg0))),
        ((k76 1).trans ((k72 1 (by decide) (by decide)).trans ((k68 1 (by decide) (by decide)).trans arg1))),
        ((k76 5).trans ((k72 5 (by decide) (by decide)).trans ((k68 5 (by decide) (by decide)).trans arg2))),
        ((k76 3).trans (((k72 3 (by decide) (by decide)).trans v68).trans (congrArg addr empty.symm))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m76.trans (m72.trans m68))).trans mem⟩,
      (p68.join (p72.join p76))⟩

end Lantern.ARM64.BlockRoom
