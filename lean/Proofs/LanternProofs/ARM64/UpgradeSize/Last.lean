import LanternProofs.ARM64.UpgradeSize.Select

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

theorem blockLast (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i pos}, (backend e m a).scan pos i 0 s →
    ∃ t, (backend e m a).publishAt pos t ∧ (backend e m a).segment s t (if a.other = 0 then testB .arm64 else testD .arm64) := by
  intro s i pos hs
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  by_cases hz : a.other = 0
  · simp only [ite_eq_left hz]
    rw [ite_eq_left hz] at cur
    let s236 := s
    have h236 := cur
    let s272 := s236.setPC (s236.pc+(36))
    have h272 : Ready e m a 68 s272 := h236.hop (36) (j:=68) rfl
    have p236 := one (t:=s272) ha h236 (by decide) (show (ops e a)[59]! = .cbz .W64 false (r 6) (36) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [arg3];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
    have k236 : ∀ d, get s272 d = get s236 d := fun d => getPc s236 d _
    have m236 : s272.mem = s236.mem := memPC s236 _
    exact ⟨s272,⟨h272,
        ((k236 2).trans arg0),
        ((k236 4).trans arg1),
        (congrArg (fun b : Arm64.Memory => b.read8) m236).trans mem⟩,
      p236⟩
  · simp only [ite_eq_right hz]
    rw [ite_eq_right hz] at cur
    let s172 := s
    have h172 := cur
    let s272 := s172.setPC (s172.pc+(100))
    have h272 : Ready e m a 68 s272 := h172.hop (100) (j:=68) rfl
    have p172 := one (t:=s272) ha h172 (by decide) (show (ops e a)[43]! = .cbz .W64 false (r 6) (100) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [arg3];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
    have k172 : ∀ d, get s272 d = get s172 d := fun d => getPc s172 d _
    have m172 : s272.mem = s172.mem := memPC s172 _
    exact ⟨s272,⟨h272,
        ((k172 2).trans arg0),
        ((k172 4).trans arg1),
        (congrArg (fun b : Arm64.Memory => b.read8) m172).trans mem⟩,
      p172⟩

end Lantern.ARM64.UpgradeSize
