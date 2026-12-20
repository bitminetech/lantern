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

theorem blockCurStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .phase0 → (backend e m a).curStart s →
    ∃ t, (backend e m a).newTest (a.state+a.first 32) a.current.length (a.extent-a.first 32) t ∧ (backend e m a).segment s t (ticksCurStart a .arm64) := by
  intro s hp hs
  let s856 := s
  obtain ⟨h856,arg0,arg1,arg2,mem⟩ := hs
  have vr := he.registry (phaseLegacy a hp)
  have vn := vr.current hp
  obtain ⟨s860,h860,p856,v856,k856,m856⟩ := readAt ha he h856 (by decide) 4 5 32 (by decide) rfl
    (he.tableWord 32 (by decide) (by decide)) (by rw [arg1];exact addrPlus _ 32) (a.field 32) (he.layout 32 (by decide) (by decide))
  obtain ⟨s864,h864,p860,v860,k860,m860⟩ := register ha h860 (by decide) (show (ops e a)[215]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 32)) (by rw [addRegStep,v856,((k856 0 (by decide) (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h860.pc,h860.sp,rfl,rfl⟩)
  obtain ⟨s868,h868,p864,v864,k864,m864⟩ := readAt ha he h864 (by decide) 6 0 0 (by decide) rfl
    (he.sizeWord) (by rw [((k860 0 (by decide) (by decide)).trans ((k856 0 (by decide) (by decide)).trans arg0))];exact BitVec.add_zero _) (a.extent) (he.stateSize)
  obtain ⟨s872,h872,p868,v868,k868,m868⟩ := readAt ha he h868 (by decide) 7 4 0 (by decide) rfl
    (vn.start.word he) (by rw [((k864 4 (by decide) (by decide)).trans v860)];exact BitVec.add_zero _) (a.first 32) (vn.start.value)
  obtain ⟨s876,h876,p872,v872,k872,m872⟩ := register ha h872 (by decide) (show (ops e a)[218]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.extent-a.first 32)) (by rw [subRegStep,((k868 6 (by decide) (by decide)).trans v864),v868,addrMinus (Nat.le_trans (Nat.le_add_right _ _) vn.live)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h872.pc,h872.sp,rfl,rfl⟩)
  obtain ⟨s880,h880,p876,v876,k876,m876⟩ := readAt ha he h876 (by decide) 8 4 8 (by decide) rfl
    (vn.word he) (by rw [((k872 4 (by decide) (by decide)).trans ((k868 4 (by decide) (by decide)).trans ((k864 4 (by decide) (by decide)).trans v860)))];exact addrPlus _ 8) (a.current.length) (vn.count)
  obtain ⟨s884,h884,p880,v880,k880,m880⟩ := register ha h880 (by decide) (show (ops e a)[220]! = regOp .ADD (r 7) (r 7) (r 0) from rfl) rfl rfl
    7 (by decide) (addr (a.state+a.first 32)) (by rw [addRegStep,((k876 7 (by decide) (by decide)).trans ((k872 7 (by decide) (by decide)).trans v868)),((k876 0 (by decide) (by decide)).trans ((k872 0 (by decide) (by decide)).trans ((k868 0 (by decide) (by decide)).trans ((k864 0 (by decide) (by decide)).trans ((k860 0 (by decide) (by decide)).trans ((k856 0 (by decide) (by decide)).trans arg0)))))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h880.pc,h880.sp,rfl,rfl⟩)
  exact ⟨s884,⟨h884,
      ((k880 3 (by decide) (by decide)).trans ((k876 3 (by decide) (by decide)).trans ((k872 3 (by decide) (by decide)).trans ((k868 3 (by decide) (by decide)).trans ((k864 3 (by decide) (by decide)).trans ((k860 3 (by decide) (by decide)).trans ((k856 3 (by decide) (by decide)).trans arg2))))))),
      v880,
      ((k880 8 (by decide) (by decide)).trans v876),
      ((k880 6 (by decide) (by decide)).trans ((k876 6 (by decide) (by decide)).trans v872)),
      (congrArg (fun b : Arm64.Memory => b.read8) (m880.trans (m876.trans (m872.trans (m868.trans (m864.trans (m860.trans m856))))))).trans mem⟩,
    (p856.join (p860.join (p864.join (p868.join (p872.join (p876.join p880))))))⟩

end Lantern.ARM64.BlockRoom
