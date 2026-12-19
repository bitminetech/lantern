import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Frame

namespace Lantern.ARM64.SlotsRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SlotsRoom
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

theorem blockRegistry (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, Cursor m a h [] → (backend e m a).atTrailer h s →
    ∃ t, (backend e m a).scratchAt h t ∧ (backend e m a).segment s t (registryLoad a h .arm64) := by
  intro s h cur hs
  let s164 := s
  obtain ⟨h164,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨s168,h168,p164,v164,k164,m164⟩ := readAt ha he h164 (by decide) 7 5 8 (by decide) rfl
    (cur.endWord he (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 8) (a.reg) (cur.trailer.reg)
  obtain ⟨s172,h172,p168,v168,k168,m168⟩ := register ha h168 (by decide) (show (ops e a)[42]! = regOp .ADD (r 7) (r 0) (r 7) from rfl) rfl rfl
    7 (by decide) (addr (a.state+a.reg)) (by rw [addRegStep,((k164 0 (by decide) (by decide)).trans arg0),v164,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  obtain ⟨s176,h176,p172,v172,k172,m172⟩ := readAt ha he h172 (by decide) 7 7 0 (by decide) rfl
    (he.regWord) (by rw [v168];exact BitVec.add_zero _) (a.validators) (he.countEq)
  obtain ⟨s180,h180,p176,v176,k176,m176⟩ := readAt ha he h176 (by decide) 8 5 16 (by decide) rfl
    (cur.endWord he (by decide) (by decide)) (by rw [((k172 5 (by decide) (by decide)).trans ((k168 5 (by decide) (by decide)).trans ((k164 5 (by decide) (by decide)).trans arg2)))];exact addrPlus _ 16) (rate a.preset a.fork) (cur.trailer.rateEq)
  obtain ⟨s184,h184,p180,v180,k180,m180⟩ := register ha h180 (by decide) (show (ops e a)[45]! = .dataProc3 .W64 .MADD (r 8) (r 8) (r 6) .xzr from rfl) rfl rfl
    8 (by decide) (addr (rate a.preset a.fork*a.epochs)) (by rw [product,v176,((k176 6 (by decide) (by decide)).trans ((k172 6 (by decide) (by decide)).trans ((k168 6 (by decide) (by decide)).trans ((k164 6 (by decide) (by decide)).trans arg4)))),addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  obtain ⟨s188,h188,p184,v184,k184,m184⟩ := register ha h184 (by decide) (show (ops e a)[46]! = regOp .ADD (r 8) (r 8) (r 7) from rfl) rfl rfl
    8 (by decide) (addr (a.projected)) (by rw [addRegStep,v180,((k180 7 (by decide) (by decide)).trans ((k176 7 (by decide) (by decide)).trans v172)),addrPlus,Nat.add_comm (rate a.preset a.fork * a.epochs) a.validators] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  exact ⟨s188,⟨h188,
      ((k184 0 (by decide) (by decide)).trans ((k180 0 (by decide) (by decide)).trans ((k176 0 (by decide) (by decide)).trans ((k172 0 (by decide) (by decide)).trans ((k168 0 (by decide) (by decide)).trans ((k164 0 (by decide) (by decide)).trans arg0)))))),
      ((k184 4 (by decide) (by decide)).trans ((k180 4 (by decide) (by decide)).trans ((k176 4 (by decide) (by decide)).trans ((k172 4 (by decide) (by decide)).trans ((k168 4 (by decide) (by decide)).trans ((k164 4 (by decide) (by decide)).trans arg1)))))),
      ((k184 5 (by decide) (by decide)).trans ((k180 5 (by decide) (by decide)).trans ((k176 5 (by decide) (by decide)).trans ((k172 5 (by decide) (by decide)).trans ((k168 5 (by decide) (by decide)).trans ((k164 5 (by decide) (by decide)).trans arg2)))))),
      ((k184 9 (by decide) (by decide)).trans ((k180 9 (by decide) (by decide)).trans ((k176 9 (by decide) (by decide)).trans ((k172 9 (by decide) (by decide)).trans ((k168 9 (by decide) (by decide)).trans ((k164 9 (by decide) (by decide)).trans arg3)))))),
      ((k184 6 (by decide) (by decide)).trans ((k180 6 (by decide) (by decide)).trans ((k176 6 (by decide) (by decide)).trans ((k172 6 (by decide) (by decide)).trans ((k168 6 (by decide) (by decide)).trans ((k164 6 (by decide) (by decide)).trans arg4)))))),
      v184,
      (congrArg (fun b : Arm64.Memory => b.read8) (m184.trans (m180.trans (m176.trans (m172.trans (m168.trans m164)))))).trans mem⟩,
    (p164.join (p168.join (p172.join (p176.join (p180.join p184)))))⟩

end Lantern.ARM64.SlotsRoom
