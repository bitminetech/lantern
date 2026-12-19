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

theorem blockBeginScan (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, Pending m a → (backend e m a).pending s →
    ∃ t, (backend e m a).scanning (a.state+a.current) a.sizes.length (a.current-a.prior) t ∧
      (backend e m a).segment s t (Lantern.Reference.SlotsRoom.beginScan a .arm64) := by
  intro s v hs
  let s224 := s
  obtain ⟨h224,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨s228,h228,p224,v224,k224,m224⟩ := register ha h224 (by decide) (show (ops e a)[56]! = regOp .ADD (r 7) (r 0) (r 7) from rfl) rfl rfl
    7 (by decide) (addr (a.state+a.prev)) (by rw [addRegStep,arg0,arg1,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
  obtain ⟨s232,h232,p228,v228,k228,m228⟩ := readAt ha he h228 (by decide) 8 7 0 (by decide) rfl
    (show Grant a false (a.state+a.prev) from v.refWord (i:=0) he (by decide) (by decide)) (by rw [v224];exact BitVec.add_zero _) (a.prior) (v.prior)
  obtain ⟨s236,h236,p232,v232,k232,m232⟩ := readAt ha he h232 (by decide) 1 7 16 (by decide) rfl
    (v.refWord (i:=16) he (by decide) (by decide)) (by rw [((k228 7 (by decide) (by decide)).trans v224)];exact addrPlus _ 16) (a.current) (v.current)
  obtain ⟨s240,h240,p236,v236,k236,m236⟩ := readAt ha he h236 (by decide) 2 7 24 (by decide) rfl
    (v.refWord (i:=24) he (by decide) (by decide)) (by rw [((k232 7 (by decide) (by decide)).trans ((k228 7 (by decide) (by decide)).trans v224))];exact addrPlus _ 24) (a.sizes.length) (v.count)
  obtain ⟨s244,h244,p240,v240,k240,m240⟩ := register ha h240 (by decide) (show (ops e a)[60]! = regOp .SUB (r 9) (r 1) (r 8) from rfl) rfl rfl
    9 (by decide) (addr (a.current-a.prior)) (by rw [subRegStep,((k236 1 (by decide) (by decide)).trans v232),((k236 8 (by decide) (by decide)).trans ((k232 8 (by decide) (by decide)).trans v228)),addrMinus v.ordered] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h240.pc,h240.sp,rfl,rfl⟩)
  obtain ⟨s248,h248,p244,v244,k244,m244⟩ := register ha h244 (by decide) (show (ops e a)[61]! = regOp .ADD (r 1) (r 0) (r 1) from rfl) rfl rfl
    1 (by decide) (addr (a.state+a.current)) (by rw [addRegStep,((k240 0 (by decide) (by decide)).trans ((k236 0 (by decide) (by decide)).trans ((k232 0 (by decide) (by decide)).trans ((k228 0 (by decide) (by decide)).trans ((k224 0 (by decide) (by decide)).trans arg0))))),((k240 1 (by decide) (by decide)).trans ((k236 1 (by decide) (by decide)).trans v232)),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h244.pc,h244.sp,rfl,rfl⟩)
  exact ⟨s248,⟨h248,
      ((k244 4 (by decide) (by decide)).trans ((k240 4 (by decide) (by decide)).trans ((k236 4 (by decide) (by decide)).trans ((k232 4 (by decide) (by decide)).trans ((k228 4 (by decide) (by decide)).trans ((k224 4 (by decide) (by decide)).trans arg3)))))),
      ((k244 6 (by decide) (by decide)).trans ((k240 6 (by decide) (by decide)).trans ((k236 6 (by decide) (by decide)).trans ((k232 6 (by decide) (by decide)).trans ((k228 6 (by decide) (by decide)).trans ((k224 6 (by decide) (by decide)).trans arg2)))))),
      v244,
      ((k244 2 (by decide) (by decide)).trans ((k240 2 (by decide) (by decide)).trans v236)),
      ((k244 9 (by decide) (by decide)).trans v240),
      (congrArg (fun b : Arm64.Memory => b.read8) (m244.trans (m240.trans (m236.trans (m232.trans (m228.trans m224)))))).trans mem⟩,
    (p224.join (p228.join (p232.join (p236.join (p240.join p244)))))⟩

end Lantern.ARM64.SlotsRoom
