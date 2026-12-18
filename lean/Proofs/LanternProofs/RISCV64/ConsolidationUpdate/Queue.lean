import LanternProofs.RISCV64.ConsolidationUpdate.Offset

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

theorem Data.carry (h : Data e m a i u s) (rd : Ready e (mode a) j v t) (mm : t.mem = s.mem)
    (held : Held e t) (vd : t.reg 15 = addr a.verdict) (loc : t.reg 5 = addr (queue .consolidation a))
    (amt : t.reg 11 = addr (x m a).amount) (lim : t.reg 12 = addr (x m a).rate) : Data e m a j v t :=
  ⟨⟨h.toBase.carry rd mm held,vd⟩,loc,amt,lim⟩

def queueLog (e : Env) (a : Args) :=
  [rwEvent e 100 false (queue .consolidation a) 8,rwEvent e 104 false (queue .consolidation a+8) 8]

theorem readQueue (ha : admitted e m a) (he : Entry .consolidation m a) (h : Data e m a 100 u s)
    (ep : s.reg 13 = addr (x m a).first) :
    ∃ v t, Segment e u s v t (queueLog e a) ∧ Data e m a 108 v t ∧
      t.reg 13 = addr (x m a).first ∧ t.reg 16 = addr (x m a).left ∧ t.reg 17 = addr (x m a).earliest := by
  have fit := queueFit he
  have al := queueAlign he
  unfold Fits at fit
  have f : Fits (queue .consolidation a) 8 := by unfold Fits;omega
  have g : Fits (queue .consolidation a+8) 8 := by unfold Fits;omega
  have left (q) (z : Within (queue .consolidation a) 8 q) : readable a q :=
    .inl (queueIn he (by unfold Within at *;omega))
  have right (q) (z : Within (queue .consolidation a+8) 8 q) : readable a q :=
    .inl (queueIn he (by unfold Within at *;omega))
  let s100 := s
  have h100 : Ready e (mode a) 100 u s100 := h.ready
  obtain ⟨u104,s104,h104,w100,z100⟩ := load8 h100 (by decide) (by decide) (by decide)
    16 (by decide) 5 0 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode100 (mode a) _ h100.board) (queue .consolidation a) f al
    (fun _ z => readRam ha (left _ z)) (by rw [h.loc];exact BitVec.add_zero _)
  obtain ⟨u108,s108,h108,w104,z104⟩ := load8 h104 (by decide) (by decide) (by decide)
    17 (by decide) 5 8 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode104 (mode a) _ h104.board) (queue .consolidation a+8) g (by omega)
    (fun _ z => readRam ha (right _ z)) (by rw [z100.other _ (by decide),h.loc];exact (BitVec.ofNat_add _ _).symm)

  refine ⟨_,_,w100.join w104,(h.carry h108 (by rw [z104.mem,z100.mem]) (((h.held).put z100 (by unfold Guard;decide)).put z104 (by unfold Guard;decide)) (by rw [z104.other 15 (by decide),z100.other 15 (by decide),h.verdict]) (by rw [z104.other 5 (by decide),z100.other 5 (by decide),h.loc]) (by rw [z104.other 11 (by decide),z100.other 11 (by decide),h.amount]) (by rw [z104.other 12 (by decide),z100.other 12 (by decide),h.rate])),?_,?_,?_⟩
  · rw [z104.other 13 (by decide),z100.other 13 (by decide),ep]
  · rw [z104.other _ (by decide),z100.value,value (h.original.input ha f left)];rfl
  · rw [z104.value,z100.mem,value (h.original.input ha g right)];rfl

end Lantern.Proofs.RISCV64.ConsolidationUpdate
