import LanternProofs.RISCV64.ConsolidationUpdate.Queue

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

open ChurnQueue (Input)
theorem val {d : Nat} (h : d < 2^64) : (addr d).toNat = d := Nat.mod_eq_of_lt h

theorem geEq (y : Input) (h : y.first ≤ y.earliest) :
    y.epoch = y.earliest ∧ y.available = y.left := by
  have z : y.epoch = y.earliest := by unfold Input.epoch;omega
  exact ⟨z,by rw [Input.available,z,ite_eq_right (by omega)]⟩

theorem ltEq (y : Input) (h : ¬y.first ≤ y.earliest) :
    y.epoch = y.first ∧ y.available = y.rate := by
  have z : y.epoch = y.first := by unfold Input.epoch;omega
  exact ⟨z,by rw [Input.available,z,ite_eq_left (by omega)]⟩

def selectLog (e : Env) (y : Input) :=
  [quiet e 108] ++ if y.first ≤ y.earliest then [quiet e 120] else [quiet e 112,quiet e 116]

theorem selectQueue (hb : (x m a).Bounded) (h : Data e m a 108 u s)
    (first : s.reg 13 = addr (x m a).first) (left : s.reg 16 = addr (x m a).left)
    (earliest : s.reg 17 = addr (x m a).earliest) :
    ∃ v t, Segment e u s v t (selectLog e (x m a)) ∧ Data e m a 124 v t ∧
      t.reg 13 = addr (x m a).epoch ∧ t.reg 16 = addr (x m a).available := by
  let s108 := s
  have h108 : Ready e (mode a) 108 u s108 := h.ready
  obtain ⟨u112,s112,h112,w108,m108,r108⟩ := jump108 h108 ((x m a).first ≤ (x m a).earliest) (by
    rw [first,earliest,val hb.first,val hb.earliest])

  have b := h.carry h112 m108 (h.held.same r108) (by rw [r108,h.verdict]) (by rw [r108,h.loc])
    (by rw [r108,h.amount]) (by rw [r108,h.rate])
  unfold selectLog
  by_cases ge : (x m a).first ≤ (x m a).earliest
  · rw [ite_eq_left ge] at b ⊢
    have h120 := b.ready
    let s120 := s112
    obtain ⟨u124,s124,h124,w120,z120⟩ := writeReg h120 (by decide) (by decide) (addi 13 17 0) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode120 (mode a) _ h120.board)
      (lantern_store_size.retireAddi _ _ h120.agree h120.board 13 17 0) rfl 13 (by decide) (s120.reg 17) (by change cpuPut (cpuAdvance s120 4) 13 (s120.reg 17 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
      (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
    obtain ⟨ep,av⟩ := geEq _ ge
    refine ⟨_,_,w108.join w120,(b.carry h124 (by rw [z120.mem]) ((b.held).put z120 (by unfold Guard;decide)) (by rw [z120.other 15 (by decide),b.verdict]) (by rw [z120.other 5 (by decide),b.loc]) (by rw [z120.other 11 (by decide),b.amount]) (by rw [z120.other 12 (by decide),b.rate])),?_,?_⟩
    · rw [ep,z120.value,r108,earliest]
    · rw [av,z120.other _ (by decide),r108,left]
  rw [ite_eq_right ge] at h112 b ⊢
  obtain ⟨u116,s116,h116,w112,z112⟩ := writeReg h112 (by decide) (by decide) (addi 16 12 0) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode112 (mode a) _ h112.board)
    (lantern_store_size.retireAddi _ _ h112.agree h112.board 16 12 0) rfl 16 (by decide) (s112.reg 12) (by change cpuPut (cpuAdvance s112 4) 16 (s112.reg 12 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
  obtain ⟨u120,s120,h120,w116,m116,r116⟩ := jump116 h116 (True) (by
    simp)

  rw [ite_true] at h120
  obtain ⟨ep,av⟩ := ltEq _ ge
  refine ⟨_,_,w108.join (w112.join w116),(b.carry h120 (by rw [m116,z112.mem]) (((b.held).put z112 (by unfold Guard;decide)).same r116) (by rw [r116 15,z112.other 15 (by decide),b.verdict]) (by rw [r116 5,z112.other 5 (by decide),b.loc]) (by rw [r116 11,z112.other 11 (by decide),b.amount]) (by rw [r116 12,z112.other 12 (by decide),b.rate])),?_,?_⟩
  · rw [ep,r116,z112.other _ (by decide),r108,first]
  · rw [av,r116,z112.value,b.rate]

end Lantern.Proofs.RISCV64.ConsolidationUpdate
