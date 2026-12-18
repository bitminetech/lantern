import LanternProofs.RISCV64.ConsolidationUpdate.Arithmetic
import LanternProofs.RISCV64.ConsolidationUpdate.Select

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
theorem addrDiff {d f : Nat} (le : f ≤ d) : addr d - addr f = addr (d-f) := by
  have z : addr (d-f) + addr f = addr d := by rw [addr,addr,← BitVec.ofNat_add,Nat.sub_add_cancel le]
  exact (congrArg (fun y => y - addr f) z.symm).trans (BitVec.add_sub_cancel _ _)

theorem addrZero {d : Nat} (fit : d < 2^64) : addr d = 0#64 ↔ d = 0 := by
  rw [← BitVec.toNat_inj,val fit];rfl



open ChurnQueue (Input)

theorem carryTest {d f : Nat} (hd : d < 2^64) (hf : f < 2^64) :
    (addr d + addr f).toNat < (addr d).toNat ↔ 2^64 ≤ d+f := by
  rw [BitVec.toNat_add,val hd,val hf]
  omega

theorem valAdd (d f : Nat) : addr d + addr f = addr (d+f) := (BitVec.ofNat_add d f).symm

theorem divide (hb : (x m a).Bounded) (h : Data e m a 132 u s)
    (ep : s.reg 13 = addr (x m a).epoch) (av : s.reg 16 = addr (x m a).available)
    (gt : (x m a).available < (x m a).amount) (nz : (x m a).rate ≠ 0) :
    ∃ v t, Segment e u s v t [quiet e 132,quiet e 136,quiet e 140,quiet e 144,quiet e 148,quiet e 152] ∧
      Data e m a (if 2^64 ≤ (x m a).advanced then 212 else 156) v t ∧
      t.reg 7 = addr (x m a).advanced ∧ t.reg 16 = addr (x m a).available ∧
      t.reg 6 = addr (x m a).more := by
  let s132 := s
  have h132 : Ready e (mode a) 132 u s132 := h.ready
  obtain ⟨u136,s136,h136,w132,z132⟩ := writeReg h132 (by decide) (by decide) (alu 6 11 16 .SUB) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode132 (mode a) _ h132.board)
    (lantern_validator_room.retireSub _ _ h132.agree h132.board 6 11 16) rfl 6 (by decide) (s132.reg 11 - s132.reg 16) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  obtain ⟨u140,s140,h140,w136,z136⟩ := writeReg h136 (by decide) (by decide) (addi 6 6 (-1)) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode136 (mode a) _ h136.board)
    (lantern_store_size.retireAddi _ _ h136.agree h136.board 6 6 (-1)) rfl 6 (by decide) (s136.reg 6 + (-1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)

  have lim : s140.reg 12 = addr (x m a).rate := by rw [z136.other 12 (by decide),z132.other 12 (by decide),h.rate]
  have nn : s140.reg 12 ≠ 0#64 := by rw [lim];exact mt (addrZero hb.rate).mp nz
  have diff : s140.reg 6 = addr ((x m a).amount - (x m a).available - 1) := by
    rw [z136.value,z132.value,h.amount,av,addrDiff (Nat.le_of_lt gt)]
    exact (show addr ((x m a).amount - (x m a).available) + (-1#64) =
      addr ((x m a).amount - (x m a).available) - addr 1 by bv_omega).trans (addrDiff (Nat.sub_pos_of_lt gt))
  obtain ⟨u144,s144,h144,w140,z140⟩ := writeReg h140 (by decide) (by decide) quotient (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode140 (mode a) _ h140.board)
    (divRetired h140 nn) rfl 6 (by decide) (addr ((s140.reg 6).toNat / (s140.reg 12).toNat)) rfl
    rfl (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  obtain ⟨u148,s148,h148,w144,z144⟩ := writeReg h144 (by decide) (by decide) (addi 6 6 1) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode144 (mode a) _ h144.board)
    (lantern_store_size.retireAddi _ _ h144.agree h144.board 6 6 1) rfl 6 (by decide) (s144.reg 6 + (1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
  obtain ⟨u152,s152,h152,w148,z148⟩ := writeReg h148 (by decide) (by decide) (alu 7 13 6 .ADD) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode148 (mode a) _ h148.board)
    (lantern_validator_room.retireAdd _ _ h148.agree h148.board 7 13 6) rfl 7 (by decide) (s148.reg 13 + s148.reg 6) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)

  have more : s148.reg 6 = addr (x m a).more := by
    have dlt := Nat.lt_of_le_of_lt (Nat.sub_le ((x m a).amount - (x m a).available) 1)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.amount)
    rw [z144.value,z140.value,diff,lim,val hb.rate,val dlt];exact valAdd _ 1
  have epoch : s148.reg 13 = addr (x m a).epoch := by rw [z144.other 13 (by decide),z140.other 13 (by decide),z136.other 13 (by decide),z132.other 13 (by decide),ep]
  obtain ⟨u156,s156,h156,w152,m152,r152⟩ := jump152 h152 (2^64 ≤ (x m a).advanced) (by
    rw [z148.value,z148.other _ (by decide),more,epoch];exact carryTest (Input.epochLt hb) (Input.moreLt hb gt))

  refine ⟨_,_,(((((w132.join w136).join w140).join w144).join w148).join w152),(h.carry h156 (by rw [m152,z148.mem,z144.mem,z140.mem,z136.mem,z132.mem]) (((((((h.held).put z132 (by unfold Guard;decide)).put z136 (by unfold Guard;decide)).put z140 (by unfold Guard;decide)).put z144 (by unfold Guard;decide)).put z148 (by unfold Guard;decide)).same r152) (by rw [r152 15,z148.other 15 (by decide),z144.other 15 (by decide),z140.other 15 (by decide),z136.other 15 (by decide),z132.other 15 (by decide),h.verdict]) (by rw [r152 5,z148.other 5 (by decide),z144.other 5 (by decide),z140.other 5 (by decide),z136.other 5 (by decide),z132.other 5 (by decide),h.loc]) (by rw [r152 11,z148.other 11 (by decide),z144.other 11 (by decide),z140.other 11 (by decide),z136.other 11 (by decide),z132.other 11 (by decide),h.amount]) (by rw [r152 12,z148.other 12 (by decide),z144.other 12 (by decide),z140.other 12 (by decide),z136.other 12 (by decide),z132.other 12 (by decide),h.rate])),?_,by rw [r152 16,z148.other 16 (by decide),z144.other 16 (by decide),z140.other 16 (by decide),z136.other 16 (by decide),z132.other 16 (by decide),av],?_⟩
  · rw [r152,z148.value,more,epoch];exact valAdd _ _
  · rw [r152,z148.other _ (by decide),more]

end Lantern.Proofs.RISCV64.ConsolidationUpdate
