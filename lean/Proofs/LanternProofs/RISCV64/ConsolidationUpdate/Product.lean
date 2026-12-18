import LanternProofs.RISCV64.ConsolidationUpdate.More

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

theorem product (hb : (x m a).Bounded) (h : Data e m a 156 u s)
    (ep : s.reg 7 = addr (x m a).advanced) (av : s.reg 16 = addr (x m a).available)
    (hi : s.reg 6 = addr (x m a).more) (gt : (x m a).available < (x m a).amount) :
    ∃ v t, Segment e u s v t [quiet e 156,quiet e 160,quiet e 164,quiet e 168] ∧
      Data e m a (if ¬(x m a).product < 2^64 then 212 else 172) v t ∧
      t.reg 13 = addr (x m a).advanced ∧ t.reg 16 = addr (x m a).available ∧
      t.reg 7 = addr (x m a).product := by
  let s156 := s
  have h156 : Ready e (mode a) 156 u s156 := h.ready
  obtain ⟨u160,s160,h160,w156,z156⟩ := writeReg h156 (by decide) (by decide) (addi 13 7 0) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode156 (mode a) _ h156.board)
    (lantern_store_size.retireAddi _ _ h156.agree h156.board 13 7 0) rfl 13 (by decide) (s156.reg 7) (by change cpuPut (cpuAdvance s156 4) 13 (s156.reg 7 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)

  have low : s160.reg 6 = addr (x m a).more := by rw [z156.other _ (by decide),hi]
  have rt : s160.reg 12 = addr (x m a).rate := by rw [z156.other _ (by decide),h.rate]
  obtain ⟨u164,s164,h164,w160,z160⟩ := writeReg h160 (by decide) (by decide) mullo (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode160 (mode a) _ h160.board)
    (lowRetired h160) rfl 7 (by decide) (addr (x m a).product) (by
      change cpuPut (cpuAdvance s160 4) 7 (mult_to_bits_half (l := 64) .Signed .Signed (s160.reg 6) (s160.reg 12) .Low) = _
      rw [mult_signed_low,low,rt,val (Input.moreLt hb gt),val hb.rate]
      exact congrArg (cpuPut (cpuAdvance s160 4) 7)
        (BitVec.eq_of_toNat_eq (by simp [addr,Input.product])))
    rfl (ds := []) (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  obtain ⟨u168,s168,h168,w164,z164⟩ := writeReg h164 (by decide) (by decide) mulhi (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode164 (mode a) _ h164.board)
    (highRetired h164) rfl 28 (by decide) (addr ((x m a).product / 2^64)) (by
      change cpuPut (cpuAdvance s164 4) 28 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s164.reg 6) (s164.reg 12) .High) = _
      rw [mult_unsigned_high,z160.other 6 (by decide),z160.other 12 (by decide),
        low,rt,val (Input.moreLt hb gt),val hb.rate];rfl)
    rfl (ds := []) (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  obtain ⟨u172,s172,h172,w168,m168,r168⟩ := jump168 h168 (¬(x m a).product < 2^64) (by
    rw [z164.value];exact not_congr (high_zero_iff _ _ (Input.moreLt hb gt) hb.rate))

  exact ⟨_,_,(((w156.join w160).join w164).join w168),(h.carry h172 (by rw [m168,z164.mem,z160.mem,z156.mem]) (((((h.held).put z156 (by unfold Guard;decide)).put z160 (by unfold Guard;decide)).put z164 (by unfold Guard;decide)).same r168) (by rw [r168 15,z164.other 15 (by decide),z160.other 15 (by decide),z156.other 15 (by decide),h.verdict]) (by rw [r168 5,z164.other 5 (by decide),z160.other 5 (by decide),z156.other 5 (by decide),h.loc]) (by rw [r168 11,z164.other 11 (by decide),z160.other 11 (by decide),z156.other 11 (by decide),h.amount]) (by rw [r168 12,z164.other 12 (by decide),z160.other 12 (by decide),z156.other 12 (by decide),h.rate])),
    by rw [r168 13,z164.other 13 (by decide),z160.other 13 (by decide),z156.value,ep],by rw [r168 16,z164.other 16 (by decide),z160.other 16 (by decide),z156.other 16 (by decide),av],
    by rw [r168,z164.other _ (by decide),z160.value]⟩

theorem addAmount (hb : (x m a).Bounded) (h : Data e m a 172 u s)
    (ep : s.reg 13 = addr (x m a).advanced) (av : s.reg 16 = addr (x m a).available)
    (prod : s.reg 7 = addr (x m a).product) (fit : (x m a).product < 2^64) :
    ∃ v t, Segment e u s v t [quiet e 172,quiet e 176] ∧
      Data e m a (if 2^64 ≤ (x m a).enough then 212 else 180) v t ∧
      t.reg 13 = addr (x m a).advanced ∧ t.reg 28 = addr (x m a).enough := by
  let s172 := s
  have h172 : Ready e (mode a) 172 u s172 := h.ready
  obtain ⟨u176,s176,h176,w172,z172⟩ := writeReg h172 (by decide) (by decide) (alu 28 16 7 .ADD) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode172 (mode a) _ h172.board)
    (lantern_validator_room.retireAdd _ _ h172.agree h172.board 28 16 7) rfl 28 (by decide) (s172.reg 16 + s172.reg 7) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  obtain ⟨u180,s180,h180,w176,m176,r176⟩ := jump176 h176 (2^64 ≤ (x m a).enough) (by
    rw [z172.value,z172.other _ (by decide),av,prod];exact carryTest (Input.availableLt hb) fit)

  exact ⟨_,_,w172.join w176,(h.carry h180 (by rw [m176,z172.mem]) (((h.held).put z172 (by unfold Guard;decide)).same r176) (by rw [r176 15,z172.other 15 (by decide),h.verdict]) (by rw [r176 5,z172.other 5 (by decide),h.loc]) (by rw [r176 11,z172.other 11 (by decide),h.amount]) (by rw [r176 12,z172.other 12 (by decide),h.rate])),by rw [r176,z172.other _ (by decide),ep],
    by rw [r176,z172.value,av,prod];exact valAdd _ _⟩

theorem subtract (h : Data e m a 184 u s) (av : s.reg 16 = addr n)
    (le : (x m a).amount ≤ n) :
    ∃ v t, Segment e u s v t [quiet e 184] ∧ Data e m a 188 v t ∧
      t.reg 13 = s.reg 13 ∧ t.reg 16 = addr (n - (x m a).amount) := by
  let s184 := s
  have h184 : Ready e (mode a) 184 u s184 := h.ready
  obtain ⟨u188,s188,h188,w184,z184⟩ := writeReg h184 (by decide) (by decide) (alu 16 16 11 .SUB) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode184 (mode a) _ h184.board)
    (lantern_validator_room.retireSub _ _ h184.agree h184.board 16 16 11) rfl 16 (by decide) (s184.reg 16 - s184.reg 11) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)

  exact ⟨_,_,w184,(h.carry h188 (by rw [z184.mem]) ((h.held).put z184 (by unfold Guard;decide)) (by rw [z184.other 15 (by decide),h.verdict]) (by rw [z184.other 5 (by decide),h.loc]) (by rw [z184.other 11 (by decide),h.amount]) (by rw [z184.other 12 (by decide),h.rate])),z184.other _ (by decide),by rw [z184.value,av,h.amount,addrDiff le]⟩

end Lantern.Proofs.RISCV64.ConsolidationUpdate
