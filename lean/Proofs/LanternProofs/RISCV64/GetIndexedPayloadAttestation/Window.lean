import LanternProofs.PayloadIndexArithmetic
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def windowLog (e : Env) (_a : Args) : List Event := [
    quiet e 40,
    quiet e 44,
    quiet e 48,
    quiet e 52]


theorem runWindow (_ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 40 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.vote))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (a.requested))
    (g15 : s.reg 15 = addr (nowEpoch a))
    (g17 : s.reg 17 = addr (epoch a)) :
    ∃ v t, Ready e a.preset (if ¬rangeOk a then 244 else 56) v t ∧
      Segment e u s v t (windowLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.vote) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (a.requested) ∧
      t.reg 17 = addr (delta a) := by
  let s40 := s
  have h40 : Ready e a.preset 40 u s40 := h
  have k40 : Held e s40 := keep
  have b40 : s40.mem = s.mem := rfl
  obtain ⟨u44,s44,h44,p40,z40⟩ := writeReg h40 (by decide) (by decide) (addi 17 17 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode40 a.preset _ h40.board) (lantern_store_size.retireAddi _ _ h40.agree h40.board 17 17 1) rfl 17 (by decide)
    (s40.reg 17 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have x40 : s44.reg 17 = addr (epoch a+1) := by rw [z40.value,g17];exact plusAddr _ 1 _ rfl
  have m40 := z40.mem
  have k44 := k40.put z40 (by unfold Guard;decide)
  have b44 : s44.mem = s.mem := by rw [m40]
  obtain ⟨u48,s48,h48,p44,z44⟩ := writeReg h44 (by decide) (by decide) (alu 17 17 15 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode44 a.preset _ h44.board) (lantern_validator_room.retireGpr h44.agree h44.board 4 _ 17 _ (exec_RTYPE _ s44 (h44.agree.regs.next _) 15 17 17 .SUB)) rfl 17 (by decide)
    (s44.reg 17 - s44.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have x44 : s48.reg 17 = addr (delta a) := by rw [z44.value,x40,z40.other 15 (by decide),g15,← show addr (epoch a) + 1 = addr (epoch a+1) from plusAddr _ 1 _ rfl,deltaAddr]
  have m44 := z44.mem
  have k48 := k44.put z44 (by unfold Guard;decide)
  have b48 : s48.mem = s.mem := by rw [m44];exact b44
  obtain ⟨u52,s52,h52,p48,z48⟩ := writeReg h48 (by decide) (by decide) (addi 5 0 3)
    (by generalize a.preset = pr; cases pr <;> decide) (decode48 a.preset _ h48.board) (lantern_store_size.retireAddi _ _ h48.agree h48.board 5 0 3) rfl 5 (by decide)
    (s48.reg 0 + (3 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  have x48 : s52.reg 5 = addr (3) := by rw [z48.value,show s48.reg 0 = 0 from rfl];rfl
  have m48 := z48.mem
  have k52 := k48.put z48 (by unfold Guard;decide)
  have b52 : s52.mem = s.mem := by rw [m48];exact b48
  obtain ⟨u56,s56,h56,p52,m52,r52⟩ := jump52 h52 (¬rangeOk a) (by rw [z48.other 17 (by decide),x44,x48,addrVal (deltaLt a),addrVal (by decide : 3 < 2^64)];rw [← Nat.not_lt,deltaOk he])
  have k56 : Held e s56 := fun d hd ne => (r52 _).trans (k52 d hd ne)
  have b56 : s56.mem = s.mem := by rw [m52];exact b52
  exact ⟨_,
    _,
    h56,
    (((p40.join p44).join p48).join p52),
    b56,
    k56,
    (by rw [r52 10, z48.other 10 (by decide), z44.other 10 (by decide), z40.other 10 (by decide), g10]),
    (by rw [r52 11, z48.other 11 (by decide), z44.other 11 (by decide), z40.other 11 (by decide), g11]),
    (by rw [r52 13, z48.other 13 (by decide), z44.other 13 (by decide), z40.other 13 (by decide), g13]),
    (by rw [r52 14, z48.other 14 (by decide), z44.other 14 (by decide), z40.other 14 (by decide), g14]),
    (by rw [r52 17, z48.other 17 (by decide), x44])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
