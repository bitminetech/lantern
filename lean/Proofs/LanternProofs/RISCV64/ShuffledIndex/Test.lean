import LanternProofs.RISCV64.ShuffledIndex.Begin

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


theorem testRounds {x : Nat} (h : Round e m a u s 116 x j) (hj : j ≤ rounds a.preset) :
    ∃ v t, Round e m a v t (if rounds a.preset ≤ j then 276 else 124) x j ∧
      Segment e u s v t [quiet e 116,quiet e 120] := by
  let s116 := s
  have h116 : Ready e a.preset 116 u s116 := h.toReady
  have hr := roundBound a.preset
  obtain ⟨u120,s120,h120,w116,z116⟩ := writeReg h116 (by decide) (by decide) (addi 5 0 (BitVec.ofNat 12 (rounds a.preset))) (by cases a.preset <;> decide) (decode116 a.preset _ h116.board)
    (lantern_store_size.retireAddi _ _ h116.agree h116.board 5 0 (BitVec.ofNat 12 (rounds a.preset))) rfl 5 (by decide) ((addr (rounds a.preset))) (by cases ha0 : a.preset <;> rfl) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  obtain ⟨v,t,h124,w120,mm,rr⟩ := jump120 h120 (rounds a.preset ≤ j) (by
    rw [z116.value,z116.other _ (by decide),h.number,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rounds a.preset < 2^64),Nat.mod_eq_of_lt (by omega : j < 2^64)])
  have same : Same s t := ((show Same s s from fun _ _ => rfl).put z116 (by decide)).regs rr
  exact ⟨_,_,h.carry h124 (mm.trans z116.mem) same.base,w116.join w120⟩

end Lantern.Proofs.RISCV64.ShuffledIndex
