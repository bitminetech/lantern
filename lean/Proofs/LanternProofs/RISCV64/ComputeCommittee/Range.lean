import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Guard

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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


theorem divide (h : Base e m a u s 96) (g : Good m a)
    (n : s.reg 5 = addr (len m a)) (ix : s.reg 6 = addr (next m a)) (ct : s.reg 7 = addr (u64At m a.count)) :
    ∃ v t, Base e m a v t 112 ∧ Segment e u s v t [quiet e 96,quiet e 100,quiet e 104,quiet e 108] ∧
      t.reg 5 = addr (len m a) ∧ t.reg 19 = addr (Lantern.Reference.ComputeCommittee.start m a) ∧ t.reg 20 = addr (stop m a) := by
  have nf : len m a < 2^64 := GetRandaoMix.u64At_lt _ _
  have cf := GetRandaoMix.u64At_lt m a.count
  have nz : addr (u64At m a.count) ≠ 0#64 := mt (addrZero cf).mp g.1
  obtain ⟨u100,s100,h100,w96,z96⟩ := writeReg h.toReady (by decide) (by decide) mullo
    (by cases a.preset <;> decide) (decode96 a.preset _ h.board) (lowRetired h.toReady) rfl
    28 (by decide) (addr (product m a)) (by
      change cpuPut (cpuAdvance s 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s.reg 5) (s.reg 6) .Low) = _
      rw [mult_signed_low,n,ix,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt nf,Nat.mod_eq_of_lt g.2.1,Nat.mod_eq_of_lt (show len m a * next m a < 2^64 from g.2.2)];rfl)
    rfl (ds := []) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have cc100 : s100.reg 7 = addr (u64At m a.count) := by rw [z96.other _ (by decide),ct]
  obtain ⟨u104,s104,h104,w100,z100⟩ := writeReg h100 (by decide) (by decide) (quotient 20)
    (by cases a.preset <;> decide) (decode100 a.preset _ h100.board) (divRetired h100 20 (by rw [cc100];exact nz)) rfl
    20 (by decide) (addr (stop m a)) (by
      change cpuPut (cpuAdvance s100 4) 20 (addr ((s100.reg 28).toNat / (s100.reg 7).toNat)) = _
      rw [z96.value,cc100,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (g.2.2),Nat.mod_eq_of_lt cf];rfl)
    rfl (ds := []) (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  obtain ⟨u108,s108,h108,w104,z104⟩ := writeReg h104 (by decide) (by decide) (alu 28 28 5 .SUB) (by cases a.preset <;> decide) (decode104 a.preset _ h104.board)
    (lantern_validator_room.retireSub _ _ h104.agree h104.board 28 28 5) rfl 28 (by decide) (s104.reg 28 - s104.reg 5) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have diff : s108.reg 28 = addr (len m a * u64At m a.index) := by
    rw [z104.value,z100.other _ (by decide),z96.value,z100.other _ (by decide),z96.other _ (by decide),n,difference]
  have cc108 : s108.reg 7 = addr (u64At m a.count) := by rw [z104.other _ (by decide),z100.other _ (by decide),z96.other _ (by decide),ct]
  obtain ⟨u112,s112,h112,w108,z108⟩ := writeReg h108 (by decide) (by decide) (quotient 19)
    (by cases a.preset <;> decide) (decode108 a.preset _ h108.board) (divRetired h108 19 (by rw [cc108];exact nz)) rfl
    19 (by decide) (addr (Lantern.Reference.ComputeCommittee.start m a)) (by
      change cpuPut (cpuAdvance s108 4) 19 (addr ((s108.reg 28).toNat / (s108.reg 7).toNat)) = _
      rw [diff,cc108,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (firstFit g),Nat.mod_eq_of_lt cf];rfl)
    rfl (ds := []) (Event.mk.injEq .. |>.mpr ⟨h108.pc,h108.sp,rfl,rfl⟩)
  have b := (((h.put h100 z96 (by decide)).put h104 z100 (by decide)).put h108 z104 (by decide)).put h112 z108 (by decide)
  refine ⟨_,_,b,(((w96.join w100).join w104).join w108),?_,z108.value,?_⟩
  · rw [z108.other _ (by decide),z104.other _ (by decide),z100.other _ (by decide),z96.other _ (by decide),n]
  · rw [z108.other _ (by decide),z104.other _ (by decide),z100.value]

end Lantern.Proofs.RISCV64.ComputeCommittee
