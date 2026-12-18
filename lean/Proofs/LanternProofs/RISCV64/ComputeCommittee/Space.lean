import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Range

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


def sizeLog (e : Env) (a : Args) :=
  [quiet e 120,quiet e 124,quiet e 128,rwEvent e 132 false a.out 8,quiet e 136]

theorem space (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 120) (ok : Valid m a)
    (first : s.reg 19 = addr (Lantern.Reference.ComputeCommittee.start m a)) (last : s.reg 20 = addr (stop m a)) :
    ∃ v t, Base e m a v t (if a.outBytes < 24+8*width m a then 300 else 140) ∧
      Segment e u s v t (sizeLog e a) ∧ t.reg 19 = addr (Lantern.Reference.ComputeCommittee.start m a) ∧
      t.reg 20 = addr (stop m a) ∧ t.reg 28 = addr (width m a) := by
  let s120 := s
  have h120 : Ready e a.preset 120 u s120 := h.toReady
  obtain ⟨u124,s124,h124,w120,z120⟩ := writeReg h120 (by decide) (by decide) (alu 28 20 19 .SUB) (by cases a.preset <;> decide) (decode120 a.preset _ h120.board)
    (lantern_validator_room.retireSub _ _ h120.agree h120.board 28 20 19) rfl 28 (by decide) (s120.reg 20 - s120.reg 19) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  obtain ⟨u128,s128,h128,w124,z124⟩ := writeReg h124 (by decide) (by decide) (shift 29 28 3 .SLLI) (by cases a.preset <;> decide) (decode124 a.preset _ h124.board)
    (lantern_store_size.retireSll _ _ h124.agree h124.board 29 28 3) rfl 29 (by decide) (s124.reg 28 <<< 3) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
  obtain ⟨u132,s132,h132,w128,z128⟩ := writeReg h128 (by decide) (by decide) (addi 29 29 24) (by cases a.preset <;> decide) (decode128 a.preset _ h128.board)
    (lantern_store_size.retireAddi _ _ h128.agree h128.board 29 29 24) rfl 29 (by decide) (s128.reg 29 + (24#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  have fit : Fits a.out 8 := by
    have := he.outFit
    have := he.outHeader
    unfold Fits at *;omega
  have rd (q) (hq : Within a.out 8 q) : Readable a q := .inr (.inr (.inr (.inr (.inr hq))))
  obtain ⟨u136,s136,h136,w132,z132⟩ := load8 h132 (by decide) (by decide) (by decide)
    30 (by decide) 15 0 (by cases a.preset <;> decide) (decode132 a.preset _ h132.board) a.out fit he.outAlign (fun q z => readRam ha (rd q z))
    (by change s132.reg 15 + 0#64 = _
        rw [BitVec.add_zero,z128.other _ (by decide),z124.other _ (by decide),z120.other _ (by decide)];exact h.out)
  have len : s124.reg 28 = addr (width m a) := by
    rw [z120.value,show s120.reg 19 = _ from first,show s120.reg 20 = _ from last,widthEq]
  have size : (s136.reg 30).toNat = a.outBytes := by
    rw [z132.value,z128.mem,z124.mem,z120.mem,← u64At,h.original.input ha fit rd,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),he.outSize]
  have want : (s136.reg 29).toNat = 24+8*width m a := by
    have := requiredFits he ok
    rw [z132.other _ (by decide),z128.value,z124.value,len,BitVec.toNat_add,BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    omega
  obtain ⟨v,t,ht,w136,mm,rr⟩ := jump136 h136 (a.outBytes < 24+8*width m a) (by rw [size,want])
  refine ⟨_,_,h.carry ht (by rw [mm,z132.mem,z128.mem,z124.mem,z120.mem]) ?_,((((w120.join w124).join w128).join w132).join w136),?_,?_,?_⟩
  · intro d hd
    rcases hd with (rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl <;> rw [rr,z132.other _ (by decide),z128.other _ (by decide),z124.other _ (by decide),z120.other _ (by decide)]
  · rw [rr,z132.other _ (by decide),z128.other _ (by decide),z124.other _ (by decide),z120.other _ (by decide)];exact first
  · rw [rr,z132.other _ (by decide),z128.other _ (by decide),z124.other _ (by decide),z120.other _ (by decide)];exact last
  · rw [rr,z132.other _ (by decide),z128.other _ (by decide),z124.other _ (by decide),len]

end Lantern.Proofs.RISCV64.ComputeCommittee
