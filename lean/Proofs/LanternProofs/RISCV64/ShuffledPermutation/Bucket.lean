import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Pivot

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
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


theorem bucketCheck (h : Round e m a u s 256 n j) (bound : n ≤ 2^40)
    (hk : k ≤ buckets n) (bc : s.reg 26 = addr k) :
    ∃ v t, Round e m a v t (if k < buckets n then 260 else 312) n j ∧
      Segment e u s v t [quiet e 256] ∧ t.mem = s.mem ∧ t.reg 26 = addr k ∧ t.reg 23 = s.reg 23 := by
  have small : buckets n ≤ 2^32 := by unfold buckets;omega
  obtain ⟨v,t,ht,path,mem,regs⟩ := jump256 h.toReady (¬ k < buckets n) (by
    rw [bc,h.bc,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega)
  rw [ite_not] at ht
  exact ⟨_,_,h.carry ht mem (fun d _ _ _ => regs d),path,mem,(regs _).trans bc,regs _⟩

def packEvents (e : Env) := [quiet e 260,quiet e 264] ++ prepareEvents e 268 ++ [quiet e 284]

theorem packBucket (l : Layout m a n) (ha : admitted e m a) (h260 : Round e m a u s260 260 n j)
    (hj : j < 256) (hk : k < 2^32) (bc : s260.reg 26 = addr k) :
    ∃ v t, Round e m a v t 288 n j ∧ Segment e u s260 v t (packEvents e) ∧ Same s260 t ∧
      Outside e s260.mem t.mem ∧ t.reg 10 = addr (low e) ∧ t.reg 11 = addr (low e+72) ∧
      u64At t.mem (low e+32) = j+256*k ∧ u64At t.mem (low e+72) = 37 := by
  have a260 := h260
  have h260 : Ready e a.preset 260 u s260 := a260.toReady
  obtain ⟨u264,s264,h264,w260,z260⟩ := writeReg h260 (by decide) (by decide) (shift 5 26 8 .SLLI) (by cases a.preset <;> decide) (decode260 a.preset _ h260.board)
    (lantern_store_size.retireSll _ _ h260.agree h260.board 5 26 8) rfl 5 (by decide) (s260.reg 26 <<< 8) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
  obtain ⟨u268,s268,h268,w264,z264⟩ := writeReg h264 (by decide) (by decide) (alu 5 5 22 .OR) (by cases a.preset <;> decide) (decode264 a.preset _ h264.board)
    (lantern_validator_room.retireOr _ _ h264.agree h264.board 5 5 22) rfl 5 (by decide) (s264.reg 5 ||| s264.reg 22) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)

  have same : Same s260 s268 := ((show Same s260 s260 from fun _ _ => rfl).put z260 (by decide)).put z264 (by decide)
  have mm := z264.mem.trans z260.mem
  have a268 := a260.carry h268 mm (fun d hd _ _ => same d hd)
  have val : s268.reg 5 = addr (j+256*k) := by
    rw [z264.value,z260.value,z260.other _ (by decide),bc,a260.number];exact packedValue hk hj
  obtain ⟨u284,s284,a284,pre,kept,orig,first,last,len⟩ := prepare37 l ha a268 val (by omega)
  have h284 : Ready e a.preset 284 u284 s284 := a284.toReady
  obtain ⟨u288,s288,h288,w284,z284⟩ := writeReg h284 (by decide) (by decide) (addi 11 2 72) (by cases a.preset <;> decide) (decode284 a.preset _ h284.board)
    (lantern_store_size.retireAddi _ _ h284.agree h284.board 11 2 72) rfl 11 (by decide) (s284.reg 2 + (72#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h284.pc,h284.sp,rfl,rfl⟩)

  have keep := (show Same s260 s284 from fun d hd => (kept d hd).trans (same d hd)).put z284 (by decide)
  refine ⟨_,_,a284.carry h288 z284.mem (fun d hd _ _ => z284.other _ (by
    intro eq;subst d;exact (by decide : ¬Keep 11) hd)),((w260.join w264).join pre).join w284,
    keep,by rw [z284.mem,← mm];exact orig,(z284.other _ (by decide)).trans first,?_,
    by rw [z284.mem];exact last,by rw [z284.mem];exact len⟩
  rw [z284.value,h284.sp];exact (BitVec.ofNat_add _ 72).symm

theorem increment (h : Round e m a u s 304 n j) (bc : s.reg 26 = addr k) :
    ∃ v t, Round e m a v t 256 n j ∧ Segment e u s v t [quiet e 304,quiet e 308] ∧
      t.reg 26 = addr (k+1) ∧ t.reg 23 = s.reg 23 ∧ t.mem = s.mem := by
  let s304 := s
  have h304 : Ready e a.preset 304 u s304 := h.toReady
  obtain ⟨u308,s308,h308,w304,z304⟩ := writeReg h304 (by decide) (by decide) (addi 26 26 1) (by cases a.preset <;> decide) (decode304 a.preset _ h304.board)
    (lantern_store_size.retireAddi _ _ h304.agree h304.board 26 26 1) rfl 26 (by decide) (s304.reg 26 + (1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h304.pc,h304.sp,rfl,rfl⟩)
  have rt : Retired u308 s308 (jump (-52)) := ProduceInSlashing.retireJump _ _ h308.agree h308.board _
    (by decide) (by rw [h308.pc,pcNat h308.code (by decide)];have := h308.code.aligned;omega)
  let t := {s308 with pc := start e + addr 256}
  have cpu : effect s308 (jump (-52)) = t := by
    change {s308 with pc := s308.pc + (-52#64)} = _
    rw [h308.pc,BitVec.add_assoc];rfl
  obtain ⟨v,live,w308⟩ := execute h308 (by decide) (by decide) _ (by cases a.preset <;> decide) (decode308 a.preset _ h308.board)
    rt rfl cpu h308.code (quiet e 308) (Event.mk.injEq .. |>.mpr ⟨h308.pc,h308.sp,rfl,rfl⟩)

  have hr : Ready e a.preset 256 v t := ⟨live,rfl,h308.sp⟩

  refine ⟨_,_,h.carry hr z304.mem (fun d _ _ ne => z304.other _ ne),w304.join w308,?_,
    z304.other _ (by decide),z304.mem⟩
  change s308.reg 26 = _
  rw [z304.value,bc];exact (BitVec.ofNat_add _ 1).symm

end Lantern.Proofs.RISCV64.ShuffledPermutation
