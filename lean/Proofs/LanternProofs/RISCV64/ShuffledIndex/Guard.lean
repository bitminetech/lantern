import LanternProofs.RISCV64.ShuffledIndex.Read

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

private theorem highBits {n : Nat} (hn : n < 2^64) (pos : 0 < n) :
    ((addr n - 1#64) >>> 40 = 0#64) ↔ n ≤ 2^40 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_sub,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
  change ((2^64 - 1 + n) % 2^64)/2^40 = 0 ↔ _
  omega


open Lantern.Reference.ForkDataRoot (Wrote)
def limitEvents (e : Env) := [quiet e 64,quiet e 68,quiet e 72]
theorem limit (h : Base e m a u s 64 (ix m a)) (lt : ix m a < total m a) :
    ∃ v t, Base e m a v t (if ¬total m a ≤ 2^40 then 336 else 76) (ix m a) ∧
      Segment e u s v t (limitEvents e) ∧ t.reg 12 = s.reg 12 := by
  let s64 := s
  have h64 : Ready e a.preset 64 u s64 := h.toReady
  obtain ⟨u68,s68,h68,w64,z64⟩ := writeReg h64 (by decide) (by decide) (addi 5 18 (-1)) (by cases a.preset <;> decide) (decode64 a.preset _ h64.board)
    (lantern_store_size.retireAddi _ _ h64.agree h64.board 5 18 (-1)) rfl 5 (by decide) (s64.reg 18 + (-1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  obtain ⟨u72,s72,h72,w68,z68⟩ := writeReg h68 (by decide) (by decide) (shift 5 5 40 .SRLI) (by cases a.preset <;> decide) (decode68 a.preset _ h68.board)
    (lantern_store_size.retireSrl _ _ h68.agree h68.board 5 5 40) rfl 5 (by decide) (s68.reg 5 >>> 40) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  obtain ⟨v,t,h76,w72,mm,rr⟩ := jump72 h72 (¬total m a ≤ 2^40) (by
    rw [z68.value,z64.value,h.count,show s72.reg 0 = 0#64 from rfl]
    rw [← BitVec.sub_eq_add_neg]
    exact not_congr (highBits (n := total m a) (GetRandaoMix.u64At_lt _ _) (Nat.zero_lt_of_lt lt)))
  refine ⟨_,_,h.carry h76 (by rw [mm,z68.mem,z64.mem]) ?_,((w64.join w68).join w72),?_⟩
  · intro d hd
    rcases hd with (rfl|rfl|rfl|rfl)|rfl|rfl|rfl <;> rw [rr,z68.other _ (by decide),z64.other _ (by decide)]
  · rw [rr,z68.other _ (by decide),z64.other _ (by decide)]

theorem saveSeed (ha : admitted e m a)
    (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 < 388 ∧ i+4 ≠ 332 ∧ i ≠ 332) (lt : 0 < i)
    (d : Reg) (off : BitVec 12) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (sd d 5 off))
    (j : Nat) (hi : j+8 ≤ 176) (al : j%8 = 0) (ptr : s.reg 5 + off.signExtend 64 = addr (low e+j)) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i true (low e+j) 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem (low e+j) 8 (s.reg d).toNat := by
  have fit := localFit ha hi
  have can (q : Addr) (z : Within (low e+j) 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha hi z)).1
  obtain ⟨win,align,_⟩ := span fit can (by decide) (by have := lowAligned ha;omega) ptr
  have rt : Retired u s (sd d 5 off) :=
    lantern_validator_room.retire_store_8 u s h.agree h.board 4 d 5 off win align
  let b := store64Mem s.mem (addr (low e+j)) (s.reg d)
  have eq : effect s (sd d 5 off) = {cpuAdvance s 4 with mem := b} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 5 + off.signExtend 64) (s.reg d)} = _
    rw [ptr]
  apply putWord ha h even lim lt _ wide dec rt rfl eq (fun q z => (ha.2.stackApart q (localByte ha hi z)).1) _
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩
  · exact ⟨u64At_store64Mem _ _ _ fit,store64Mem_outside _ _ _ fit⟩


end Lantern.Proofs.RISCV64.ShuffledIndex
