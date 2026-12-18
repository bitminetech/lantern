import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Init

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

open Lantern.Reference.ForkDataRoot (Wrote)
theorem saveSeed (ha : admitted e m a)
    (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 < 572 ∧ i+4 ≠ 460 ∧ i ≠ 460 ∧ i+4 ≠ 516 ∧ i ≠ 516) (lt : 0 < i)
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


abbrev Keep (d : Reg) := Guard d ∨ d = 9 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 26
def Same (s t : CPU) := ∀ d, Keep d → t.reg d = s.reg d

theorem Same.put {d : Reg} {x : Addr} (h : Same s t) (z : ForkDataRoot.Put t r d x)
    (ne : ¬Keep d) : Same s r :=
  fun j hj => (z.other j (by intro eq;subst j;contradiction)).trans (h j hj)
theorem Same.regs (h : Same s t) (z : ∀ j, r.reg j = t.reg j) : Same s r :=
  fun j hj => (z j).trans (h j hj)



structure Cycle (e : Env) (m : Reference.Memory) (a : Args) (s : CPU) (n j : Nat) : Prop
    extends Prepared e m a s n where
  number : s.reg 22 = addr j
  data : s.reg 25 = addr (a.work+8)
  copied : seedAt s.mem (low e) = seedAt m a.seed

structure Round (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (i n j : Nat) : Prop extends Ready e a.preset i u s, Cycle e m a s n j

def Outside (e : Env) (b f : Reference.Memory) := ∀ q, ¬stack e q → f q = b q

theorem Outside.seed {f : Reference.Memory} (l : Layout m a n) (ha : admitted e m a)
    (h : Frame e a m b) (same : Outside e b f) (fit : Fits p 8)
    (rd : ∀ q, Within p 8 q → Within a.seed 32 q) : u64At f p = u64At m p := by
  refine wordEq fit fun q hq => ?_
  have hr := rd q hq
  have ns : ¬stack e q := fun hs => (ha.2.stackApart q hs).2.1 (.inr (.inl hr))
  exact (same q ns).trans (h q (by
    have ow := l.entry.outSeed
    have ws := l.entry.workSeed
    unfold Apart at *
    unfold Writable;unfold Within at *;omega) ns)

theorem Outside.keep {f : Reference.Memory} (ha : admitted e m a) (same : Outside e b f) :
    ∀ q, Writable a q → f q = b q := fun q hw => same q fun hs => (ha.2.stackApart q hs).2.2 hw

theorem keepHeaders {f : Reference.Memory} (l : Layout m a n) (heads : Headers a b n)
    (same : ∀ q, Writable a q → f q = b q) : Headers a f n := by
  apply heads.keep l
  intro q hq
  apply same
  have ww := l.entry.workHeader
  have oo := l.enough.2
  unfold Writable;unfold Within at *;omega

end Lantern.Proofs.RISCV64.ShuffledPermutation
