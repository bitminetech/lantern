import LanternProofs.RISCV64.ShuffledPermutation.Read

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

theorem restore (ha : admitted e m a) (h : Ready e pr i u s) (lo : 0 < i) (hi : i+4 < 572 ∧ i+4 ≠ 460 ∧ i ≠ 460 ∧ i+4 ≠ 516 ∧ i ≠ 516)
    (even : i%2 = 0) (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (off : BitVec 12)
    (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (readAt d 2 off))
    (j : Nat) (lim : j+8 ≤ 176) (al : j%8 = 0) (offset : off.signExtend 64 = addr j)
    (x : Addr) (val : u64At s.mem (low e+j) = x.toNat) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i false (low e+j) 8] ∧
      ForkDataRoot.Put s t d x := by
  have ptr : s.reg 2 + off.signExtend 64 = addr (low e+j) := by
    rw [h.sp,atSP,ite_eq_right (by omega),offset,← BitVec.ofNat_add]
  obtain ⟨v,t,l,w,r⟩ := load8 h even hi lo d hd 2 off wide dec _
    (localFit ha lim) (by have := lowAligned ha;omega) (fun q z => by
      rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha lim z)).1) ptr
  change ForkDataRoot.Put s t d (addr (u64At s.mem (low e+j))) at r
  rw [val,addr,BitVec.ofNat_toNat] at r
  exact ⟨v,t,l,w,r⟩


end Lantern.Proofs.RISCV64.ShuffledPermutation
