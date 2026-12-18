import LanternProofs.RISCV64.ShuffledPermutation.Walk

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
open StateCopySize (putOther putSelf advanceAt)
open ForkDataRoot (Put)
open Lantern.Reference.ForkDataRoot (Wrote)

theorem lowFit (ha : admitted e m a) : Fits (low e) 176 := by
  have := ha.2.stackRAM
  unfold Fits low
  omega

theorem lowAligned (ha : admitted e m a) : low e % 16 = 0 := by
  have := ha.2.spAligned
  unfold low
  omega

theorem localFit (ha : admitted e m a) (lim : i+n ≤ 176) : Fits (low e + i) n := by
  have := lowFit ha
  unfold Fits at *
  omega

theorem localByte (ha : admitted e m a) (lim : i+n ≤ 176) {q : Addr} (z : Within (low e + i) n q) :
    stack e q := by
  have := ha.2.stackRAM
  rw [stack,ha.2.stackBound]
  unfold Within low at *
  omega

theorem childStack (ha : admitted e m a) (hsp : s.reg 2 = addr (low e)) {q : Addr}
    (h : stack (sub e u s) q) : stack e q ∧ ¬Within (low e) 176 q := by
  have hl := lowFit ha
  unfold Fits at hl
  simp only [stack,sub,hsp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : low e < 2^64)] at h
  rw [stack,ha.2.stackBound]
  unfold Within low at *
  omega

theorem lowAddr (ha : admitted e m a) : e.cpu.reg 2 + (-176#64) = addr (low e) := by
  have := ha.2.stackRAM
  have z : (e.cpu.reg 2).toNat = low e + 176 := by unfold low;omega
  have eq : e.cpu.reg 2 = addr (low e) + 176#64 := by
    rw [show 176#64 = addr 176 from rfl,← BitVec.ofNat_add,← z];simp
  rw [eq,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem keepSP (lt : 0 < i) (hi : i+4 < 572 ∧ i+4 ≠ 460 ∧ i ≠ 460 ∧ i+4 ≠ 516 ∧ i ≠ 516) : atSP e i = atSP e (i+4) := by
  unfold atSP
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem writeReg (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 576)
    (ins : instruction) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i ins)
    (rt : Retired u s ins) (nr : isRetIns ins = false)
    (d : Reg) (ok : d ≠ 0) (x : Addr) (eq : effect s ins = cpuPut (cpuAdvance s 4) d x)
    (sp : if d = 2 then x = atSP e (i+4) else atSP e i = atSP e (i+4))
    {ds : List DataAccess} (obs : observe s ins = row e i ds) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [row e i ds] ∧ Put s t d x := by
  obtain ⟨v,l,w⟩ := execute h even lim ins wide dec rt nr eq (by rw [cpuPut_mem];exact h.code) _ obs
  refine ⟨_,_,⟨l,by rw [cpuPut_pc];exact advanceAt h.pc 4,?_⟩,w,
    putSelf _ _ _ _ ok,fun _ hn => putOther _ _ _ _ _ hn, cpuPut_mem ..⟩
  split at sp
  · subst d; exact (putSelf _ _ _ _ (by decide : (2 : Reg) ≠ 0)).trans sp
  · exact (putOther _ _ _ _ _ (Ne.symm ‹d ≠ 2›)).trans (h.sp.trans sp)

theorem span (fit : Fits p n) (can : ∀ q, Within p n q → ramWindowPred q 1 = true) (hn : 0 < n)
    (al : p%n = 0) {x : Addr} (ptr : x = addr p) :
    RAMWindow x n ∧ x.toNat % n = 0 ∧ canReadSpan ramWindowPred x n = true := by
  subst x
  refine ⟨lantern_sha256_at.readWindow fit hn can,?_,?_⟩
  · unfold Fits at fit
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),al]
  · apply bytePermissions
    intro j hj
    rw [← BitVec.ofNat_add]
    exact can _ (lantern_sha256_at.addrWithin _ _ _ fit hj)


theorem putWord (ha : admitted e m a)
    (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 < 572 ∧ i+4 ≠ 460 ∧ i ≠ 460 ∧ i+4 ≠ 516 ∧ i ≠ 516) (lt : 0 < i)
    (ins : instruction) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i ins)
    (rt : Retired u s ins) (nr : isRetIns ins = false)
    (eq : effect s ins = {cpuAdvance s 4 with mem := b})
    (g : ∀ q, Within p n q → ¬image e q) (store : Wrote s.mem b p n k)
    (obs : observe s ins = rwEvent e i true p n) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i true p n] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p n k := by
  have code : Placed pr ramWindowPred (start e) b := by
    refine ⟨h.code.window,h.code.aligned,fun j hj => ?_,h.code.mapped⟩
    have im : image e (start e + addr j) := by
      rw [start,BitVec.add_assoc,← BitVec.ofNat_add]
      apply lantern_sha256_at.callerOffsetWithin e (ha.1.placed.mp ha.2.placed)
      have := ha.1.space
      unfold shaOffset Lantern.RISCV64.lantern_sha256_short.shaImageSize at this
      omega
    exact (store.frame _ (fun hw => g _ hw im)).trans (h.code.loaded j hj)

  obtain ⟨v,l,w⟩ := execute h even (by omega) _ wide dec rt nr eq code _ obs
  exact ⟨_,_,⟨l,advanceAt h.pc 4,h.sp.trans (keepSP lt lim)⟩,w,fun _ => rfl,store⟩

end Lantern.Proofs.RISCV64.ShuffledPermutation
