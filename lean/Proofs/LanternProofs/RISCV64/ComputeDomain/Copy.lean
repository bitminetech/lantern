import LanternProofs.RISCV64.ComputeDomain.Begin

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
open Lantern.Reference.ForkDataRoot (Wrote)

theorem copy (he : Entry m a) (ha : admitted e m a) (h : Ready e i u s)
    (even : i%2 = 0) (lim : i+8 < 128) (lt : 0 < i)
    (b : Reg) (off off' : BitVec 12) (w1 : isRVC (half i) = false)
    (d1 : Dec32 u i (lwu 7 b off)) (w2 : isRVC (half (i+4)) = false)
    (d2 : ∀ v, ScalarBoard v → Dec32 v (i+4) (sw off'))
    (p : Nat) (fit : Fits p 4) (al : p%4 = 0) (can : ∀ q, Within p 4 q → ramWindowPred q 1 = true)
    (ptr : s.reg b + off.signExtend 64 = addr p) (k : Nat)
    (hi : k+4 ≤ 32) (ok : k%4 = 0) (loc : off'.signExtend 64 = addr k)
    (out : s.reg 6 = addr a.out) (regs : held e s) :
    ∃ v t, Ready e (i+8) v t ∧
      Segment e u s v t [rwEvent e i false p 4,rwEvent e (i+4) true (a.out+k) 4] ∧
      Wrote s.mem t.mem (a.out+k) 4 (u32At s.mem p) ∧ t.reg 6 = addr a.out ∧ held e t := by
  obtain ⟨v,t,ht,w,r⟩ := load4 h even (by omega) lt b off w1 d1 p fit al can ptr
  have dest := (r.other 6 (by decide)).trans out
  obtain ⟨v',t',ht',w',rs,z⟩ := store4 he ha ht (by omega) (by omega) (by omega)
    off' w2 (d2 _ ht.board) k hi ok (by rw [dest,loc,← BitVec.ofNat_add])
    (u32At s.mem p) (GetMaxPayloadGasLimit.readLE_lt _ _ _) r.value
  rw [r.mem] at z
  refine ⟨_,_,ht',w.join w',z,(rs _).trans dest,?_⟩
  intro j hj ne
  exact (rs _).trans ((r.other _ (avoid j hj ne).2.2.2.2.1).trans (regs j hj ne))

def chunkTrace (e : Env) (a : Args) (i k : Nat) :=
  [rwEvent e i false (dst e+(k-4)) 4,rwEvent e (i+4) true (a.out+k) 4]

theorem chunk (he : Entry m a) (ha : admitted e m a) (h : Ready e i u s)
    (even : i%2 = 0) (lim : i+8 < 128) (lt : 0 < i)
    (off off' : BitVec 12) (w1 : isRVC (half i) = false)
    (d1 : Dec32 u i (lwu 7 2 off)) (w2 : isRVC (half (i+4)) = false)
    (d2 : ∀ v, ScalarBoard v → Dec32 v (i+4) (sw off'))
    (k : Nat) (lo : 4 ≤ k) (hi : k+4 ≤ 32) (ok : k%4 = 0)
    (src : off.signExtend 64 = addr (16+(k-4))) (loc : off'.signExtend 64 = addr k)
    (out : s.reg 6 = addr a.out) (regs : held e s) {b : Reference.Memory}
    (prev : Copied a m (dst e) b s.mem k) :
    ∃ v t, Ready e (i+8) v t ∧ Segment e u s v t (chunkTrace e a i k) ∧
      Copied a m (dst e) b t.mem (k+4) ∧ t.reg 6 = addr a.out ∧ held e t := by
  have fit : Fits (dst e) 32 := localFit ha (i := 16) (by decide)
  have sep := apart fit he.outFit (by decide) (by decide) (fun q hd ho =>
    (ha.2.stackApart q (inDst ha hd)).2.2 (.inr ho))
  have ptr : s.reg 2 + off.signExtend 64 = addr (dst e+(k-4)) := by
    rw [h.sp,atSP,ite_eq_right (by omega),src,← BitVec.ofNat_add,dst,Nat.add_assoc]
  have can (q : Addr) (z : Within (dst e+(k-4)) 4 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read]
    exact (ha.2.stackPerm q (inDst ha (by unfold Within at *;omega))).1
  obtain ⟨v,t,ht,w,z,out',regs'⟩ := copy he ha h even lim lt 2 off off' w1 d1 w2 d2 _
    (by unfold Fits at *;omega) (by have := lowAligned ha;unfold dst;omega) can ptr k hi ok loc out regs
  exact ⟨_,_,ht,w,prev.chunk he fit sep lo hi z,out',regs'⟩

end Lantern.Proofs.RISCV64.ComputeDomain
