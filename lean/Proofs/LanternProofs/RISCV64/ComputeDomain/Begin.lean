import LanternProofs.RISCV64.ComputeDomain.Decode0
import LanternProofs.RISCV64.ComputeDomain.Access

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

def held (e : Env) (s : CPU) :=
  ∀ j ∈ lp64dPreservedRegs, j ≠ 2 → s.reg (BitVec.ofNat 5 j) = e.cpu.reg (BitVec.ofNat 5 j)

theorem avoid (j : Nat) (hj : j ∈ lp64dPreservedRegs) (ne : j ≠ 2) :
    BitVec.ofNat 5 j ≠ 1 ∧ BitVec.ofNat 5 j ≠ 2 ∧ BitVec.ofNat 5 j ≠ 5 ∧
    BitVec.ofNat 5 j ≠ 6 ∧ BitVec.ofNat 5 j ≠ 7 ∧ BitVec.ofNat 5 j ≠ 10 ∧
    BitVec.ofNat 5 j ≠ 11 ∧ BitVec.ofNat 5 j ≠ 12 ∧ BitVec.ofNat 5 j ≠ 13 := by
  simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide

theorem wordEq (fit : Fits p 8) (same : ∀ q, Within p 8 q → b q = m q) :
    u64At b p = u64At m p :=
  GetMaxPayloadGasLimit.readLE_congr (fun _ hj => same _ (inside fit hj))

structure Saved (e : Env) (a : Args) (b : Reference.Memory) : Prop where
  ra : u64At b (low e+48) = (e.cpu.reg 1).toNat
  kind : u64At b (low e) = a.kind
  out : u64At b (low e+8) = a.out

def opening (e : Env) := [quiet e 0, rwEvent e 4 true (low e+48) 8,
  rwEvent e 8 true (low e) 8,rwEvent e 12 true (low e+8) 8]

theorem beginRun (ha : admitted e m a) :
    ∃ v t, Ready e 16 v t ∧ Segment e e.sail e.cpu v t (opening e) ∧ Saved e a t.mem ∧
      (∀ q, ¬stack e q → t.mem q = m q) ∧
      ∀ d, d ≠ 2 → t.reg d = e.cpu.reg d := by
  have h := Ready.initial ha
  obtain ⟨u4,s4,h4,w0,r4⟩ := writeReg h (by decide) (by decide) _ (by decide)
    (decode0 _ h.board) (lantern_store_size.retireAddi _ _ h.agree h.board 2 2 (-64)) rfl
    2 (by decide) (e.cpu.reg 2 + (-64#64)) rfl (by exact lowAddr ha) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  obtain ⟨u8,s8,h8,w4,r8,z4⟩ := save ha h4 (by decide) (by decide) (by decide)
    1 48 (by decide) (decode4 _ h4.board) 48 (by decide) (by decide) (by
      rw [h4.sp];exact (BitVec.ofNat_add (low e) 48).symm)
  obtain ⟨u12,s12,h12,w8,r12,z8⟩ := save ha h8 (by decide) (by decide) (by decide)
    10 0 (by decide) (decode8 _ h8.board) 0 (by decide) (by decide) (by
      rw [h8.sp];exact (BitVec.ofNat_add (low e) 0).symm)
  obtain ⟨u16,s16,h16,w12,r16,z12⟩ := save ha h12 (by decide) (by decide) (by decide)
    14 8 (by decide) (decode12 _ h12.board) 8 (by decide) (by decide) (by
      rw [h12.sp];exact (BitVec.ofNat_add (low e) 8).symm)

  have outside {x y : Reference.Memory} {off val : Nat}
      (w : Wrote x y (low e+off) 8 val) (lim : off+8 ≤ 64)
      (q : Addr) (ns : ¬stack e q) := w.frame q (fun z => ns (localByte ha lim z))
  have stable {x y : Reference.Memory} {off val : Nat}
      (w : Wrote x y (low e+off) 8 val) (j : Nat) (lim : j+8 ≤ 64) (diff : j+8 ≤ off ∨ off+8 ≤ j) :
      u64At y (low e+j) = u64At x (low e+j) :=
    wordEq (localFit ha lim) (fun q z => w.frame q (by unfold Within at *;omega))
  refine ⟨_,_,h16,((w0.join w4).join w8).join w12,⟨?_,?_,?_⟩,?_,?_⟩
  · refine (stable z12 48 (by decide) (by decide)).trans
      ((stable z8 48 (by decide) (by decide)).trans (z4.value.trans ?_))
    rw [r4.other _ (by decide)]
  · refine (stable z12 0 (by decide) (by decide)).trans (z8.value.trans ?_)
    rw [r8,r4.other _ (by decide),show e.cpu.reg 10 = addr a.kind from ha.2.argRegs 0 (by simp [argsList]),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ha.2.argFit _ (by simp [argsList]))]
  · refine z12.value.trans ?_
    rw [r12,r8,r4.other _ (by decide),show e.cpu.reg 14 = addr a.out from ha.2.argRegs 4 (by simp [argsList]),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ha.2.argFit _ (by simp [argsList]))]
  · intro q ns
    rw [outside z12 (by decide) q ns,outside z8 (by decide) q ns,outside z4 (by decide) q ns,r4.mem,ha.2.memory]
  · intro d hd
    rw [r16,r12,r8,r4.other _ hd]

end Lantern.Proofs.RISCV64.ComputeDomain
