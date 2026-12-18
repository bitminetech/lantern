import LanternProofs.RISCV64.MerkleRoot.Decode7
import LanternProofs.RISCV64.MerkleRoot.Resume

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleRoot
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
private theorem bv_lsr1_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]


variable {idx cur : Nat} {value : Reference.MerkleRoot.Root}

def advanceEvents (e : Env) := [quiet e 216,quiet e 220,quiet e 224,quiet e 228,quiet e 232,quiet e 236,quiet e 240]

theorem advance (he : Entry m a) (h : Resume e m a u s p idx (n+1) value) (hidx : idx < 2^64) (even : p%8 = 0)
    (range : a.branch ≤ p ∧ p + 32*(n+1) = a.branch + 32*a.count) :
    ∃ v t, Loop e m a v t (p+32) (idx/2) n (low e+96) (join idx value (sibling m p (a.z p) idx)) ∧
      Segment e u s v t (advanceEvents e) := by
  have h216 := h.ready
  let s216 := s
  obtain ⟨u220,s220,h220,w216,z216⟩ := writeReg h216 (by decide) (by decide) (addi 22 2 (96)) (by decide) (decode216 _ h216.board)
    (lantern_store_size.retireAddi _ _ h216.agree h216.board 22 2 (96)) rfl 22 (by decide) (s216.reg 2 + 96#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  have nz : s220.reg 18 ≠ 0 := by
    rw [z216.other _ (by decide),h.depth]
    have := he.levels
    intro z
    have zero := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at zero
    exact Nat.succ_ne_zero n zero
  obtain ⟨u224,s224,h224,w220,m224,r224⟩ := test220 h220 (i := 224) (.inl ⟨nz,rfl⟩)
  obtain ⟨u228,s228,h228,w224,z224⟩ := writeReg h224 (by decide) (by decide) (addi 9 9 (32)) (by decide) (decode224 _ h224.board)
    (lantern_store_size.retireAddi _ _ h224.agree h224.board 9 9 (32)) rfl 9 (by decide) (s224.reg 9 + 32#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
  obtain ⟨u232,s232,h232,w228,z228⟩ := writeReg h228 (by decide) (by decide) (addi 20 20 (32)) (by decide) (decode228 _ h228.board)
    (lantern_store_size.retireAddi _ _ h228.agree h228.board 20 20 (32)) rfl 20 (by decide) (s228.reg 20 + 32#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)
  obtain ⟨u236,s236,h236,w232,z232⟩ := writeReg h232 (by decide) (by decide) (shift 19 19 1 .SRLI) (by decide) (decode232 _ h232.board)
    (lantern_store_size.retireSrl _ _ h232.agree h232.board 19 19 1) rfl 19 (by decide) (s232.reg 19 >>> 1) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h232.pc,h232.sp,rfl,rfl⟩)
  obtain ⟨u240,s240,h240,w236,z236⟩ := writeReg h236 (by decide) (by decide) (addi 18 18 (-1)) (by decide) (decode236 _ h236.board)
    (lantern_store_size.retireAddi _ _ h236.agree h236.board 18 18 (-1)) rfl 18 (by decide) (s236.reg 18 + (-1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  have rt : Retired u240 s240 (jump (-152)) := ProduceInSlashing.retireJump _ _ h240.agree h240.board _
    (by decide) (by rw [h240.pc,pcNat h240.code (by decide)];have := h240.code.aligned;omega)
  let t := {s240 with pc := start e + addr 88}
  have cpu : effect s240 (jump (-152)) = t := by
    change {s240 with pc := s240.pc + (-152#64)} = _
    rw [h240.pc,BitVec.add_assoc];rfl
  obtain ⟨v,live,w240⟩ := execute h240 (by decide) (by decide) _ (by decide) (decode240 _ h240.board)
    rt rfl cpu h240.code (quiet e 240) (Event.mk.injEq .. |>.mpr ⟨h240.pc,h240.sp,rfl,rfl⟩)
  have mm : t.mem = s.mem := by rw [show t.mem = s240.mem from rfl,z236.mem,z232.mem,
    z228.mem,z224.mem,m224,z216.mem]
  have eq (d) : t.reg d = s240.reg d := rfl
  have mid : Held e s224 := fun j hj => (r224 j).trans ((h.held.put z216 (by decide)) j hj)
  have held : Held e s240 := mid.put z224 (by decide) |>.put z228 (by decide)
    |>.put z232 (by decide) |>.put z236 (by decide)
  refine ⟨v,t,⟨⟨live,rfl,h240.sp⟩,held,mm.symm ▸ h.saved,
    mm.symm ▸ h.original,?_,?_,?_,?_,?_,?_,by omega,by omega,by omega,.inr rfl,
    mm.symm ▸ h.length,?_⟩,
    (((((w216.join w220).join w224).join w228).join w232).join w236).join w240⟩
  · rw [eq, z236.other _ (by decide), z232.other _ (by decide), z228.other _ (by decide), z224.value, r224, z216.other _ (by decide), h.branch]
    exact (BitVec.ofNat_add p 32).symm
  · rw [eq, z236.value, z232.other _ (by decide), z228.other _ (by decide), z224.other _ (by decide), r224, z216.other _ (by decide), h.depth, addr, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  · rw [eq, z236.other _ (by decide), z232.value, z228.other _ (by decide), z224.other _ (by decide), r224, z216.other _ (by decide), h.index]
    exact bv_lsr1_ofNat idx hidx
  · rw [eq, z236.other _ (by decide), z232.other _ (by decide), z228.value, z224.other _ (by decide), r224, z216.other _ (by decide), h.root, zNext range.1]
    exact (BitVec.ofNat_add (a.z p) 32).symm
  · rw [eq, z236.other _ (by decide), z232.other _ (by decide), z228.other _ (by decide), z224.other _ (by decide), r224, z216.other _ (by decide), h.out]
  · rw [eq, z236.other _ (by decide), z232.other _ (by decide), z228.other _ (by decide), z224.other _ (by decide), r224, z216.value, h216.sp]
    exact (BitVec.ofNat_add (low e) 96).symm
  · rw [mm];exact h.digest.trans combineStep

end Lantern.Proofs.RISCV64.MerkleRoot
