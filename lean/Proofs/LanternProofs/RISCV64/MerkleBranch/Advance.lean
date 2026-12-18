import LanternProofs.RISCV64.MerkleBranch.Resume

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleBranch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleBranch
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


variable {idx cur : Nat} {value : Reference.MerkleBranch.Root}

def advanceEvents (e : Env) := [quiet e 196,quiet e 200,quiet e 204,quiet e 208,quiet e 212]

theorem advance (h : Resume e m a u s p idx (n+1) value) (hidx : idx < 2^64) (even : p%8 = 0)
    (range : a.branch ≤ p ∧ p + 32*(n+1) = a.branch + 32*a.count) :
    ∃ v t, Loop e m a v t (p+32) (idx/2) n (low e+96) (join idx value (rootAt m p)) ∧
      Segment e u s v t (advanceEvents e) := by
  have h196 := h.ready
  let s196 := s
  obtain ⟨u200,s200,h200,w196,z196⟩ := writeReg h196 (by decide) (by decide) (addi 22 2 (96)) (by decide) (decode196 _ h196.board)
    (lantern_store_size.retireAddi _ _ h196.agree h196.board 22 2 (96)) rfl 22 (by decide) (s196.reg 2 + 96#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h196.pc,h196.sp,rfl,rfl⟩)
  obtain ⟨u204,s204,h204,w200,z200⟩ := writeReg h200 (by decide) (by decide) (addi 9 9 (32)) (by decide) (decode200 _ h200.board)
    (lantern_store_size.retireAddi _ _ h200.agree h200.board 9 9 (32)) rfl 9 (by decide) (s200.reg 9 + 32#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  obtain ⟨u208,s208,h208,w204,z204⟩ := writeReg h204 (by decide) (by decide) (shift 19 19 1 .SRLI) (by decide) (decode204 _ h204.board)
    (lantern_store_size.retireSrl _ _ h204.agree h204.board 19 19 1) rfl 19 (by decide) (s204.reg 19 >>> 1) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  obtain ⟨u212,s212,h212,w208,z208⟩ := writeReg h208 (by decide) (by decide) (addi 18 18 (-1)) (by decide) (decode208 _ h208.board)
    (lantern_store_size.retireAddi _ _ h208.agree h208.board 18 18 (-1)) rfl 18 (by decide) (s208.reg 18 + (-1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
  have rt : Retired u212 s212 (jump (-140)) := ProduceInSlashing.retireJump _ _ h212.agree h212.board _
    (by decide) (by rw [h212.pc,pcNat h212.code (by decide)];have := h212.code.aligned;omega)
  let t := {s212 with pc := start e + addr 72}
  have cpu : effect s212 (jump (-140)) = t := by
    change {s212 with pc := s212.pc + (-140#64)} = _
    rw [h212.pc,BitVec.add_assoc];rfl
  obtain ⟨v,live,w212⟩ := execute h212 (by decide) (by decide) _ (by decide) (decode212 _ h212.board)
    rt rfl cpu h212.code (quiet e 212) (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
  have mm : t.mem = s.mem := z208.mem.trans (z204.mem.trans (z200.mem.trans z196.mem))
  have eq (d) : t.reg d = s212.reg d := rfl
  have held : Held e s212 := h.held.put z196 (by decide) |>.put z200 (by decide)
    |>.put z204 (by decide) |>.put z208 (by decide)
  refine ⟨v,t,⟨⟨live,rfl,h212.sp⟩,held,mm.symm ▸ h.saved,
    mm.symm ▸ h.original,?_,?_,?_,?_,?_,?_,by omega,by omega,by omega,.inr rfl,?_⟩,
    (((w196.join w200).join w204).join w208).join w212⟩
  · rw [eq,z208.other _ (by decide),z204.other _ (by decide),z200.value,z196.other _ (by decide),h.branch]
    exact (BitVec.ofNat_add p 32).symm
  · rw [eq,z208.value,z204.other _ (by decide),z200.other _ (by decide),z196.other _ (by decide),
      h.depth,addr,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  · rw [eq,z208.other _ (by decide),z204.value,z200.other _ (by decide),z196.other _ (by decide),h.index]
    exact bv_lsr1_ofNat idx hidx
  · rw [eq,z208.other _ (by decide),z204.other _ (by decide),z200.other _ (by decide),z196.other _ (by decide),h.root]
  · rw [eq,z208.other _ (by decide),z204.other _ (by decide),z200.other _ (by decide),z196.other _ (by decide),h.out]
  · rw [eq,z208.other _ (by decide),z204.other _ (by decide),z200.other _ (by decide),z196.value,h196.sp]
    exact (BitVec.ofNat_add (low e) 96).symm
  · rw [mm];exact h.digest

end Lantern.Proofs.RISCV64.MerkleBranch
