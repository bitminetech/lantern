import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Test
import LanternProofs.RISCV64.ComputeCommittee.Decode6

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


def loadEvents (e : Env) (a : Args) (x : Nat) := [rwEvent e 196 false (low e+16) 8,quiet e 200,
  quiet e 204,rwEvent e 208 false (source a x) 8]

theorem loadMember (l : Layout m a) (hi : j < width m a) (ha : admitted e m a) (h : Loop e m a u s 196 j)
    (ix : u64At s.mem (low e+16) = selected m a j) :
    ∃ v t, Loop e m a v t 212 j ∧ t.reg 5 = addr (memberAt m a j) ∧
      Segment e u s v t (loadEvents e a (selected m a j)) := by
  have lt := selectedLt l.valid hi
  have same (q) (r : Source a q) : s.mem q = m q :=
    (h.frame q (r.sep l.entry) (fun st => (ha.2.stackApart q st).2.1 r.read)).trans rfl
  have val := sourceValue l hi same

  obtain ⟨u200,s200,h200,w196,z196⟩ := load8 h.toReady (by decide) (by decide) (by decide)
    5 (by decide) 2 16 (by cases a.preset <;> decide) (decode196 a.preset _ h.board)
    (low e+16) (localFit ha (by decide)) (by have := lowAligned ha;omega)
    (by intro q hq;rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha (by decide) hq)).1)
    (by rw [h.sp];exact (BitVec.ofNat_add _ 16).symm)
  obtain ⟨u204,s204,h204,w200,z200⟩ := writeReg h200 (by decide) (by decide) (shift 5 5 3 .SLLI) (by cases a.preset <;> decide) (decode200 a.preset _ h200.board)
    (lantern_store_size.retireSll _ _ h200.agree h200.board 5 5 3) rfl 5 (by decide) (s200.reg 5 <<< 3) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  obtain ⟨u208,s208,h208,w204,z204⟩ := writeReg h204 (by decide) (by decide) (alu 5 9 5 .ADD) (by cases a.preset <;> decide) (decode204 a.preset _ h204.board)
    (lantern_validator_room.retireAdd _ _ h204.agree h204.board 5 9 5) rfl 5 (by decide) (s204.reg 9 + s204.reg 5) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)

  unfold u64At at ix val
  have ptr : s208.reg 5 + (24#12).signExtend 64 = addr (source a (selected m a j)) := by
    rw [z204.value,z200.value,z196.value,ix,z200.other _ (by decide),z196.other _ (by decide),h.input]
    have offset : addr (selected m a j) <<< 3 = addr (8*selected m a j) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]
      simp [Nat.mul_comm]
    rw [offset,source]
    simp only [addr,BitVec.ofNat_add,BitVec.add_assoc]
    congr 1
    exact BitVec.add_comm _ _
  obtain ⟨u212,s212,h212,w208,z208⟩ := load8 h208 (by decide) (by decide) (by decide)
    5 (by decide) 5 24 (by cases a.preset <;> decide) (decode208 a.preset _ h208.board)
    (source a (selected m a j)) (l.entry.sourceFit lt) (by unfold source;have := l.entry.inputAlign;omega)
    (fun _ z => readRam ha (l.entry.sourceRead lt z).read) ptr
  have value : s212.reg 5 = addr (memberAt m a j) := by
    rw [z208.value,z204.mem,z200.mem,z196.mem,val]
  refine ⟨_,_,⟨h212,by rw [z208.mem,z204.mem,z200.mem,z196.mem];exact h.savedData,by rw [z208.mem,z204.mem,z200.mem,z196.mem];exact h.frame,h.held |>.put z196 (by decide) |>.put z200 (by decide) |>.put z204 (by decide) |>.put z208 (by decide),
    by rw [z208.mem,z204.mem,z200.mem,z196.mem];exact h.count,by rw [z208.mem,z204.mem,z200.mem,z196.mem];exact h.list,?_,?_,?_,?_,?_,?_⟩,value,((w196.join w200).join w204).join w208⟩
  · rw [z208.other _ (by decide),z204.other _ (by decide),z200.other _ (by decide),z196.other _ (by decide)];exact h.input
  · rw [z208.other _ (by decide),z204.other _ (by decide),z200.other _ (by decide),z196.other _ (by decide)];exact h.seed
  · rw [z208.other _ (by decide),z204.other _ (by decide),z200.other _ (by decide),z196.other _ (by decide)];exact h.work
  · rw [z208.other _ (by decide),z204.other _ (by decide),z200.other _ (by decide),z196.other _ (by decide)];exact h.cursor
  · rw [z208.other _ (by decide),z204.other _ (by decide),z200.other _ (by decide),z196.other _ (by decide)];exact h.last
  · rw [z208.other _ (by decide),z204.other _ (by decide),z200.other _ (by decide),z196.other _ (by decide)];exact h.dest

end Lantern.Proofs.RISCV64.ComputeCommittee
