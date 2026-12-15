import LanternProofs.RlpUint256Stores
import LanternProofs.RISCV64.lantern_rlp_uint256.Steps

namespace Lantern.Proofs.RISCV64.lantern_rlp_uint256

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpUint256


open EthLib.Base.ByteOrder


theorem takeByte (he : Entry ref a) (ha : admitted e ref a) {i : Fin 28} (pos : At e b s i.val)
    (op : atIns i.val = readByteInst) {j : Nat} (hj : j < 32)
    (ptr : get s 29 = addr (a.view+j)) (fr : Framed ref a s.mem) :
    let t := aluCpu s 5 (addr (digit (value ref a) j))
    ∃ n, At e n t (i.val+1) ∧ Fragment e b s n t [readEvent e i.val (a.view+j)] := by
  intro t
  have loc : s.reg 29 + (0#12).signExtend 64 = addr (a.view+j) := by
    change get s 29 + 0#64 = _
    rw [BitVec.add_zero,ptr]
  have win : RAMWindow (s.reg 29 + (0#12).signExtend 64) 1 := by
    rw [loc,show addr (a.view+j) = addr a.view + addr j from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset hj
  have perm : canReadSpan e.canRead (s.reg 29 + (0#12).signExtend 64) 1 = true := by
    rw [loc]
    apply bytePermissions
    intro d hd
    rw [show d = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
    exact ha.2.1.readPerm _ (readByte he hj)
  have retired : Retired e.canRead b s 4 (atIns i.val) := by
    rw [op];exact retire_load_1 b s pos.core.agrees pos.core.board 4 29 5 0 win (Nat.mod_one _) perm
  obtain ⟨n,run,board,ag,sys⟩ := retired
  have sem : cpuStep s (atIns i.val) = t := by
    rw [op]
    change aluCpu s 5 ((s.mem (s.reg 29 + (0#12).signExtend 64)).zeroExtend 64) = _
    rw [loc,sourceByte he fr hj]
  rw [sem] at ag
  refine ⟨n,⟨⟨board,ag,pos.core.sys.trans sys,?_,?_⟩,?_⟩,
    fragmentStep pos run (by rw [op];rfl) sem.symm ag ?_⟩
  · exact pos.core.placed
  · intro r hr
    have different : r ≠ 5 := fun h => (by decide : ¬kept 5) (h ▸ hr)
    exact (getAluOther s r 5 _ different).trans (pos.core.keptReg _ hr)
  · rw [show t.pc = (cpuAdvance s 4).pc from cpuPut_pc ..]
    exact increment pos.pc
  · refine Event.mk.injEq .. |>.mpr ⟨pos.pc,pos.core.keptReg _ (by decide),?_,rfl⟩
    rw [op]
    change [DataAccess.mk false (s.reg 29 + (0#12).signExtend 64) 1] = _
    rw [loc]

end Lantern.Proofs.RISCV64.lantern_rlp_uint256
