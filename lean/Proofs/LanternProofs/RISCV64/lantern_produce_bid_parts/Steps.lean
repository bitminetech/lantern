import LanternProofs.ProduceBidPartsStores
import LanternProofs.RISCV64.lantern_produce_bid_parts.Loop

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_produce_bid_parts

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceBidParts Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def readEvent (e : Env) (i p : Nat) : Event := ⟨pcAt e i, get e.cpu 2, [⟨false, addr p, 8⟩], none⟩
theorem initialCore {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    Core a.preset e e.sail e.cpu :=
  ⟨ha.1.board ▸ ha.2.1.board, ha.1.view ▸ ha.2.1.view, fun _ _ => rfl, ha.1.placed ▸ ha.2.1.placed,
    fun _ => rfl, fun _ _ => rfl⟩

theorem alignedWord (base off : Nat) (hfit : Fits (base+off) 8)
    (hal : base % 8 = 0) (hoff : off % 8 = 0) : (addr (base+off)).toNat % 8 = 0 := by
  unfold Fits at hfit
  have hword : base + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hword, Nat.add_mod, hal, hoff]

theorem loadWord {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {m : SailMachine} {s : CPU} {i : Fin 22}
    (pos : At a.preset e m s i.val) (dst off : Nat) (imm : BitVec 12)
    (shown : atIns a.preset i.val = load (BitVec.ofNat 5 dst) imm)
    (encoded : imm.signExtend 64 = addr off)
    (fits : off+8 ≤ 40) (hal : off % 8 = 0)
    (allowed : ∀ j < 8, readable ref a (addr (a.view+off) + addr j)) (dead : ¬kept (BitVec.ofNat 5 dst)) :
    ∃ n, At a.preset e n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off)))) (i.val+1) ∧
      Fragment e m s n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off))))
        [readEvent e i.val (a.view+off)] := by
  have view : get s 10 = addr a.view :=
    (pos.core.keptReg 10 (Or.inl rfl)).trans (ha.2.1.argRegs 0 (by simp [argsList,RlpHeader.argsList]))
  have location : s.reg 10 + imm.signExtend 64 = addr (a.view+off) := by
    rw [encoded, show s.reg 10 = get s 10 from rfl, view]
    exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 10 + imm.signExtend 64) 8 := by
    rw [location, show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset fits
  have fit : Fits (a.view+off) 8 := by
    unfold Fits
    have hf := he.viewFits
    unfold Fits at hf
    omega
  have perm : canReadSpan e.canRead (s.reg 10 + imm.signExtend 64) 8 = true := by
    rw [location]
    exact bytePermissions (fun j hj => ha.2.1.readPerm _ (allowed j hj))
  obtain ⟨n, retired, board, agrees, sys⟩ :=
    retireLoad m s pos.core.agrees pos.core.board _ imm win
      (location.symm ▸ alignedWord _ _ fit he.viewAligned hal) perm
  let t := aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off)))
  have sem : cpuStep s (atIns a.preset i.val) = t := by
    rw [shown]
    change aluCpu s _ (read64Mem s.mem (s.reg 10 + imm.signExtend 64)) = t
    rw [location]
    have memory : s.mem = ref := by
      funext q
      exact (pos.core.imageMemory q).trans (ha.2.1.memory q)
    rw [memory, read64Mem_eq_ofNat_u64At ref _ fit]
  have heval : (retireScalar 4 (atIns a.preset i.val)).run m = .ok true n := by rwa [shown]
  have hagrees : StateAgrees e.canRead n t := by rw [← sem, shown]; exact agrees
  have memorySame : t.mem = s.mem := by simp [t, aluCpu]
  have hkept : ∀ r, kept r → t.reg r = s.reg r := by
    intro r hr
    have ne : r ≠ BitVec.ofNat 5 dst := fun eq => dead (eq ▸ hr)
    exact getAluOther s r (BitVec.ofNat 5 dst) _ ne
  refine ⟨n, ⟨⟨board, hagrees, pos.core.sys.trans sys, memorySame.symm ▸ pos.core.placed,
    fun q => (congrFun memorySame q).trans (pos.core.imageMemory q),
    fun r hr => (hkept r hr).trans (pos.core.keptReg r hr)⟩, ?_⟩, ?_⟩
  · rw [aluCpu, cpuPut_pc]
    exact increment pos.pc
  · refine fragmentStep pos heval (by rw [shown]; rfl) sem.symm hagrees ?_
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), ?_, rfl⟩
    rw [shown]
    change [DataAccess.mk false (s.reg 10 + imm.signExtend 64) 8] = _
    rw [location]


theorem addiValue (s : CPU) (d q : Reg) (v : BitVec 12) :
    addiCpu s d q v = aluCpu s d (get s q + v.signExtend 64) := rfl

end Lantern.Proofs.RISCV64.lantern_produce_bid_parts
