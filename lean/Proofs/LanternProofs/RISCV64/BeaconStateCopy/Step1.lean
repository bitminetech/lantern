import LanternProofs.StateRelocationChunk
import LanternProofs.RISCV64.BeaconStateCopy.Loop

noncomputable section
namespace Lantern.Proofs.RISCV64.BeaconStateCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Part} {rs : List Part}

private theorem branchEven {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



theorem take1 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+1 ≤ len) (h : Live e m a 260 u s)
    (pt : Pointers s src dst len idx) :
    ∃ v t, Live e m a (if idx+1+1 ≤ len then 260 else 284) v t ∧ Segment e u s v t ((byteStep src dst idx .riscv64).map (observe e)) ∧
      Moved s.mem t.mem (src + idx) (dst + idx) 1 ∧ Kept s t ∧
      Pointers t src dst len (idx+1) := by
  have lt := v.small he
  obtain ⟨um,sm,hm,pm,mv,km⟩ := tinyMove ha he v hi h pt.srcReg pt.dstReg
  obtain ⟨u272,s272,h272,p268,v268,k268,m268⟩ := writeReg hm (by decide) (by decide) (addi 15 15 1) (tailWide (by decide) (by decide)) (decode268 _ _ hm.ready.board)
    (lantern_store_size.retireAddi _ _ hm.ready.agree hm.ready.board _ _ _) rfl 15 (by decide) (addr (src+(idx+1))) (by
      change cpuPut (cpuAdvance sm 4) 15 (sm.reg 15 + addr 1) = _
      rw [((km 15 (by decide) (by decide) (by decide) (by decide)).trans pt.srcReg)];exact congrArg (cpuPut (cpuAdvance sm 4) 15) (plusAddr _ 1 _ (Nat.add_assoc ..))) rfl
  obtain ⟨u276,s276,h276,p272,v272,k272,m272⟩ := writeReg h272 (by decide) (by decide) (addi 16 16 1) (tailWide (by decide) (by decide)) (decode272 _ _ h272.ready.board)
    (lantern_store_size.retireAddi _ _ h272.ready.agree h272.ready.board _ _ _) rfl 16 (by decide) (addr (dst+(idx+1))) (by
      change cpuPut (cpuAdvance s272 4) 16 (s272.reg 16 + addr 1) = _
      rw [((k268 16 (by decide)).trans ((km 16 (by decide) (by decide) (by decide) (by decide)).trans pt.dstReg))];exact congrArg (cpuPut (cpuAdvance s272 4) 16) (plusAddr _ 1 _ (Nat.add_assoc ..))) rfl
  obtain ⟨u280,s280,h280,p276,v276,k276,m276⟩ := writeReg h276 (by decide) (by decide) (addi 17 17 4095) (tailWide (by decide) (by decide)) (decode276 _ _ h276.ready.board)
    (lantern_store_size.retireAddi _ _ h276.ready.agree h276.ready.board _ _ _) rfl 17 (by decide) (addr (len-(idx+1))) (by
      change cpuPut (cpuAdvance s276 4) 17 (s276.reg 17 + (-addr 1)) = _
      rw [((k272 17 (by decide)).trans ((k268 17 (by decide)).trans ((km 17 (by decide) (by decide) (by decide) (by decide)).trans pt.count))),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s276 4) 17) (decWidth hi)) rfl
  have moved : Moved s.mem s280.mem (src + idx) (dst + idx) 1 := by rw [(m276.trans (m272.trans m268))];exact mv
  have remaining : s280.reg 17 ≠ s280.reg 0 ↔ idx+1+1 ≤ len := by
    rw [v276,show s280.reg 0 = (0 : Addr) from rfl]
    constructor
    · intro ne;by_cases hit : idx+1+1 ≤ len;exact hit;exfalso;apply ne;rw [show len-(idx+1) = 0 by omega];rfl
    · intro ok;exact notZero (by omega) (by omega)
  by_cases again : idx+1+1 ≤ len
  · rw [ite_eq_left again]
    obtain ⟨u260,s260,h260,p280,k280,m280⟩ := jumpStep h280 (by decide) (by decide) (br 17 0 (-20) .BNE) (tailWide (by decide) (by decide)) (decode280 _ _ h280.ready.board)
      (lantern_store_size.retireBne _ _ h280.ready.agree h280.ready.board 17 0 (-20) (by decide) (h280.ready.even (by decide) (by decide))) 260 rfl (by
        change (if decide (s280.reg 17 ≠ s280.reg 0) then ({s280 with pc := s280.pc + (-20 : Addr)} : CPU) else cpuAdvance s280 4) = _
        simp only [decide_eq_true (remaining.mpr again),ite_true,ite_false,Bool.false_eq_true]
        rw [h280.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨u260,s260,h260,(pm.join (p268.join (p272.join (p276.join p280)))),by rw [(m280.trans (m276.trans (m272.trans m268)))];exact mv,
      ⟨((k280 10).trans ((k276 10 (by decide)).trans ((k272 10 (by decide)).trans ((k268 10 (by decide)).trans ((km 10 (by decide) (by decide) (by decide) (by decide)).trans rfl))))),
          ((k280 11).trans ((k276 11 (by decide)).trans ((k272 11 (by decide)).trans ((k268 11 (by decide)).trans ((km 11 (by decide) (by decide) (by decide) (by decide)).trans rfl))))),
          ((k280 12).trans ((k276 12 (by decide)).trans ((k272 12 (by decide)).trans ((k268 12 (by decide)).trans ((km 12 (by decide) (by decide) (by decide) (by decide)).trans rfl))))),
          ((k280 13).trans ((k276 13 (by decide)).trans ((k272 13 (by decide)).trans ((k268 13 (by decide)).trans ((km 13 (by decide) (by decide) (by decide) (by decide)).trans rfl))))),
          ((k280 5).trans ((k276 5 (by decide)).trans ((k272 5 (by decide)).trans ((k268 5 (by decide)).trans ((km 5 (by decide) (by decide) (by decide) (by decide)).trans rfl))))),
          ((k280 7).trans ((k276 7 (by decide)).trans ((k272 7 (by decide)).trans ((k268 7 (by decide)).trans ((km 7 (by decide) (by decide) (by decide) (by decide)).trans rfl)))))⟩,
      ⟨((k280 15).trans ((k276 15 (by decide)).trans ((k272 15 (by decide)).trans v268))),
          ((k280 16).trans ((k276 16 (by decide)).trans v272)),
          ((k280 17).trans v276)⟩⟩
  · rw [ite_eq_right again]
    obtain ⟨u284,s284,h284,p280,k280,m280⟩ := jumpStep h280 (by decide) (by decide) (br 17 0 (-20) .BNE) (tailWide (by decide) (by decide)) (decode280 _ _ h280.ready.board)
      (lantern_store_size.retireBne _ _ h280.ready.agree h280.ready.board 17 0 (-20) (by decide) (h280.ready.even (by decide) (by decide))) 284 rfl (by
        change (if decide (s280.reg 17 ≠ s280.reg 0) then ({s280 with pc := s280.pc + (-20 : Addr)} : CPU) else cpuAdvance s280 4) = _
        simp only [decide_eq_false ((not_congr remaining).mpr again),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s280.pc + 4#64 = e.base + addr 284 := advanceAt h280.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨u284,s284,h284,(pm.join (p268.join (p272.join (p276.join p280)))),by rw [(m280.trans (m276.trans (m272.trans m268)))];exact mv,
      ⟨((k280 10).trans ((k276 10 (by decide)).trans ((k272 10 (by decide)).trans ((k268 10 (by decide)).trans ((km 10 (by decide) (by decide) (by decide) (by decide)).trans rfl))))),
          ((k280 11).trans ((k276 11 (by decide)).trans ((k272 11 (by decide)).trans ((k268 11 (by decide)).trans ((km 11 (by decide) (by decide) (by decide) (by decide)).trans rfl))))),
          ((k280 12).trans ((k276 12 (by decide)).trans ((k272 12 (by decide)).trans ((k268 12 (by decide)).trans ((km 12 (by decide) (by decide) (by decide) (by decide)).trans rfl))))),
          ((k280 13).trans ((k276 13 (by decide)).trans ((k272 13 (by decide)).trans ((k268 13 (by decide)).trans ((km 13 (by decide) (by decide) (by decide) (by decide)).trans rfl))))),
          ((k280 5).trans ((k276 5 (by decide)).trans ((k272 5 (by decide)).trans ((k268 5 (by decide)).trans ((km 5 (by decide) (by decide) (by decide) (by decide)).trans rfl))))),
          ((k280 7).trans ((k276 7 (by decide)).trans ((k272 7 (by decide)).trans ((k268 7 (by decide)).trans ((km 7 (by decide) (by decide) (by decide) (by decide)).trans rfl)))))⟩,
      ⟨((k280 15).trans ((k276 15 (by decide)).trans ((k272 15 (by decide)).trans v268))),
          ((k280 16).trans ((k276 16 (by decide)).trans v272)),
          ((k280 17).trans v276)⟩⟩

end Lantern.Proofs.RISCV64.BeaconStateCopy
