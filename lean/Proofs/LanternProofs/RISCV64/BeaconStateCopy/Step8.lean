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



theorem take8 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+8 ≤ len) (al : idx%8 = 0) (h : Live e m a 228 u s)
    (pt : Pointers s src dst len idx) (width : s.reg 14 = addr 8) :
    ∃ v t, Live e m a 228 v t ∧ Segment e u s v t ((Lantern.Proofs.BeaconStateCopy.word src dst idx .riscv64).map (observe e)) ∧
      Moved s.mem t.mem (src + idx) (dst + idx) 8 ∧ Kept s t ∧
      Pointers t src dst len (idx+8) ∧ t.reg 14 = addr 8 := by
  have lt := v.small he
  obtain ⟨u232,s232,h232,p228,k228,m228⟩ := jumpStep h (by decide) (by decide) (br 17 14 28 .BLTU) (tailWide (by decide) (by decide)) (decode228 _ _ h.ready.board)
    (lantern_store_size.retireBltu _ _ h.ready.agree h.ready.board 17 14 (28) (by apply addrEven; change (s.pc + addr 28).toNat%2 = 0;rw [h.ready.pc,BitVec.add_assoc,addrPlus,pcNat h.ready.code (by decide)];have := h.ready.code.aligned;omega)) 232 rfl (by
      change (if decide ((s.reg 17).toNat < (s.reg 14).toNat) then ({s with pc := s.pc + (28 : Addr)} : CPU) else cpuAdvance s 4) = _
      simp only [decide_eq_false (show ¬(s.reg 17).toNat < (s.reg 14).toNat by rw [pt.count,width,addrNat (show len - idx < 2^64 by omega),addrNat (by decide : 8 < 2^64)];omega),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s.pc + 4#64 = e.base + addr 232 := advanceAt h.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨um,sm,hm,pm,mv,km⟩ := singleWord ha he v hi al h232 ((k228 15).trans pt.srcReg) ((k228 16).trans pt.dstReg)
  rw [m228] at mv
  obtain ⟨u244,s244,h244,p240,v240,k240,m240⟩ := writeReg hm (by decide) (by decide) (addi 15 15 8) (tailWide (by decide) (by decide)) (decode240 _ _ hm.ready.board)
    (lantern_store_size.retireAddi _ _ hm.ready.agree hm.ready.board _ _ _) rfl 15 (by decide) (addr (src+(idx+8))) (by
      change cpuPut (cpuAdvance sm 4) 15 (sm.reg 15 + addr 8) = _
      rw [((km 15 (by decide) (by decide) (by decide) (by decide)).trans ((k228 15).trans pt.srcReg))];exact congrArg (cpuPut (cpuAdvance sm 4) 15) (plusAddr _ 8 _ (Nat.add_assoc ..))) rfl
  obtain ⟨u248,s248,h248,p244,v244,k244,m244⟩ := writeReg h244 (by decide) (by decide) (addi 16 16 8) (tailWide (by decide) (by decide)) (decode244 _ _ h244.ready.board)
    (lantern_store_size.retireAddi _ _ h244.ready.agree h244.ready.board _ _ _) rfl 16 (by decide) (addr (dst+(idx+8))) (by
      change cpuPut (cpuAdvance s244 4) 16 (s244.reg 16 + addr 8) = _
      rw [((k240 16 (by decide)).trans ((km 16 (by decide) (by decide) (by decide) (by decide)).trans ((k228 16).trans pt.dstReg)))];exact congrArg (cpuPut (cpuAdvance s244 4) 16) (plusAddr _ 8 _ (Nat.add_assoc ..))) rfl
  obtain ⟨u252,s252,h252,p248,v248,k248,m248⟩ := writeReg h248 (by decide) (by decide) (addi 17 17 4088) (tailWide (by decide) (by decide)) (decode248 _ _ h248.ready.board)
    (lantern_store_size.retireAddi _ _ h248.ready.agree h248.ready.board _ _ _) rfl 17 (by decide) (addr (len-(idx+8))) (by
      change cpuPut (cpuAdvance s248 4) 17 (s248.reg 17 + (-addr 8)) = _
      rw [((k244 17 (by decide)).trans ((k240 17 (by decide)).trans ((km 17 (by decide) (by decide) (by decide) (by decide)).trans ((k228 17).trans pt.count)))),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s248 4) 17) (decWidth hi)) rfl
  have moved : Moved s.mem s252.mem (src + idx) (dst + idx) 8 := by rw [(m248.trans (m244.trans m240))];exact mv
  obtain ⟨u228,s228,h228,p252,k252,m252⟩ := jumpStep h252 (by decide) (by decide) (jump (-24)) (tailWide (by decide) (by decide)) (decode252 _ _ h252.ready.board)
    (ProduceInSlashing.retireJump _ _ h252.ready.agree h252.ready.board (-24) (by decide) (h252.ready.even (by decide) (by decide))) 228 rfl (by
      change (({s252 with pc := s252.pc + (-24 : Addr)} : CPU)) = _
      rw [h252.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨u228,s228,h228,(p228.join (pm.join (p240.join (p244.join (p248.join p252))))),by rw [(m252.trans (m248.trans (m244.trans m240)))];exact mv,
    ⟨((k252 10).trans ((k248 10 (by decide)).trans ((k244 10 (by decide)).trans ((k240 10 (by decide)).trans ((km 10 (by decide) (by decide) (by decide) (by decide)).trans ((k228 10).trans rfl)))))),
        ((k252 11).trans ((k248 11 (by decide)).trans ((k244 11 (by decide)).trans ((k240 11 (by decide)).trans ((km 11 (by decide) (by decide) (by decide) (by decide)).trans ((k228 11).trans rfl)))))),
        ((k252 12).trans ((k248 12 (by decide)).trans ((k244 12 (by decide)).trans ((k240 12 (by decide)).trans ((km 12 (by decide) (by decide) (by decide) (by decide)).trans ((k228 12).trans rfl)))))),
        ((k252 13).trans ((k248 13 (by decide)).trans ((k244 13 (by decide)).trans ((k240 13 (by decide)).trans ((km 13 (by decide) (by decide) (by decide) (by decide)).trans ((k228 13).trans rfl)))))),
        ((k252 5).trans ((k248 5 (by decide)).trans ((k244 5 (by decide)).trans ((k240 5 (by decide)).trans ((km 5 (by decide) (by decide) (by decide) (by decide)).trans ((k228 5).trans rfl)))))),
        ((k252 7).trans ((k248 7 (by decide)).trans ((k244 7 (by decide)).trans ((k240 7 (by decide)).trans ((km 7 (by decide) (by decide) (by decide) (by decide)).trans ((k228 7).trans rfl))))))⟩,
    ⟨((k252 15).trans ((k248 15 (by decide)).trans ((k244 15 (by decide)).trans v240))),
        ((k252 16).trans ((k248 16 (by decide)).trans v244)),
        ((k252 17).trans v248)⟩,((k252 14).trans ((k248 14 (by decide)).trans ((k244 14 (by decide)).trans ((k240 14 (by decide)).trans ((km 14 (by decide) (by decide) (by decide) (by decide)).trans ((k228 14).trans width))))))⟩

end Lantern.Proofs.RISCV64.BeaconStateCopy
