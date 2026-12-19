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



theorem take32 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+32 ≤ len) (al : idx%8 = 0) (h : Live e m a 172 u s)
    (pt : Pointers s src dst len idx) (width : s.reg 14 = addr 32) :
    ∃ v t, Live e m a 172 v t ∧ Segment e u s v t ((bulk src dst idx .riscv64).map (observe e)) ∧
      Moved s.mem t.mem (src + idx) (dst + idx) 32 ∧ Kept s t ∧
      Pointers t src dst len (idx+32) ∧ t.reg 14 = addr 32 := by
  have lt := v.small he
  obtain ⟨u176,s176,h176,p172,k172,m172⟩ := jumpStep h (by decide) (by decide) (br 17 14 52 .BLTU) (tailWide (by decide) (by decide)) (decode172 _ _ h.ready.board)
    (lantern_store_size.retireBltu _ _ h.ready.agree h.ready.board 17 14 (52) (by apply addrEven; change (s.pc + addr 52).toNat%2 = 0;rw [h.ready.pc,BitVec.add_assoc,addrPlus,pcNat h.ready.code (by decide)];have := h.ready.code.aligned;omega)) 176 rfl (by
      change (if decide ((s.reg 17).toNat < (s.reg 14).toNat) then ({s with pc := s.pc + (52 : Addr)} : CPU) else cpuAdvance s 4) = _
      simp only [decide_eq_false (show ¬(s.reg 17).toNat < (s.reg 14).toNat by rw [pt.count,width,addrNat (show len - idx < 2^64 by omega),addrNat (by decide : 32 < 2^64)];omega),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s.pc + 4#64 = e.base + addr 176 := advanceAt h.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨um,sm,hm,pm,mv,km⟩ := wideMove ha he v hi al h176 ((k172 15).trans pt.srcReg) ((k172 16).trans pt.dstReg)
  rw [m172] at mv
  obtain ⟨u212,s212,h212,p208,v208,k208,m208⟩ := writeReg hm (by decide) (by decide) (addi 15 15 32) (tailWide (by decide) (by decide)) (decode208 _ _ hm.ready.board)
    (lantern_store_size.retireAddi _ _ hm.ready.agree hm.ready.board _ _ _) rfl 15 (by decide) (addr (src+(idx+32))) (by
      change cpuPut (cpuAdvance sm 4) 15 (sm.reg 15 + addr 32) = _
      rw [((km 15 (by decide) (by decide) (by decide) (by decide)).trans ((k172 15).trans pt.srcReg))];exact congrArg (cpuPut (cpuAdvance sm 4) 15) (plusAddr _ 32 _ (Nat.add_assoc ..))) rfl
  obtain ⟨u216,s216,h216,p212,v212,k212,m212⟩ := writeReg h212 (by decide) (by decide) (addi 16 16 32) (tailWide (by decide) (by decide)) (decode212 _ _ h212.ready.board)
    (lantern_store_size.retireAddi _ _ h212.ready.agree h212.ready.board _ _ _) rfl 16 (by decide) (addr (dst+(idx+32))) (by
      change cpuPut (cpuAdvance s212 4) 16 (s212.reg 16 + addr 32) = _
      rw [((k208 16 (by decide)).trans ((km 16 (by decide) (by decide) (by decide) (by decide)).trans ((k172 16).trans pt.dstReg)))];exact congrArg (cpuPut (cpuAdvance s212 4) 16) (plusAddr _ 32 _ (Nat.add_assoc ..))) rfl
  obtain ⟨u220,s220,h220,p216,v216,k216,m216⟩ := writeReg h216 (by decide) (by decide) (addi 17 17 4064) (tailWide (by decide) (by decide)) (decode216 _ _ h216.ready.board)
    (lantern_store_size.retireAddi _ _ h216.ready.agree h216.ready.board _ _ _) rfl 17 (by decide) (addr (len-(idx+32))) (by
      change cpuPut (cpuAdvance s216 4) 17 (s216.reg 17 + (-addr 32)) = _
      rw [((k212 17 (by decide)).trans ((k208 17 (by decide)).trans ((km 17 (by decide) (by decide) (by decide) (by decide)).trans ((k172 17).trans pt.count)))),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s216 4) 17) (decWidth hi)) rfl
  have moved : Moved s.mem s220.mem (src + idx) (dst + idx) 32 := by rw [(m216.trans (m212.trans m208))];exact mv
  obtain ⟨u172,s172,h172,p220,k220,m220⟩ := jumpStep h220 (by decide) (by decide) (jump (-48)) (tailWide (by decide) (by decide)) (decode220 _ _ h220.ready.board)
    (ProduceInSlashing.retireJump _ _ h220.ready.agree h220.ready.board (-48) (by decide) (h220.ready.even (by decide) (by decide))) 172 rfl (by
      change (({s220 with pc := s220.pc + (-48 : Addr)} : CPU)) = _
      rw [h220.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨u172,s172,h172,(p172.join (pm.join (p208.join (p212.join (p216.join p220))))),by rw [(m220.trans (m216.trans (m212.trans m208)))];exact mv,
    ⟨((k220 10).trans ((k216 10 (by decide)).trans ((k212 10 (by decide)).trans ((k208 10 (by decide)).trans ((km 10 (by decide) (by decide) (by decide) (by decide)).trans ((k172 10).trans rfl)))))),
        ((k220 11).trans ((k216 11 (by decide)).trans ((k212 11 (by decide)).trans ((k208 11 (by decide)).trans ((km 11 (by decide) (by decide) (by decide) (by decide)).trans ((k172 11).trans rfl)))))),
        ((k220 12).trans ((k216 12 (by decide)).trans ((k212 12 (by decide)).trans ((k208 12 (by decide)).trans ((km 12 (by decide) (by decide) (by decide) (by decide)).trans ((k172 12).trans rfl)))))),
        ((k220 13).trans ((k216 13 (by decide)).trans ((k212 13 (by decide)).trans ((k208 13 (by decide)).trans ((km 13 (by decide) (by decide) (by decide) (by decide)).trans ((k172 13).trans rfl)))))),
        ((k220 5).trans ((k216 5 (by decide)).trans ((k212 5 (by decide)).trans ((k208 5 (by decide)).trans ((km 5 (by decide) (by decide) (by decide) (by decide)).trans ((k172 5).trans rfl)))))),
        ((k220 7).trans ((k216 7 (by decide)).trans ((k212 7 (by decide)).trans ((k208 7 (by decide)).trans ((km 7 (by decide) (by decide) (by decide) (by decide)).trans ((k172 7).trans rfl))))))⟩,
    ⟨((k220 15).trans ((k216 15 (by decide)).trans ((k212 15 (by decide)).trans v208))),
        ((k220 16).trans ((k216 16 (by decide)).trans v212)),
        ((k220 17).trans v216)⟩,((k220 14).trans ((k216 14 (by decide)).trans ((k212 14 (by decide)).trans ((k208 14 (by decide)).trans ((km 14 (by decide) (by decide) (by decide) (by decide)).trans ((k172 14).trans width))))))⟩

end Lantern.Proofs.RISCV64.BeaconStateCopy
