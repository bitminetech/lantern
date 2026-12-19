import LanternProofs.RISCV64.BeaconStateCopy.Tail
import LanternProofs.StateRelocationChunk
import LanternProofs.RISCV64.BeaconStateCopy.Copy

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

private theorem wrapEven {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



theorem blockReport (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos}, Stable m a b → Cursor m a.plan h [] → pos < cap →
      (backend e m a).row b h pos s → ∃ t, (backend e m a).done (status pos a.capacity) t ∧
      (backend e m a).mem t = b ∧ (backend e m a).segment s t
        (Lantern.Proofs.BeaconStateCopy.fetch a h .riscv64 ++ Lantern.Proofs.BeaconStateCopy.report a pos .riscv64) := by
  intro b s h pos _stable cur hp hs
  obtain ⟨h0,r0,r1,r2,r3,r4,mem⟩ := hs
  obtain ⟨u48,s48,h48,p44,v44,k44,m44⟩ := loadInput ha he h0 (by decide) (by decide) 6 13 0 (by decide) (tailWide (by decide) (by decide)) (decode44 _ _ h0.ready.board)
    (cur.firstWord he.layout) (by rw [r3];exact BitVec.add_zero _) 0 cur.stop
  obtain ⟨u368,s368,h368,p48,k48,m48⟩ := jumpStep h48 (by decide) (by decide) (br 6 0 320 .BEQ) (tailWide (by decide) (by decide)) (decode48 _ _ h48.ready.board)
    (ProduceInSlashing.retireBeq _ _ h48.ready.agree h48.ready.board 6 0 (320) (by decide) (h48.ready.even (by decide) (by decide))) 368 rfl (by
      change (if decide (s48.reg 6 = s48.reg 0) then ({s48 with pc := s48.pc + (320 : Addr)} : CPU) else cpuAdvance s48 4) = _
      simp only [decide_eq_true (show s48.reg 6 = s48.reg 0 by rw [show s48.reg 0 = (0 : Addr) from rfl];exact v44),ite_true,ite_false,Bool.false_eq_true]
      rw [h48.ready.pc,BitVec.add_assoc];rfl) rfl
  obtain ⟨u372,s372,h372,p368,v368,k368,m368⟩ := loadInputSpan ha he h368 (by decide) (by decide) 14 12 0 (by decide) (tailWide (by decide) (by decide)) (decode368 _ _ h368.ready.board)
    (header he) he.layout.sizeAligned (by rw [((k48 12).trans ((k44 12 (by decide)).trans r2))];exact BitVec.add_zero _) a.capacity he.capacity
  by_cases fits : pos ≤ a.capacity
  · rw [status,ite_eq_right (Nat.not_le.mpr hp),ite_eq_right (Nat.not_lt.mpr fits),Lantern.Proofs.BeaconStateCopy.report,ite_eq_left fits]
    obtain ⟨u376,s376,h376,p372,k372,m372⟩ := jumpStep h372 (by decide) (by decide) (br 14 5 12 .BLTU) (tailWide (by decide) (by decide)) (decode372 _ _ h372.ready.board)
      (lantern_store_size.retireBltu _ _ h372.ready.agree h372.ready.board 14 5 (12) (by apply addrEven; change (s372.pc + addr 12).toNat%2 = 0;rw [h372.ready.pc,BitVec.add_assoc,addrPlus,pcNat h372.ready.code (by decide)];have := h372.ready.code.aligned;omega)) 376 rfl (by
        change (if decide ((s372.reg 14).toNat < (s372.reg 5).toNat) then ({s372 with pc := s372.pc + (12 : Addr)} : CPU) else cpuAdvance s372 4) = _
        simp only [decide_eq_false (show ¬(s372.reg 14).toNat < (s372.reg 5).toNat by rw [v368,((k368 5 (by decide)).trans ((k48 5).trans ((k44 5 (by decide)).trans r4))),addrNat (capLt he),addrNat (hp)];exact Nat.not_lt.mpr fits),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s372.pc + 4#64 = e.base + addr 376 := advanceAt h372.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    obtain ⟨u380,s380,h380,p376,v376,k376,m376⟩ := writeReg h376 (by decide) (by decide) (addi 10 0 0) (tailWide (by decide) (by decide)) (decode376 _ _ h376.ready.board)
      (lantern_store_size.retireAddi _ _ h376.ready.agree h376.ready.board _ _ _) rfl 10 (by decide) (addr 0) (rfl) rfl
    exact ⟨⟨u380,s380⟩,⟨h380,v376⟩,((m376.trans (m372.trans (m368.trans (m48.trans m44)))).trans mem),(p44.join (p48.join (p368.join (p372.join p376))))⟩
  · rw [status,ite_eq_right (Nat.not_le.mpr hp),ite_eq_left (Nat.lt_of_not_ge fits),Lantern.Proofs.BeaconStateCopy.report,ite_eq_right fits]
    obtain ⟨u384,s384,h384,p372,k372,m372⟩ := jumpStep h372 (by decide) (by decide) (br 14 5 12 .BLTU) (tailWide (by decide) (by decide)) (decode372 _ _ h372.ready.board)
      (lantern_store_size.retireBltu _ _ h372.ready.agree h372.ready.board 14 5 (12) (by apply addrEven; change (s372.pc + addr 12).toNat%2 = 0;rw [h372.ready.pc,BitVec.add_assoc,addrPlus,pcNat h372.ready.code (by decide)];have := h372.ready.code.aligned;omega)) 384 rfl (by
        change (if decide ((s372.reg 14).toNat < (s372.reg 5).toNat) then ({s372 with pc := s372.pc + (12 : Addr)} : CPU) else cpuAdvance s372 4) = _
        simp only [decide_eq_true (show (s372.reg 14).toNat < (s372.reg 5).toNat by rw [v368,((k368 5 (by decide)).trans ((k48 5).trans ((k44 5 (by decide)).trans r4))),addrNat (capLt he),addrNat (hp)];exact Nat.lt_of_not_ge fits),ite_true,ite_false,Bool.false_eq_true]
        rw [h372.ready.pc,BitVec.add_assoc];rfl) rfl
    obtain ⟨u388,s388,h388,p384,v384,k384,m384⟩ := writeReg h384 (by decide) (by decide) (addi 10 0 1) (tailWide (by decide) (by decide)) (decode384 _ _ h384.ready.board)
      (lantern_store_size.retireAddi _ _ h384.ready.agree h384.ready.board _ _ _) rfl 10 (by decide) (addr 1) (rfl) rfl
    exact ⟨⟨u388,s388⟩,⟨h388,v384⟩,((m384.trans (m372.trans (m368.trans (m48.trans m44)))).trans mem),(p44.join (p48.join (p368.join (p372.join p384))))⟩

theorem blockError (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s}, Stable m a b → (backend e m a).failed b s →
      ∃ t, (backend e m a).done Status.INVALID_OVERFLOW t ∧ (backend e m a).mem t = b ∧
        (backend e m a).segment s t (overflow .riscv64) := by
  intro b s _stable hs
  obtain ⟨h0,mem⟩ := hs
  obtain ⟨u396,s396,h396,p392,v392,k392,m392⟩ := writeReg h0 (by decide) (by decide) (addi 10 0 4) (tailWide (by decide) (by decide)) (decode392 _ _ h0.ready.board)
    (lantern_store_size.retireAddi _ _ h0.ready.agree h0.ready.board _ _ _) rfl 10 (by decide) (addr 4) (rfl) rfl
  exact ⟨⟨u396,s396⟩,⟨h396,v392⟩,(m392.trans mem),p392⟩

end Lantern.Proofs.RISCV64.BeaconStateCopy
