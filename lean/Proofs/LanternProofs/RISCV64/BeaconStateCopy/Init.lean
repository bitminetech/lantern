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



theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ b t, (backend e m a).row b 8 a.fixed t ∧ Stable m a b ∧
    (a.fixed ≤ a.capacity → Moved m b (a.state+8) (a.out+8) (a.fixed-8)) ∧
    (backend e m a).segment s t (opening a .riscv64) := by
  intro s hs
  obtain ⟨s0,⟨h0,r0,r1,r2,r3,r4,mem⟩,p0⟩ := openTable ha he hs
  have hf0 : a.fixed < cap := he.layout.fixedEq ▸ SaturatingSub.u64At_lt m a.table
  obtain ⟨u20,s20,h20,p16,v16,k16,m16⟩ := loadInputSpan ha he h0 (by decide) (by decide) 14 12 0 (by decide) (tailWide (by decide) (by decide)) (decode16 _ _ h0.ready.board)
    (header he) he.layout.sizeAligned (by rw [r2];exact BitVec.add_zero _) a.capacity he.capacity
  by_cases fits : a.fixed ≤ a.capacity
  · rw [opening,ite_eq_left fits]
    obtain ⟨u24,s24,h24,p20,k20,m20⟩ := jumpStep h20 (by decide) (by decide) (br 14 5 24 .BLTU) (tailWide (by decide) (by decide)) (decode20 _ _ h20.ready.board)
      (lantern_store_size.retireBltu _ _ h20.ready.agree h20.ready.board 14 5 (24) (by apply addrEven; change (s20.pc + addr 24).toNat%2 = 0;rw [h20.ready.pc,BitVec.add_assoc,addrPlus,pcNat h20.ready.code (by decide)];have := h20.ready.code.aligned;omega)) 24 rfl (by
        change (if decide ((s20.reg 14).toNat < (s20.reg 5).toNat) then ({s20 with pc := s20.pc + (24 : Addr)} : CPU) else cpuAdvance s20 4) = _
        simp only [decide_eq_false (show ¬(s20.reg 14).toNat < (s20.reg 5).toNat by rw [v16,((k16 5 (by decide)).trans r4),addrNat (capLt he),addrNat (hf0)];exact Nat.not_lt.mpr fits),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s20.pc + 4#64 = e.base + addr 24 := advanceAt h20.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    obtain ⟨u28,s28,h28,p24,v24,k24,m24⟩ := writeReg h24 (by decide) (by decide) (addi 7 0 0) (tailWide (by decide) (by decide)) (decode24 _ _ h24.ready.board)
      (lantern_store_size.retireAddi _ _ h24.ready.agree h24.ready.board _ _ _) rfl 7 (by decide) (addr 0) (rfl) rfl
    obtain ⟨u32,s32,h32,p28,v28,k28,m28⟩ := writeReg h28 (by decide) (by decide) (addi 15 10 8) (tailWide (by decide) (by decide)) (decode28 _ _ h28.ready.board)
      (lantern_store_size.retireAddi _ _ h28.ready.agree h28.ready.board _ _ _) rfl 15 (by decide) (addr (a.state+8)) (by
        change cpuPut (cpuAdvance s28 4) 15 (s28.reg 10 + addr 8) = _
        rw [((k24 10 (by decide)).trans ((k20 10).trans ((k16 10 (by decide)).trans r0)))];exact congrArg (cpuPut (cpuAdvance s28 4) 15) (addrPlus _ 8)) rfl
    obtain ⟨u36,s36,h36,p32,v32,k32,m32⟩ := writeReg h32 (by decide) (by decide) (addi 16 12 8) (tailWide (by decide) (by decide)) (decode32 _ _ h32.ready.board)
      (lantern_store_size.retireAddi _ _ h32.ready.agree h32.ready.board _ _ _) rfl 16 (by decide) (addr (a.out+8)) (by
        change cpuPut (cpuAdvance s32 4) 16 (s32.reg 12 + addr 8) = _
        rw [((k28 12 (by decide)).trans ((k24 12 (by decide)).trans ((k20 12).trans ((k16 12 (by decide)).trans r2))))];exact congrArg (cpuPut (cpuAdvance s32 4) 16) (addrPlus _ 8)) rfl
    obtain ⟨u40,s40,h40,p36,v36,k36,m36⟩ := writeReg h36 (by decide) (by decide) (addi 17 5 4088) (tailWide (by decide) (by decide)) (decode36 _ _ h36.ready.board)
      (lantern_store_size.retireAddi _ _ h36.ready.agree h36.ready.board _ _ _) rfl 17 (by decide) (addr (a.fixed-8)) (by
        change cpuPut (cpuAdvance s36 4) 17 (s36.reg 5 + (-addr 8)) = _
        rw [((k32 5 (by decide)).trans ((k28 5 (by decide)).trans ((k24 5 (by decide)).trans ((k20 5).trans ((k16 5 (by decide)).trans r4))))),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s36 4) 17) (addrMinus (fixed a).1)) rfl
    obtain ⟨u168,s168,h168,p40,k40,m40⟩ := jumpStep h40 (by decide) (by decide) (jump (128)) (tailWide (by decide) (by decide)) (decode40 _ _ h40.ready.board)
      (ProduceInSlashing.retireJump _ _ h40.ready.agree h40.ready.board (128) (by decide) (h40.ready.even (by decide) (by decide))) 168 rfl (by
        change (({s40 with pc := s40.pc + (128 : Addr)} : CPU)) = _
        rw [h40.ready.pc,BitVec.add_assoc];rfl) rfl
    obtain ⟨uf,sf,hf,pf,mf,kf⟩ := runCopy ha he (moveFixed he fits) h168 ⟨((k40 15).trans ((k36 15 (by decide)).trans ((k32 15 (by decide)).trans v28))),
          ((k40 16).trans ((k36 16 (by decide)).trans v32)),
          ((k40 17).trans v36)⟩ ((k40 7).trans ((k36 7 (by decide)).trans ((k32 7 (by decide)).trans ((k28 7 (by decide)).trans v24)))) (by decide)
    rw [ite_eq_left rfl] at hf
    rw [((m40.trans (m36.trans (m32.trans (m28.trans (m24.trans (m20.trans m16)))))).trans mem)] at mf
    exact ⟨_,⟨uf,sf⟩,⟨hf,(kf.r10.trans ((k40 10).trans ((k36 10 (by decide)).trans ((k32 10 (by decide)).trans ((k28 10 (by decide)).trans ((k24 10 (by decide)).trans ((k20 10).trans ((k16 10 (by decide)).trans r0)))))))),
          (kf.r11.trans ((k40 11).trans ((k36 11 (by decide)).trans ((k32 11 (by decide)).trans ((k28 11 (by decide)).trans ((k24 11 (by decide)).trans ((k20 11).trans ((k16 11 (by decide)).trans r1)))))))),
          (kf.r12.trans ((k40 12).trans ((k36 12 (by decide)).trans ((k32 12 (by decide)).trans ((k28 12 (by decide)).trans ((k24 12 (by decide)).trans ((k20 12).trans ((k16 12 (by decide)).trans r2)))))))),
          (kf.r13.trans ((k40 13).trans ((k36 13 (by decide)).trans ((k32 13 (by decide)).trans ((k28 13 (by decide)).trans ((k24 13 (by decide)).trans ((k20 13).trans ((k16 13 (by decide)).trans r3)))))))),
          (kf.r5.trans ((k40 5).trans ((k36 5 (by decide)).trans ((k32 5 (by decide)).trans ((k28 5 (by decide)).trans ((k24 5 (by decide)).trans ((k20 5).trans ((k16 5 (by decide)).trans r4)))))))),rfl⟩,
      Stable.move (fun _ _ => rfl) (moveFixed he fits) mf,fun _ => mf,p0.join (p16.join (p20.join (p24.join (p28.join (p32.join (p36.join (p40.join pf)))))))⟩
  · rw [opening,ite_eq_right fits]
    obtain ⟨u44,s44,h44,p20,k20,m20⟩ := jumpStep h20 (by decide) (by decide) (br 14 5 24 .BLTU) (tailWide (by decide) (by decide)) (decode20 _ _ h20.ready.board)
      (lantern_store_size.retireBltu _ _ h20.ready.agree h20.ready.board 14 5 (24) (by apply addrEven; change (s20.pc + addr 24).toNat%2 = 0;rw [h20.ready.pc,BitVec.add_assoc,addrPlus,pcNat h20.ready.code (by decide)];have := h20.ready.code.aligned;omega)) 44 rfl (by
        change (if decide ((s20.reg 14).toNat < (s20.reg 5).toNat) then ({s20 with pc := s20.pc + (24 : Addr)} : CPU) else cpuAdvance s20 4) = _
        simp only [decide_eq_true (show (s20.reg 14).toNat < (s20.reg 5).toNat by rw [v16,((k16 5 (by decide)).trans r4),addrNat (capLt he),addrNat (hf0)];exact Nat.lt_of_not_ge fits),ite_true,ite_false,Bool.false_eq_true]
        rw [h20.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨m,⟨u44,s44⟩,⟨h44,((k20 10).trans ((k16 10 (by decide)).trans r0)),
          ((k20 11).trans ((k16 11 (by decide)).trans r1)),
          ((k20 12).trans ((k16 12 (by decide)).trans r2)),
          ((k20 13).trans ((k16 13 (by decide)).trans r3)),
          ((k20 5).trans ((k16 5 (by decide)).trans r4)),((m20.trans m16).trans mem)⟩,fun _ _ => rfl,
      fun ok => (fits ok).elim,p0.join (p16.join p20)⟩

end Lantern.Proofs.RISCV64.BeaconStateCopy
