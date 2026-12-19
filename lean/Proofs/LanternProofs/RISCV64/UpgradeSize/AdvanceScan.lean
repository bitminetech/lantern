import LanternProofs.RISCV64.UpgradeSize.Select

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

theorem blockAdvanceScan (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n pos}, (backend e m a).advanceAt pos i (n+1) s →
    ∃ t, (backend e m a).scan pos (i+1) n t ∧ (backend e m a).segment s t (scanNext .riscv64 a) := by
  intro s i n pos hs
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  by_cases hz : a.other = 0
  · simp only [scanNext,ite_eq_left hz]
    rw [ite_eq_left hz] at cur
    let s264 := s.cpu
    let u264 := s.sail
    have h264 := cur
    have next : addr (a.item i) + addr 192 = addr (a.item (i+1)) := by
      rw [addrPlus,Args.item,Args.item,Nat.succ_mul,Nat.add_assoc,Args.stride,ite_eq_left hz]
    have sub : addr (n+1) - addr 1 = addr n := by rw [← addrPlus,BitVec.add_sub_cancel]
    obtain ⟨u268,s268,h268,p264,v264,k264,m264⟩ := writeReg h264 (by decide) (by decide) (addi 29 29 192) (tailWide (by decide) (by decide)) (decode264 _ _ h264.ready.board)
      (lantern_store_size.retireAddi _ _ h264.ready.agree h264.ready.board _ _ _) rfl 29 (by decide) (addr (a.item (i+1))) (by
        change cpuPut (cpuAdvance s264 4) 29 (s264.reg 29 + addr 192) = _
        rw [arg2];exact congrArg (cpuPut (cpuAdvance s264 4) 29) (next)) rfl
    obtain ⟨u272,s272,h272,p268,v268,k268,m268⟩ := writeReg h268 (by decide) (by decide) (addi 28 28 4095) (tailWide (by decide) (by decide)) (decode268 _ _ h268.ready.board)
      (lantern_store_size.retireAddi _ _ h268.ready.agree h268.ready.board _ _ _) rfl 28 (by decide) (addr (n)) (by
        change cpuPut (cpuAdvance s268 4) 28 (s268.reg 28 + (-addr 1)) = _
        rw [((k264 28 (by decide)).trans arg3),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s268 4) 28) (sub)) rfl
    obtain ⟨u236,s236,h236,p272,k272,m272⟩ := jumpStep h272 (by decide) (by decide) (jump (-36)) (tailWide (by decide) (by decide)) (decode272 _ _ h272.ready.board)
      (ProduceInSlashing.retireJump _ _ h272.ready.agree h272.ready.board (-36) (by decide) (h272.ready.even (by decide) (by decide))) 236 rfl (by
        change (({s272 with pc := s272.pc + (-36 : Addr)} : CPU)) = _
        rw [h272.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u236,s236⟩,⟨by rw [ite_eq_left hz];exact h236,
        ((k272 12).trans ((k268 12 (by decide)).trans ((k264 12 (by decide)).trans arg0))),
        ((k272 5).trans ((k268 5 (by decide)).trans ((k264 5 (by decide)).trans arg1))),
        ((k272 29).trans ((k268 29 (by decide)).trans v264)),
        ((k272 28).trans v268),
        (fun ne => False.elim (ne hz)),
        (fun ne => False.elim (ne hz)),
        ((m272.trans (m268.trans m264))).trans mem⟩,
      (p264.join (p268.join p272))⟩
  · simp only [scanNext,ite_eq_right hz]
    rw [ite_eq_right hz] at cur
    let s220 := s.cpu
    let u220 := s.sail
    have h220 := cur
    have next : addr (a.item i) + addr 128 = addr (a.item (i+1)) := by
      rw [addrPlus,Args.item,Args.item,Nat.succ_mul,Nat.add_assoc,Args.stride,ite_eq_right hz]
    have sub : addr (n+1) - addr 1 = addr n := by rw [← addrPlus,BitVec.add_sub_cancel]
    have nextPay : addr (a.pay i) + addr 8 = addr (a.pay (i+1)) := by rw [addrPlus,Args.pay,Args.pay,Nat.succ_mul,Nat.add_assoc]
    obtain ⟨u224,s224,h224,p220,v220,k220,m220⟩ := writeReg h220 (by decide) (by decide) (addi 29 29 128) (tailWide (by decide) (by decide)) (decode220 _ _ h220.ready.board)
      (lantern_store_size.retireAddi _ _ h220.ready.agree h220.ready.board _ _ _) rfl 29 (by decide) (addr (a.item (i+1))) (by
        change cpuPut (cpuAdvance s220 4) 29 (s220.reg 29 + addr 128) = _
        rw [arg2];exact congrArg (cpuPut (cpuAdvance s220 4) 29) (next)) rfl
    obtain ⟨u228,s228,h228,p224,v224,k224,m224⟩ := writeReg h224 (by decide) (by decide) (addi 6 6 8) (tailWide (by decide) (by decide)) (decode224 _ _ h224.ready.board)
      (lantern_store_size.retireAddi _ _ h224.ready.agree h224.ready.board _ _ _) rfl 6 (by decide) (addr (a.pay (i+1))) (by
        change cpuPut (cpuAdvance s224 4) 6 (s224.reg 6 + addr 8) = _
        rw [((k220 6 (by decide)).trans (arg4 hz))];exact congrArg (cpuPut (cpuAdvance s224 4) 6) (nextPay)) rfl
    obtain ⟨u232,s232,h232,p228,v228,k228,m228⟩ := writeReg h228 (by decide) (by decide) (addi 28 28 4095) (tailWide (by decide) (by decide)) (decode228 _ _ h228.ready.board)
      (lantern_store_size.retireAddi _ _ h228.ready.agree h228.ready.board _ _ _) rfl 28 (by decide) (addr (n)) (by
        change cpuPut (cpuAdvance s228 4) 28 (s228.reg 28 + (-addr 1)) = _
        rw [((k224 28 (by decide)).trans ((k220 28 (by decide)).trans arg3)),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s228 4) 28) (sub)) rfl
    obtain ⟨u172,s172,h172,p232,k232,m232⟩ := jumpStep h232 (by decide) (by decide) (jump (-60)) (tailWide (by decide) (by decide)) (decode232 _ _ h232.ready.board)
      (ProduceInSlashing.retireJump _ _ h232.ready.agree h232.ready.board (-60) (by decide) (h232.ready.even (by decide) (by decide))) 172 rfl (by
        change (({s232 with pc := s232.pc + (-60 : Addr)} : CPU)) = _
        rw [h232.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u172,s172⟩,⟨by rw [ite_eq_right hz];exact h172,
        ((k232 12).trans ((k228 12 (by decide)).trans ((k224 12 (by decide)).trans ((k220 12 (by decide)).trans arg0)))),
        ((k232 5).trans ((k228 5 (by decide)).trans ((k224 5 (by decide)).trans ((k220 5 (by decide)).trans arg1)))),
        ((k232 29).trans ((k228 29 (by decide)).trans ((k224 29 (by decide)).trans v220))),
        ((k232 28).trans v228),
        (fun _ => ((k232 6).trans ((k228 6 (by decide)).trans v224))),
        (fun _ => ((k232 16).trans ((k228 16 (by decide)).trans ((k224 16 (by decide)).trans ((k220 16 (by decide)).trans (arg5 hz)))))),
        ((m232.trans (m228.trans (m224.trans m220)))).trans mem⟩,
      (p220.join (p224.join (p228.join p232)))⟩

end Lantern.Proofs.RISCV64.UpgradeSize
