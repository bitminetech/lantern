import LanternProofs.RISCV64.NodeDbEnvelope.Word

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeDbEnvelope

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 110000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i n k : Nat} {bs : List Byte}


def rowLog (e : Env) (a : Args) :=
  quiet e 24 :: quiet e 28 :: quiet e 32 :: readLog e 36 (a.table+24) :: quiet e 40 :: quiet e 44 :: readLog e 48 (a.row+96) :: wordLog e a

theorem readRow (he : Entry m a) (ha : admitted e m a)
    (h : Ready e 24 u s) (orig : s.mem = m) (dst : s.reg 12 = addr a.out)
    (tab : s.reg 10 = addr a.table)
    (queryVal : s.reg 6 = addr a.slot) (firstVal : s.reg 7 = addr a.first)
    (live : a.live) : Runs e m a u s (rowLog e a) := by
  have header := he.header
  obtain ⟨room,aligned,_⟩ := he.inside live
  refine applyStep h (alu 28 6 7 .SUB) (by decide) (by decide) (by decide) (decode24 _ h.board)
    (retireSub _ _ h.agree h.board _ _ _) rfl 28 (addr (a.slot-a.first)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s 4) 28 (s.reg 6 - s.reg 7) = _;rw [queryVal,firstVal,minusNat _ _ live.1]
  intro u1 s1 h1 mem1 val1 keep1
  refine applyStep h1 (addi 29 0 104) (by decide) (by decide) (by decide) (decode28 _ h1.board)
    (retireAddi _ _ h1.agree h1.board _ _ _) rfl 29 (104) (by decide) ?_ [] rfl _ ?_
  · rfl
  intro u2 s2 h2 mem2 val2 keep2
  refine applyStep h2 (mulInst) (by decide) (by decide) (by decide) (decode32 _ h2.board)
    (retireProduct _ _ h2.agree h2.board) rfl 28 (addr ((a.slot-a.first)*104)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s2 4) 28 (mult_to_bits_half .Signed .Signed (s2.reg 28) (s2.reg 29) .Low) = _
    rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,show s2.reg 28 = _ from ((keep2 28 (by decide)).trans val1),show s2.reg 29 = _ from val2];unfold addr;rw [BitVec.ofNat_mul];rfl
  intro u3 s3 h3 mem3 val3 keep3
  have ptr3 : s3.reg 10 + 24#64 = addr (a.table+24) := by
    rw [show s3.reg 10 = _ from ((keep3 10 (by decide)).trans ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans tab))),← show addr 24 = 24#64 from rfl,← BitVec.ofNat_add]
  obtain ⟨w36,f36,H36⟩ := read ha h3 (by decide) (by decide) 10 a.table a.extent 24 a.slots
    (by rw [mem3.trans (mem2.trans (mem1.trans (orig)))];exact he.slotsEq) he.tableFit
    (by have al := he.tableAligned;omega) ha.2.2.1 (fun _ hw => .inl hw)
    7 (by omega) 24 (by change s3.reg 10 + 24#64 = _;exact ptr3)
    (by decide) (by decide) (decode36 _ h3.board)
  have transfer36 (tail : Trail) (next : ∀ w t, Ready e 40 w t → t.mem = s3.mem →
      t.reg 7 = addr a.slots → (∀ r, r ≠ 7 → t.reg r = s3.reg r) → Play e m a w t tail) :
      Play e m a u3 s3 (readLog e 36 (a.table+24)::tail) := by
    exact f36.pre (next _ _ H36 (by rw [cpuPut_mem];rfl)
      (putSelf _ _ _ _ (by decide)) (fun r => putOther _ _ _ r _))
  refine transfer36 _ ?_
  intro u4 s4 h4 mem4 val4 keep4
  refine applyStep h4 (alu 7 10 7 .ADD) (by decide) (by decide) (by decide) (decode40 _ h4.board)
    (retireAdd _ _ h4.agree h4.board _ _ _) rfl 7 (addr (a.table+a.slots)) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s4 4) 7 (s4.reg 10 + s4.reg 7) = _;rw [show s4.reg 10 = _ from ((keep4 10 (by decide)).trans ((keep3 10 (by decide)).trans ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans tab)))),show s4.reg 7 = _ from val4,← BitVec.ofNat_add]
  intro u5 s5 h5 mem5 val5 keep5
  refine applyStep h5 (alu 7 7 28 .ADD) (by decide) (by decide) (by decide) (decode44 _ h5.board)
    (retireAdd _ _ h5.agree h5.board _ _ _) rfl 7 (addr a.row) (by decide) ?_ [] rfl _ ?_
  · change cpuPut (cpuAdvance s5 4) 7 (s5.reg 7 + s5.reg 28) = _;rw [show s5.reg 7 = _ from val5,show s5.reg 28 = _ from ((keep5 28 (by decide)).trans ((keep4 28 (by decide)).trans val3)),← BitVec.ofNat_add,Nat.add_assoc];rfl
  intro u6 s6 h6 mem6 val6 keep6
  have ptr6 : s6.reg 7 + 96#64 = addr (a.row+96) := by
    rw [show s6.reg 7 = _ from val6,← show addr 96 = 96#64 from rfl,← BitVec.ofNat_add]
  have rowAddr : a.row+96 = a.table+(a.off+96) := Nat.add_assoc _ _ _
  obtain ⟨w48,f48,H48⟩ := read ha h6 (by decide) (by decide) 7 a.table a.extent (a.off+96) a.value
    (by rw [mem6.trans (mem5.trans (mem4.trans (mem3.trans (mem2.trans (mem1.trans (orig)))))),← rowAddr];exact he.valueEq live) he.tableFit
    (by have al := he.tableAligned;omega) ha.2.2.1 (fun _ hw => .inl hw)
    5 (by omega) 96 (by change s6.reg 7 + 96#64 = _;rw [← rowAddr];exact ptr6)
    (by decide) (by decide) (decode48 _ h6.board)
  have transfer48 (tail : Trail) (next : ∀ w t, Ready e 52 w t → t.mem = s6.mem →
      t.reg 5 = addr a.value → (∀ r, r ≠ 5 → t.reg r = s6.reg r) → Play e m a w t tail) :
      Play e m a u6 s6 (readLog e 48 (a.row+96)::tail) := by
    rw [rowAddr]
    exact f48.pre (next _ _ H48 (by rw [cpuPut_mem];rfl)
      (putSelf _ _ _ _ (by decide)) (fun r => putOther _ _ _ r _))
  refine transfer48 _ ?_
  intro u7 s7 h7 mem7 val7 keep7
  exact selectWord he ha h7 (mem7.trans (mem6.trans (mem5.trans (mem4.trans (mem3.trans (mem2.trans (mem1.trans (orig)))))))) ((keep7 12 (by decide)).trans ((keep6 12 (by decide)).trans ((keep5 12 (by decide)).trans ((keep4 12 (by decide)).trans ((keep3 12 (by decide)).trans ((keep2 12 (by decide)).trans ((keep1 12 (by decide)).trans dst))))))) ((keep7 6 (by decide)).trans ((keep6 6 (by decide)).trans ((keep5 6 (by decide)).trans ((keep4 6 (by decide)).trans ((keep3 6 (by decide)).trans ((keep2 6 (by decide)).trans ((keep1 6 (by decide)).trans queryVal))))))) val7 live

end Lantern.Proofs.RISCV64.NodeDbEnvelope
