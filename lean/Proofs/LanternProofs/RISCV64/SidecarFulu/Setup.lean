import LanternProofs.RISCV64.SidecarFulu.Finish
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

open Lantern.RISCV64.lantern_get_total_active_balance (iAuipc iJalr)
structure ArgsKept (a : Args) (s : CPU) : Prop where
  side : s.reg 9 = addr a.sidecar
  source : s.reg 18 = addr a.source
  out : s.reg 19 = addr a.out

structure State (g : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (u : SailMachine)
    (s : CPU) (i : Nat) : Prop extends Ready g e m a l u s i, ArgsKept a s where
  clear : HoldsU64 s.mem a.out 0

theorem State.move {r : Reg} {j : Nat} (p : State g e m a l u s i)
    (q : Ready g e m a l w t j) (chg : Plain s t r) (h9 : 9 ≠ r) (h18 : 18 ≠ r) (h19 : 19 ≠ r) :
    State g e m a l w t j :=
  ⟨q,⟨(chg.2 _ h9).trans p.side,(chg.2 _ h18).trans p.source,(chg.2 _ h19).trans p.out⟩,
    by rw [chg.1];exact p.clear⟩

theorem State.same {j : Nat} (p : State g e m a l u s i)
    (q : Ready g e m a l w t j) (mem : t.mem = s.mem) (regs : ∀ r, t.reg r = s.reg r) :
    State g e m a l w t j :=
  ⟨q,⟨(regs _).trans p.side,(regs _).trans p.source,(regs _).trans p.out⟩,
    by rw [mem];exact p.clear⟩

def beforeTrace (e : Env) (a : Args) := startTrace e ++ [tick e 24, tick e 26, tick e 28, tick e 30 [⟨true,addr a.out,8⟩]]
theorem before (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) :
    ∃ u s, State g e m a l u s 34 ∧ Segment e.sail e.cpu u s (beforeTrace e a) := by
  obtain ⟨u24,s24,p24,side,src,out,c0⟩ := start h v
  change s24.reg 10 = _ at side
  change s24.reg 11 = _ at src
  change s24.reg 12 = _ at out
  obtain ⟨u26,s26,p26,r26,x26,c24⟩ := run24 p24
  obtain ⟨u28,s28,p28,r28,x28,c26⟩ := run26 p26
  obtain ⟨u30,s30,p30,r30,x30,c28⟩ := run28 p28

  have dest : s30.reg 19 = addr a.out := by rw [x30,r28.2 _ (by decide),r26.2 _ (by decide),out]
  obtain ⟨u34,s34,p34,clear,r34,c30⟩ := storeOutput h v he p30 dest 0 (go30 p30)
  refine ⟨u34,s34,⟨p34,⟨?_,?_,(r34 _).trans dest⟩,clear⟩,c0.join (c24.join (c26.join (c28.join (c30))))⟩
  · rw [r34,r30.2 _ (by decide),r28.2 _ (by decide),x26,side]
  · rw [r34,r30.2 _ (by decide),x28,r26.2 _ (by decide),src]

def setupTrace (e : Env) (a : Args) := [tick e 54 [⟨false,addr (a.sidecar+64),8⟩], tick e 58, tick e 62 [⟨true,addr (buf e),8⟩], tick e 64, tick e 66, tick e 68, tick e 70]

theorem setup (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    {u54 : SailMachine} {s54 : CPU} (p : State g e m a l u54 s54 54) :
    ∃ u s, State g e m a l u s 74 ∧ u64At s.mem (buf e) = epoch m a ∧
      s.reg 10 = addr (buf e) ∧ s.reg 11 = addr a.source ∧ s.reg 12 = addr (buf e+8) ∧
      s.reg 1#5 + l.lo.signExtend 64 = l.callee ∧ Segment u54 s54 u s (setupTrace e a) := by
  have p54 := p.toReady
  obtain ⟨u58,s58,p58,r58,x58,c54⟩ := run54 h v he hf p54 p.side
  obtain ⟨u62,s62,p62,r62,x62,c58⟩ := run58 h p58 x58

  obtain ⟨u64,s64,p64,ep,mem64,r64,c62⟩ := run62 h v p62 x62
  obtain ⟨u66,s66,p66,r66,x66,c64⟩ := run64 p64
  obtain ⟨u68,s68,p68,r68,x68,c66⟩ := run66 p66
  obtain ⟨u70,s70,p70,r70,x70,c68⟩ := run68 p68

  obtain ⟨u74,s74,p74,r74,x74,c70⟩ := p70.put (upperStep p70)
    (r := 1#5) (by decide) (by decide) (by decide) 4
    (s70.pc + (l.hi +++ 0#12).signExtend 64) rfl [] rfl
  refine ⟨u74,s74,⟨p74,⟨?_,?_,?_⟩,?_⟩,?_,?_,?_,?_,?_,c54.join (c58.join (c62.join (c64.join (c66.join (c68.join (c70))))))⟩
  · rw [r74.2 9 (by decide),r70.2 9 (by decide),r68.2 9 (by decide),r66.2 9 (by decide),r64 9,r62.2 9 (by decide),r58.2 9 (by decide),p.side]
  · rw [r74.2 18 (by decide),r70.2 18 (by decide),r68.2 18 (by decide),r66.2 18 (by decide),r64 18,r62.2 18 (by decide),r58.2 18 (by decide),p.source]
  · rw [r74.2 19 (by decide),r70.2 19 (by decide),r68.2 19 (by decide),r66.2 19 (by decide),r64 19,r62.2 19 (by decide),r58.2 19 (by decide),p.out]

  · rw [r74.1,r70.1,r68.1,r66.1]
    refine ⟨p.clear.1,?_⟩
    refine Eq.trans (u64_same (off := 0) he.outFit ?_ (by decide)) p.clear.2
    intro q hq
    rw [mem64 q (fun ns => (v.stackApart _ ((frameStack v q).mp ns)).2.2 hq),r62.1,r58.1]
  · rw [r74.1,r70.1,r68.1,r66.1,ep]
  · rw [r74.2 _ (by decide),r70.2 _ (by decide),r68.2 _ (by decide),x66];exact p64.sp
  · rw [r74.2 _ (by decide),r70.2 _ (by decide),x68,r66.2 _ (by decide),r64,
      r62.2 _ (by decide),r58.2 _ (by decide),p.source]
  · rw [r74.2 _ (by decide),x70]
  · rw [x74,p70.pc,BuilderPaymentQuorum.signExtend_auipc_shift];exact h.reachable

end Lantern.Proofs.RISCV64.SidecarFulu
