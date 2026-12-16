import LanternProofs.RISCV64.NodeDbEnvelope.Row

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


def stopLog (e : Env) (a : Args) :=
  readLog e 16 (a.table+16) :: quiet e 20 :: if a.stop ≤ a.slot then finishLog e a else rowLog e a

theorem checkStop (he : Entry m a) (ha : admitted e m a)
    (h : Ready e 16 u s) (orig : s.mem = m) (dst : s.reg 12 = addr a.out)
    (tab : s.reg 10 = addr a.table)
    (queryVal : s.reg 6 = addr a.slot) (firstVal : s.reg 7 = addr a.first)
    (zero : s.reg 5 = addr 0) (ok : ¬ a.slot < a.first) :
    Runs e m a u s (stopLog e a) := by
  have bounds := he.bounds
  have header := he.header
  unfold stopLog
  have ptr0 : s.reg 10 + 16#64 = addr (a.table+16) := by
    rw [show s.reg 10 = _ from tab,← show addr 16 = 16#64 from rfl,← BitVec.ofNat_add]
  obtain ⟨w16,f16,H16⟩ := read ha h (by decide) (by decide) 10 a.table a.extent 16 a.stop
    (by rw [orig];exact he.stopEq) he.tableFit
    (by have al := he.tableAligned;omega) ha.2.2.1 (fun _ hw => .inl hw)
    28 (by omega) 16 (by change s.reg 10 + 16#64 = _;exact ptr0)
    (by decide) (by decide) (decode16 _ h.board)
  have transfer16 (tail : Trail) (next : ∀ w t, Ready e 20 w t → t.mem = s.mem →
      t.reg 28 = addr a.stop → (∀ r, r ≠ 28 → t.reg r = s.reg r) → Play e m a w t tail) :
      Play e m a u s (readLog e 16 (a.table+16)::tail) := by
    exact f16.pre (next _ _ H16 (by rw [cpuPut_mem];rfl)
      (putSelf _ _ _ _ (by decide)) (fun r => putOther _ _ _ r _))
  refine transfer16 _ ?_
  intro u1 s1 h1 mem1 val1 keep1
  refine pastEnd h1 a.slot a.stop (by omega) (by omega) ((keep1 6 (by decide)).trans queryVal) val1 _ rfl _ ?_
  intro u2 s2 h2 mem2 same2
  by_cases past : a.stop ≤ a.slot
  · rw [ite_eq_left past] at h2
    simp only [past,ite_true]
    refine closeResult he ha h2 (mem2.trans (mem1.trans (orig))) ((same2 12).trans ((keep1 12 (by decide)).trans dst)) (((same2 5).trans ((keep1 5 (by decide)).trans zero)).trans ?_)
    rw [reference he,ite_eq_right ok,ite_eq_left past]
  · rw [ite_eq_right past] at h2
    simp only [past,ite_false]
    exact readRow he ha h2 (mem2.trans (mem1.trans (orig))) ((same2 12).trans ((keep1 12 (by decide)).trans dst)) ((same2 10).trans ((keep1 10 (by decide)).trans tab)) ((same2 6).trans ((keep1 6 (by decide)).trans queryVal)) ((same2 7).trans ((keep1 7 (by decide)).trans firstVal)) ⟨by omega,by omega⟩

def trace (e : Env) (a : Args) :=
  quiet e 0 :: readLog e 4 a.query :: readLog e 8 (a.table+8) :: quiet e 12 :: if a.slot < a.first then finishLog e a else stopLog e a

theorem setup (he : Entry m a) (ha : admitted e m a)
    (h : Ready e 0 u s) (orig : s.mem = m) (dst : s.reg 12 = addr a.out)
    (tab : s.reg 10 = addr a.table) (query : s.reg 11 = addr a.query) :
    Runs e m a u s (trace e a) := by
  have bounds := he.bounds
  have header := he.header
  unfold trace
  refine applyStep h (addi 5 0 0) (by decide) (by decide) (by decide) (decode0 _ h.board)
    (retireAddi _ _ h.agree h.board _ _ _) rfl 5 (0) (by decide) ?_ [] rfl _ ?_
  · rfl
  intro u1 s1 h1 mem1 val1 keep1
  have ptr1 : s1.reg 11 + 0#64 = addr (a.query) := by
    rw [show s1.reg 11 = _ from ((keep1 11 (by decide)).trans query),BitVec.add_zero]
  obtain ⟨w4,f4,H4⟩ := read ha h1 (by decide) (by decide) 11 a.query 8 0 a.slot
    (by rw [mem1.trans (orig)];exact he.slotEq) he.queryFit
    (by have al := he.queryAligned;omega) ha.2.2.2.1 (fun _ hw => .inr hw)
    6 (by omega) 0 (by change s1.reg 11 + 0#64 = _;exact ptr1)
    (by decide) (by decide) (decode4 _ h1.board)
  have transfer4 (tail : Trail) (next : ∀ w t, Ready e 8 w t → t.mem = s1.mem →
      t.reg 6 = addr a.slot → (∀ r, r ≠ 6 → t.reg r = s1.reg r) → Play e m a w t tail) :
      Play e m a u1 s1 (readLog e 4 (a.query)::tail) := by
    exact f4.pre (next _ _ H4 (by rw [cpuPut_mem];rfl)
      (putSelf _ _ _ _ (by decide)) (fun r => putOther _ _ _ r _))
  refine transfer4 _ ?_
  intro u2 s2 h2 mem2 val2 keep2
  have ptr2 : s2.reg 10 + 8#64 = addr (a.table+8) := by
    rw [show s2.reg 10 = _ from ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans tab)),← show addr 8 = 8#64 from rfl,← BitVec.ofNat_add]
  obtain ⟨w8,f8,H8⟩ := read ha h2 (by decide) (by decide) 10 a.table a.extent 8 a.first
    (by rw [mem2.trans (mem1.trans (orig))];exact he.firstEq) he.tableFit
    (by have al := he.tableAligned;omega) ha.2.2.1 (fun _ hw => .inl hw)
    7 (by omega) 8 (by change s2.reg 10 + 8#64 = _;exact ptr2)
    (by decide) (by decide) (decode8 _ h2.board)
  have transfer8 (tail : Trail) (next : ∀ w t, Ready e 12 w t → t.mem = s2.mem →
      t.reg 7 = addr a.first → (∀ r, r ≠ 7 → t.reg r = s2.reg r) → Play e m a w t tail) :
      Play e m a u2 s2 (readLog e 8 (a.table+8)::tail) := by
    exact f8.pre (next _ _ H8 (by rw [cpuPut_mem];rfl)
      (putSelf _ _ _ _ (by decide)) (fun r => putOther _ _ _ r _))
  refine transfer8 _ ?_
  intro u3 s3 h3 mem3 val3 keep3
  refine beforeFirst h3 a.slot a.first (by omega) (by omega) ((keep3 6 (by decide)).trans val2) val3 _ rfl _ ?_
  intro u4 s4 h4 mem4 same4
  by_cases early : a.slot < a.first
  · rw [ite_eq_left early] at h4
    simp only [early,ite_true]
    refine closeResult he ha h4 (mem4.trans (mem3.trans (mem2.trans (mem1.trans (orig))))) ((same4 12).trans ((keep3 12 (by decide)).trans ((keep2 12 (by decide)).trans ((keep1 12 (by decide)).trans dst)))) (((same4 5).trans ((keep3 5 (by decide)).trans ((keep2 5 (by decide)).trans val1))).trans ?_)
    rw [reference he,ite_eq_left early];rfl
  · rw [ite_eq_right early] at h4
    simp only [early,ite_false]
    exact checkStop he ha h4 (mem4.trans (mem3.trans (mem2.trans (mem1.trans (orig))))) ((same4 12).trans ((keep3 12 (by decide)).trans ((keep2 12 (by decide)).trans ((keep1 12 (by decide)).trans dst)))) ((same4 10).trans ((keep3 10 (by decide)).trans ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans tab)))) ((same4 6).trans ((keep3 6 (by decide)).trans val2)) ((same4 7).trans val3) ((same4 5).trans ((keep3 5 (by decide)).trans ((keep2 5 (by decide)).trans val1))) early

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Play e m a e.sail e.cpu (trace e a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have H0 : Ready e 0 m0 s0 := ⟨pc0,code,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,ag0,bd0⟩
  have mem : s0.mem = m := funext h.memory
  have arg0 : s0.reg 10 = addr a.table := h.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11 = addr a.query := h.argRegs 1 (by simp [argsList])

  exact setup he ha H0 mem (h.argRegs 2 (by simp [argsList])) arg0 arg1

end Lantern.Proofs.RISCV64.NodeDbEnvelope
