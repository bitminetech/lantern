import LanternProofs.RISCV64.NodeEntryServing.Leave

noncomputable section
namespace Lantern.Proofs.RISCV64.NodeEntryServing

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

open Lantern.Reference.NodeEntryServing

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


open Lantern.Reference (Memory)

theorem readAccess (h : Layout e a l) (v : Valid e m a) {b : Nat} (fit : Fits b 8)
    (al : b % 8 = 0) (rd : ∀ q, Within b 8 q → Within a.out 8 q) :
    RAMWindow (addr b) 8 ∧ (addr b).toNat % 8 = 0 ∧ canReadSpan e.canRead (addr b) 8 = true := by
  have lt : (addr b).toNat = b := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
  have perm (j : Nat) (hj : j < 8) : e.canRead (addr b + addr j) 1 = true := by
    refine (v.writePerm _ ?_).1
    apply rd
    unfold Within
    rw [BitVec.toNat_add,lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    omega
  exact ⟨ramWindow_of_canRead8 _ h.ram fit perm,by rw [lt,al],canReadSpan_of perm⟩


theorem branch (h : Layout e a l) (v : Valid e m a)
    (ready : Cursor e a l u s 30) {b : Nat} (x : s.reg 5#5 = addr b) (small : b < 2^64) :
    ∃ w t, Segment e u s w t [⟨e.base + 30#64,frame e a,[],none⟩] ∧
      Cursor e a l w t (if b = 0 then 34 else 52) ∧ t.mem = s.mem ∧ ∀ k, t.reg k = s.reg k := by
  have H := ready.act h v
  have even : s.pc.toNat % 2 = 0 := by rw [ready.pc]; have := H.aligned; bv_omega
  obtain ⟨w,hs,brd,ag⟩ := execute H ready.pc (at30 l) (retire_00029b63 H even)
  obtain ⟨t,eq⟩ : ∃ t, t = cpuStep s op00029b63 := ⟨_,rfl⟩
  rw [← eq] at ag
  have ev : mkEvent s op00029b63 = ⟨s.pc,s.reg 2#5,[],none⟩ := rfl
  have p := Segment.one (e:=e) (i:=op00029b63) (s:=s) rfl rfl hs eq ag
  rw [ev,ready.pc,ready.stack] at p

  have step : t = if s.reg 5#5 ≠ 0 then {s with pc := s.pc + 22#64} else cpuAdvance s 4 := eq
  have iff : s.reg 5#5 = 0 ↔ b = 0 := by
    rw [x,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];rfl
  have reg (k) : t.reg k = s.reg k := by rw [step];split <;> rfl
  have mem : t.mem = s.mem := by rw [step];split <;> rfl
  refine ⟨w,t,p,⟨brd,ag,?_,(reg _).trans ready.stack,fun x hx ne => (reg _).trans (ready.saved x hx ne),?_⟩,
    mem,reg⟩
  · rw [step];simp only [ne_eq,iff];split
    · change s.pc+22#64 = _;rw [ready.pc,BitVec.add_assoc];rfl
    · rename_i hh;rw [ite_eq_left (by exact Classical.byContradiction hh : b = 0)];change s.pc+4#64 = _;rw [ready.pc,BitVec.add_assoc];rfl
  · unfold Loaded;rw [mem];exact ready.code

def testTrace (e : Env) (a : Args) : List Event :=
  [⟨e.base+24#64,frame e a,[⟨false,cell e a 24,8⟩],none⟩,
   ⟨e.base+26#64,frame e a,[⟨false,addr a.out,8⟩],none⟩,
   ⟨e.base+30#64,frame e a,[],none⟩]

theorem test (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (r : Slots e a t)
    (ready : Cursor e a l u t 24) {b : Nat} (held : HoldsU64 t.mem a.out b) :
    ∃ w s, Segment e u t w s (testTrace e a) ∧ Cursor e a l w s (if b = 0 then 34 else 52) ∧
      s.mem = t.mem ∧ s.reg 10#5 = t.reg 10#5 ∧ s.reg 13#5 = addr a.out := by
  have dim := dims a
  obtain ⟨u1,s1,h1,p0,m1,v1,r1⟩ := putStep (pc:=26) h v ready (at24 l)
    (retire_66e2 (ready.act h v) (by rw [ready.stack];exact cellWin v 24 (by omega))
      (by rw [ready.stack];exact cellAligned v 24 (by omega) (by decide))
      (by rw [ready.stack];exact cellSpan v 24 (by omega)))
    13#5 (read64Mem t.mem (cell e a 24)) [⟨false,cell e a 24,8⟩] (by decide) (by decide)
    (by decide) rfl rfl (by unfold cell;rw [← ready.stack];rfl) (by unfold cell;rw [← ready.stack];rfl) rfl

  have ea : s1.reg 13#5 + 0#64 = addr a.out := by rw [v1,r.out,BitVec.add_zero]
  obtain ⟨win,al,perm⟩ := readAccess h v ent.outFits ent.outAligned (fun _ hw => hw)
  have val : read64Mem s1.mem (addr a.out) = addr (b) := by
    apply BitVec.eq_of_toNat_eq
    rw [m1,read64Mem_eq_u64At _ _ ent.outFits,held.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt held.1]
  have ins : cpuStep s1 op0006b283 = cpuPut (cpuAdvance s1 4) 5#5 (addr (b)) := by
    change cpuPut (cpuAdvance s1 4) 5#5 (read64Mem s1.mem (s1.reg 13#5 + 0#64)) = _
    rw [ea,val]
  have ev : mkEvent s1 op0006b283 = ⟨s1.pc,s1.reg 2#5,[⟨false,addr a.out,8⟩],none⟩ := by
    rw [← ea];rfl
  obtain ⟨u2,s2,h2,p1,m2,v2,r2⟩ := putStep (pc:=30) h v h1 (at26 l)
    (retire_0006b283 (h1.act h v) (by rwa [ea]) (by rwa [ea]) (by rwa [ea]))
    5#5 _ _ (by decide) (by decide) (by decide) rfl rfl ins ev rfl

  obtain ⟨w,s,p2,h3,m3,r3⟩ := branch h v h2 v2 held.1
  refine ⟨w,s,p0.join (p1.join p2),h3,m3.trans (m2.trans m1),?_,?_⟩
  · rw [r3,r2 _ (by decide) (by decide),r1 _ (by decide) (by decide)]
  · rw [r3,r2 _ (by decide) (by decide),v1,r.out]

end Lantern.Proofs.RISCV64.NodeEntryServing
