import LanternProofs.RISCV64.SeenAddBlock.Limit

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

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

open Lantern.Reference.SeenAddBlock

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


theorem keptExt {r : Reg} (skip : r = 1#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨
    r = 10#5 ∨ r = 11#5 ∨ r = 12#5 ∨ r = 13#5 ∨ r = 16#5 ∨ r = 17#5 ∨ r = 28#5 ∨ r = 2#5)
    (saved : Saved e s) (eq : ∀ x, x ≠ 0#5 → x ≠ r → t.reg x = s.reg x) : Saved e t := by
  intro i hi ne
  have valid : BitVec.ofNat 5 i ≠ 0#5 ∧ BitVec.ofNat 5 i ≠ r := by
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases skip with rfl| rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      constructor <;> intro bad <;> have := congrArg BitVec.toNat bad <;>
      simp only [BitVec.toNat_ofNat] at this <;> omega
  rw [eq _ valid.1 valid.2,saved i hi ne]

theorem loadStep {off n pc : Nat} {i : instruction} (h : Layout e a l) (v : Valid e m a)
    (ready : Cursor e a l u s off) (atPc : At l off n i) (ret : Retires e n i u s)
    (r : Reg) (x : Addr) (ds : List DataAccess)
    (free : r = 1#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨ r = 10#5 ∨ r = 11#5 ∨
      r = 12#5 ∨ r = 13#5 ∨ r = 16#5 ∨ r = 17#5 ∨ r = 28#5 ∨ r = 2#5)
    (nz : r ≠ 0#5) (ns : r ≠ 2#5)
    (nc : isCall i = false) (nr : isRet i = false)
    (step : cpuStep s i = cpuPut (cpuAdvance s n) r x)
    (ev : mkEvent s i = ⟨s.pc,s.reg 2#5,ds,none⟩) (next : off + n = pc) :
    ∃ w t, Cursor e a l w t pc ∧
      Segment e u s w t [⟨e.base + addr off,frame e a,ds,none⟩] ∧ t.mem = s.mem ∧
      t.reg r = x ∧ ∀ j, j ≠ 0#5 → j ≠ r → t.reg j = s.reg j := by
  obtain ⟨w,run,b,ag⟩ := execute (ready.act h v) ready.pc atPc ret
  have one := Segment.one (e := e) nc nr run (s := s) rfl ag
  rw [step,ev,ready.pc,ready.stack] at one
  rw [step] at ag
  let t := cpuPut (cpuAdvance s n) r x
  have keep : ∀ j, j ≠ 0#5 → j ≠ r → t.reg j = s.reg j :=
    fun _ zero ne => cpuPut_reg_ne (cpuAdvance s n) zero ne x
  refine ⟨w,t,⟨b,ag,?_,(keep _ (by decide) (Ne.symm ns)).trans ready.stack,
    keptExt free ready.saved keep,?_⟩,one,?_,cpuPut_reg_eq _ nz x,keep⟩
  · rw [show t.pc = (cpuAdvance s n).pc by unfold t;rw [cpuPut_pc]]
    change s.pc + addr n = _
    rw [ready.pc,pc_step,next]
  · unfold Loaded t;rw [cpuPut_mem];exact ready.code
  · unfold t;rw [cpuPut_mem];rfl




variable {p val : Nat}

theorem outputReady (h : Layout e a l) (v : Valid e m a) (out : OutputWord m a p) :
    RAMWindow (addr p) 8 ∧ (addr p).toNat % 8 = 0 := by
  have fit := out.fit
  unfold Fits at fit
  constructor
  · apply ramWindow_of_canRead8 e.canRead h.ram out.fit
    intro j hj
    refine (v.writePerm _ (out.wr _ ?_)).1
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [show (addr p).toNat = p from Nat.mod_eq_of_lt (by omega)];exact out.aligned

theorem writeStep {off n pc : Nat} {i : instruction} (h : Layout e a l) (v : Valid e m a)
    (c : Cursor e a l u s off) (atPc : At l off n i) (ret : Retires e n i u s)
    (dst : OutputWord m a p) (lt : val < 2^64)
    (nc : isCall i = false) (nr : isRet i = false)
    (step : cpuStep s i = {cpuAdvance s n with mem:=store64Mem s.mem (addr p) (addr val)})
    (ev : mkEvent s i = ⟨s.pc,s.reg 2#5,[⟨true,addr p,8⟩],none⟩) (next : off+n=pc) :
    ∃ w t, Cursor e a l w t pc ∧ Segment e u s w t [⟨e.base+addr off,frame e a,[⟨true,addr p,8⟩],none⟩] ∧
      SetWord s.mem p val t.mem ∧ (∀ j, t.reg j = s.reg j) ∧
      ∀ j, j+8 ≤ own a → read64Mem t.mem (cell e a j) = read64Mem s.mem (cell e a j) := by
  obtain ⟨w,run,b,ag⟩ := execute (c.act h v) c.pc atPc ret
  have one := Segment.one (e:=e) nc nr run (s:=s) rfl ag
  rw [step,ev,c.pc,c.stack] at one
  rw [step] at ag
  let t := {cpuAdvance s n with mem:=store64Mem s.mem (addr p) (addr val)}
  have kept (q) (no : ¬Within p 8 q) : t.mem q = s.mem q := store64Mem_outside _ _ _ dst.fit q no
  refine ⟨w,t,⟨b,ag,?_,c.stack,fun j hj ne => c.saved j hj ne,?_⟩,one,⟨⟨lt,?_⟩,kept⟩,fun _ => rfl,?_⟩
  · change s.pc + addr n = _
    rw [c.pc,pc_step,next]
  · intro j hj
    refine (kept _ (fun hw => v.dataApart _ (dst.wr _ hw) ?_)).trans (c.code j hj)
    have win := (placed h v).1
    unfold image
    rw [h.text]
    exact byteIn ⟨win.1,by have := win.2;omega⟩ hj
  · exact (u64At_store64Mem s.mem _ (addr val) dst.fit).trans (Nat.mod_eq_of_lt lt)
  · intro j hj
    apply read64Mem_congr
    intro k hk
    exact kept _ (fun hw => (v.stackApart _ (cellIn v j hj _ (byteIn (cellWin v j hj) hk))).2.2 (dst.wr _ hw))

theorem readKey (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (stable : Unchanged (stack e) m a s.mem) (j : Nat) (hj : j+8 ≤ 32) (al : j%8 = 0) :
    RAMWindow (addr (a.root+j)) 8 ∧ (addr (a.root+j)).toNat % 8 = 0 ∧
    canReadSpan e.canRead (addr (a.root+j)) 8 = true ∧
    read64Mem s.mem (addr (a.root+j)) = addr (u64At m (a.root+j)) := by
  have info := ent.key j hj al
  obtain ⟨win,align,rd,ld⟩ := readOriginal (s:=e.cpu) h v (fun _ _ => rfl) _ info
  refine ⟨win,align,rd,Eq.trans ?_ ld⟩
  apply read64Mem_congr
  intro k hk
  have w := byteIn win hk
  have fit := info.fit
  unfold Fits at fit
  rw [show (addr (a.root+j)).toNat = a.root+j from Nat.mod_eq_of_lt (by omega)] at w
  refine (stable _ (fun hs => (v.stackApart _ hs).2.1 (info.rd _ w)) (ent.readKey ?_)).trans (v.memory _).symm
  unfold Within at *;omega

end Lantern.Proofs.RISCV64.SeenAddBlock
