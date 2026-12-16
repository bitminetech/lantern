import LanternProofs.RISCV64.SeenAddBlock.Bounds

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


open Lantern.Reference (Memory)

set_option maxHeartbeats 4300000

def Allowed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (x : DataAccess) :=
  ∀ j < x.bytes, stack e (x.address + addr j) ∨
    if x.write then Writable m a (x.address + addr j) else Readable a (x.address + addr j)

theorem input {b : Nat} (iw : InputWord a b) : Allowed e m a ⟨false,addr b,8⟩ := by
  intro j hj
  right
  exact iw.rd _ (addr_within_sub iw.fit (by decide : 0 + 8 ≤ 8) hj)

theorem outputWord {b : Nat} (ow : OutputWord m a b) : Allowed e m a ⟨true,addr b,8⟩ := by
  intro j hj
  right
  exact ow.wr _ (addr_within_sub ow.fit (by decide : 0 + 8 ≤ 8) hj)

theorem permitted (v : Valid e m a) (ent : Entry m a) (p : Ready e m a l u s) (x : DataAccess)
    (hx : x ∈ (trace e m a l u s).flatMap Event.accesses) : Allowed e m a x := by
  have safe := RootLookup.safety (child e l u s) s.mem (callee e a) (p.data.entry ent)
  have slot {k : Nat} {b : Bool} (hk : k+8 ≤ 112) : Allowed e m a ⟨b,cell e a k,8⟩ :=
    fun j hj => Or.inl (cellIn v k hk _ (byteIn (cellWin v k hk) hj))
  simp only [trace,List.flatMap_append,List.mem_append] at hx
  rcases hx with (before|inside)|after
  · revert before
    simp only [firstTrace,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,List.append_assoc,false_or]
    intro hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact slot (k:=96) (by decide)
    · exact input ent.pay
    · exact input ent.time
    · exact slot (k:=0) (by decide)
    · exact slot (k:=8) (by decide)
    · exact slot (k:=16) (by decide)
    · exact slot (k:=24) (by decide)
    · exact input (ent.header 40 (by decide) (by decide))
    · exact input (ent.header 48 (by decide) (by decide))
    · exact slot (k:=64) (by decide)
    · exact slot (k:=72) (by decide)
    · exact slot (k:=88) (by decide)
    · exact input (ent.key 0 (by decide) (by decide))
    · exact input (ent.key 8 (by decide) (by decide))
    · exact slot (k:=32) (by decide)
    · exact slot (k:=40) (by decide)
    · exact input (ent.key 16 (by decide) (by decide))
    · exact input (ent.key 24 (by decide) (by decide))
    · exact slot (k:=48) (by decide)
    · exact slot (k:=56) (by decide)
  · have tab : Fits (addr (table a)).toNat (a.count*48) := (p.data.entry ent).tableFit
    have dim := dims a

    have lo : 0x80000000 + depth a ≤ (sp e).toNat := v.stackRAM.1
    have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
    have inp (x) (hx : Within (query e a) 48 x) : stack e x := by
      unfold query Within at hx
      rw [cellNat v 32 (by change 40 ≤ 112;decide)] at hx
      unfold stack
      rw [v.stackBound]
      change (sp e).toNat - depth a ≤ x.toNat ∧ x.toNat < (sp e).toNat
      omega
    have out (x) (hx : Within (output e a) 8 x) := cellIn v 80 (by change 88 ≤ 112;decide) x hx
    rcases safe.accesses x inside with rfl|⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
    · intro j hj;left
      change stack e (addr (output e a)+addr j)
      have hw := addr_within_sub p.data.outFits (by decide : 0+8 ≤ 8) hj
      exact out _ hw
    · intro j hj;right
      change Readable a (addr ((addr (table a)).toNat + d) + addr j)
      exact ent.readTable (addr_within_sub tab hd hj)
    · intro j hj;left
      change stack e (addr (query e a+d)+addr j)
      exact inp _ (addr_within_sub p.data.fits hd hj)
  · revert after
    by_cases miss : found m a = missing
    · by_cases ok : a.count < capacity a
      · have hs : sufficient m a := .inr ok
        simp only [tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,missTrace,hitTrace,epiEv,miss,ok,ite_true,ite_false,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,List.append_assoc,false_or]
        intro hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact slot (k:=80) (by decide)
        · exact slot (k:=88) (by decide)
        · exact slot (k:=0) (by decide)
        · exact slot (k:=8) (by decide)
        · exact input (ent.header 48 (by decide) (by decide))
        · exact input (ent.header 40 (by decide) (by decide))
        · exact input (ent.header 96 (by decide) (by decide))
        · exact input (ent.header 40 (by decide) (by decide))
        · exact outputWord (ent.counter miss hs)
        · exact input (ent.key 0 (by decide) (by decide))
        · exact input (ent.key 8 (by decide) (by decide))
        · exact outputWord (ent.target (d:=0) hs (by decide) (by decide) (.inl miss))
        · exact outputWord (ent.target (d:=8) hs (by decide) (by decide) (.inl miss))
        · exact input (ent.key 16 (by decide) (by decide))
        · exact input (ent.key 24 (by decide) (by decide))
        · exact outputWord (ent.target (d:=16) hs (by decide) (by decide) (.inl miss))
        · exact outputWord (ent.target (d:=24) hs (by decide) (by decide) (.inl miss))
        · exact slot (k:=16) (by decide)
        · exact outputWord (ent.target (d:=32) hs (by decide) (by decide) (.inr (by decide)))
        · exact slot (k:=24) (by decide)
        · exact outputWord (ent.target (d:=40) hs (by decide) (by decide) (.inr (by decide)))
        · exact slot (k:=96) (by decide)
      · simp only [tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,missTrace,hitTrace,epiEv,miss,ok,ite_true,ite_false,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,List.append_assoc,false_or]
        intro hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact slot (k:=80) (by decide)
        · exact slot (k:=88) (by decide)
        · exact slot (k:=0) (by decide)
        · exact slot (k:=8) (by decide)
        · exact input (ent.header 48 (by decide) (by decide))
        · exact input (ent.header 40 (by decide) (by decide))
        · exact input (ent.header 96 (by decide) (by decide))
        · exact input (ent.header 40 (by decide) (by decide))
        · exact slot (k:=96) (by decide)
    · have hs : sufficient m a := .inl miss
      simp only [tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,missTrace,hitTrace,epiEv,miss,ite_true,ite_false,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,List.append_assoc,false_or]
      intro hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact slot (k:=80) (by decide)
      · exact slot (k:=88) (by decide)
      · exact slot (k:=16) (by decide)
      · exact outputWord (ent.target (d:=32) hs (by decide) (by decide) (.inr (by decide)))
      · exact slot (k:=24) (by decide)
      · exact outputWord (ent.target (d:=40) hs (by decide) (by decide) (.inr (by decide)))
      · exact slot (k:=96) (by decide)

theorem access (v : Valid e m a) (ent : Entry m a) (p : Ready e m a l u s)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (trace e m a l u s)) :
    if w then Writable m a q else Readable a q := by
  have outside := (List.mem_filter.mp h).2
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases permitted v ent p x hx j (List.mem_range.mp hj) with st|ok
  · unfold addr at st;simp [st] at outside
  exact ok

end Lantern.Proofs.RISCV64.SeenAddBlock
