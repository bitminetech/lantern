import LanternProofs.X86_64.GloasConsolidation.Program

namespace Lantern.Proofs.X86_64.GloasConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GloasConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


abbrev rsp (e : Contract.Env) := e.cpu.regs.get .rsp
def slot (e : Contract.Env) (j : Nat) := (rsp e - BitVec.ofNat 64 j).toNat
abbrev tmp (e : Contract.Env) := slot e 24
def args (e : Contract.Env) (a : Args) := Lantern.Reference.BalanceCall.redirect a.toBalance (tmp e)

theorem room (h : Layout k e a l) (v : Valid k e m a) :
    160 ≤ (rsp e).toNat ∧ (rsp e).toNat + 8 ≤ 2^64 := by
  have hv := v.stackFits
  rw [h.bound] at hv
  unfold rsp
  omega

theorem slotNat (h : Layout k e a l) (v : Valid k e m a) (j : Nat) (hj : j ≤ 160) :
    slot e j = (rsp e).toNat - j := by
  have := room h v
  exact val_sub_toNat_lt (by omega) (by omega)

theorem slotFits (h : Layout k e a l) (v : Valid k e m a) (j : Nat) (hj : j ≤ 160) :
    Fits (slot e j) 8 := by
  have := room h v
  unfold Fits
  rw [slotNat h v j hj]
  omega

theorem slotByte (h : Layout k e a l) (v : Valid k e m a) (j : Nat) (hj : j ≤ 160)
    (i : Nat) (hi : i < 8) :
    Within (slot e j) 8 (rsp e - BitVec.ofNat 64 j + BitVec.ofNat 64 i) := by
  have eq : rsp e - BitVec.ofNat 64 j = addr (slot e j) := by simp only [addr,slot,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [eq]
  exact within_of_add (slotFits h v j hj) hi

theorem stackIff (h : Layout k e a l) (v : Valid k e m a) (p : Val) :
    stack e p ↔ Within ((rsp e).toNat - 160) 168 p := by
  have r := room h v
  have eq : stackLow e = rsp e - 160#64 := by
    unfold stackLow rsp
    rw [h.bound]
    bv_omega
  unfold stack Within
  rw [eq,h.bound, BitVec.toNat_sub, val_sub_toNat_lt (by omega) (by omega)]
  have := p.isLt
  omega

theorem slotIn (h : Layout k e a l) (v : Valid k e m a) (j : Nat) (hj : j ≤ 160) (p : Val)
    (hp : Within (slot e j) 8 p) : stack e p := by
  rw [stackIff h v]
  rw [slotNat h v j hj] at hp
  have := room h v
  unfold Within at *
  omega

theorem childStack (h : Layout k e a l) (v : Valid k e m a)
    (sp : s.regs.get .rsp = rsp e - 48#64) (p : Val) (hp : stack (child e l s) p) :
    stack e p ∧ p.toNat < (rsp e).toNat - 40 := by
  have r := room h v
  have eq : stackLow (child e l s) = rsp e - 160#64 := by
    change s.regs.get .rsp + 8 - 120#64 = _
    rw [sp]
    bv_omega
  unfold stack at hp
  rw [eq,BitVec.toNat_sub,val_sub_toNat_lt (by omega) (by omega)] at hp
  change _ < 120 at hp
  rw [stackIff h v]
  unfold Within
  have := p.isLt
  omega

theorem apart_of_not_both_within {a n b k : Nat}
    (ha : Fits a n) (hb : Fits b k) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p, Within a n p → ¬Within b k p) : Apart a n b k := by
  by_cases hap : a + n ≤ b ∨ b + k ≤ a
  · exact hap
  · exfalso
    have hlt1 : b < a + n := by omega
    have hlt2 : a < b + k := by omega
    have hlt_a : a < 2 ^ 64 := by unfold Fits at ha; omega
    have hlt_b : b < 2 ^ 64 := by unfold Fits at hb; omega
    by_cases hle : a ≤ b
    · apply h (addr b)
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_b]; omega
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_b]; omega
    · apply h (addr a)
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]; omega
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]; omega

theorem tmpSlot (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) :
    Lantern.Reference.BalanceCall.Slot a.toBalance (tmp e) := by
  have ft := slotFits h v 24 (by decide)
  have al : tmp e % 8 = 0 := by
    have sp := room h v
    have al : (rsp e).toNat % 16 = 8 := v.aligned
    rw [tmp,slotNat h v 24 (by decide)]
    omega
  rcases ent.balance with ⟨_,_,lo,_,_,scr,_,_,_,_,_,_,_,_,st,_,_,en,_,be,sz,_⟩
  have scr2 := scr.2
  change 8 ≤ GetTotalActiveBalance.scratchSize m a.toBalance ∧
    Fits a.scratch (GetTotalActiveBalance.scratchSize m a.toBalance) at scr2
  have ht : 0 < a.stateBytes := by
    have pos : 0 < GetTotalActiveBalance.beaconStateMinBytes a.preset := by
      cases a.toBalance.preset <;> decide
    omega
  refine ⟨al,ft,?_,?_⟩
  · exact apart_of_not_both_within ft st (by decide) ht
      (fun p t u => h.separate p (.inl (.inl u)) (slotIn h v 24 (by decide) p t))
  · exact apart_of_not_both_within ft (by rw [sz]; exact scr2.2) (by decide) (by omega)
      (fun p t u => h.separate p (.inl (.inr (.inl u))) (slotIn h v 24 (by decide) p t))


def Clean (e : Contract.Env) (mem : Mem) := ∀ p, code e p → mem.read p = e.cpu.mem.read p

theorem cleanStack (v : Valid k e m a) {mem : Mem}
    (out : ∀ p, ¬stack e p → mem.read p = e.cpu.mem.read p) : Clean e mem :=
  fun p hp => out p (fun q => (v.stackApart p q).1 hp)

theorem offset_lt {b : Val} {n i : Nat} (sz : n ≤ 2^64) (lt : i < n) :
    (b + BitVec.ofNat 64 i - b).toNat < n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact lt

theorem loadParent (h : Layout k e a l) (v : Valid k e m a) {mem : Mem} (cl : Clean e mem) :
    bytesLoaded (linkedBytes (disp e l) k) e.base mem := by
  have hl := v.loaded
  rw [h.loaded] at hl
  apply bytesLoaded_of_agree hl.1
  intro j
  apply cl
  unfold code
  rw [h.text]
  apply offset_lt (by decide)
  rw [← linkedBytes_size (disp e l) k]
  exact j.isLt

theorem atPC (h : Layout k e a l) (v : Valid k e m a) (cl : Clean e s.mem)
    (off : Nat) (i : Instr) (pc : s.rip = e.base + BitVec.ofNat 64 off)
    (ins : instrAt k (disp e l) off = some i) (fit : off + i.len ≤ 80) : e.fetch s = some i := by
  have got := fetchAt_of_loaded _ _ _ _ off _ (loadParent h v cl) pc ins
    (by rw [linkedBytes_size]; exact fit) (by omega)
  rw [h.code]
  unfold fetch
  rw [got]

theorem subFetch (h : Layout k e a l) (s t : Cpu) (i : Instr)
    (hit : (child e l s).fetch t = some i) : e.fetch t = some i := by
  have inImage : images l t.rip := by
    change lantern_get_total_active_balance.combinedFetch _ _ _ _ _ _ _ = _ at hit
    unfold lantern_get_total_active_balance.combinedFetch at hit
    split at hit
    next j hj =>
      left
      unfold fetchAt at hj
      dsimp only at hj
      split at hj
      next ins heq =>
        have lt := lantern_get_total_active_balance.instrAt_lt heq
        rw [lantern_get_total_active_balance.linkedBytes_size] at lt
        exact lt
      next => contradiction
    next => exact Or.inr (lantern_get_total_active_balance.c1Fetch_off_lt hit)
  have absent : ¬code e t.rip := fun cp => h.disjoint _ cp inImage
  rw [h.code]
  unfold fetch
  have no : fetchAt (linkedBytes (disp e l) k) (instrAt k (disp e l)) e.base t = none := by
    unfold fetchAt
    dsimp only
    split
    next ins got =>
      have lt := instrAt_lt got
      rw [linkedBytes_size] at lt
      exact (absent (by unfold code; rw [h.text]; exact lt)).elim
    next => rfl
  rw [no]
  exact hit

end Lantern.Proofs.X86_64.GloasConsolidation
