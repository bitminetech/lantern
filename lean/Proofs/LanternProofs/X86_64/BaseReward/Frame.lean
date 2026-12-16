import LanternProofs.X86_64.BaseReward.Program

namespace Lantern.Proofs.X86_64.BaseReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseRewardPerIncrement
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


abbrev rsp (e : Contract.Env) := e.cpu.regs.get .rsp
def slot (e : Contract.Env) (j : Nat) := (rsp e - BitVec.ofNat 64 j).toNat
abbrev tmp (e : Contract.Env) := slot e 32
def args (e : Contract.Env) (a : Args) := Lantern.Reference.BalanceCall.redirect a (tmp e)

theorem room (h : Layout e a l) (v : Valid e m a) :
    160 ≤ (rsp e).toNat ∧ (rsp e).toNat + 8 ≤ 2^64 := by
  have hv := v.stackFits
  rw [h.bound] at hv
  unfold rsp
  omega

theorem slotNat (h : Layout e a l) (v : Valid e m a) (j : Nat) (hj : j ≤ 160) :
    slot e j = (rsp e).toNat - j := by
  have := room h v
  exact val_sub_toNat_lt (by omega) (by omega)

theorem slotFits (h : Layout e a l) (v : Valid e m a) (j : Nat) (hj : j ≤ 160) :
    Fits (slot e j) 8 := by
  have := room h v
  unfold Fits
  rw [slotNat h v j hj]
  omega

theorem slotByte (h : Layout e a l) (v : Valid e m a) (j : Nat) (hj : j ≤ 160)
    (i : Nat) (hi : i < 8) :
    Within (slot e j) 8 (rsp e - BitVec.ofNat 64 j + BitVec.ofNat 64 i) := by
  have eq : rsp e - BitVec.ofNat 64 j = addr (slot e j) := by simp only [addr,slot,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [eq]
  exact within_of_add (slotFits h v j hj) hi

theorem stackIff (h : Layout e a l) (v : Valid e m a) (p : Val) :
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

theorem slotIn (h : Layout e a l) (v : Valid e m a) (j : Nat) (hj : j ≤ 160) (p : Val)
    (hp : Within (slot e j) 8 p) : stack e p := by
  rw [stackIff h v]
  rw [slotNat h v j hj] at hp
  have := room h v
  unfold Within at *
  omega

theorem childStack (h : Layout e a l) (v : Valid e m a)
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

theorem tmpSlot (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    Lantern.Reference.BalanceCall.Slot a (tmp e) := by
  have ft := slotFits h v 32 (by decide)
  have al : tmp e % 8 = 0 := by
    have sp := room h v
    have al : (rsp e).toNat % 16 = 8 := v.aligned
    rw [tmp,slotNat h v 32 (by decide)]
    omega
  rcases ent.balance with ⟨_,_,lo,_,_,scr,_,_,_,_,_,_,_,_,st,_,_,en,_,be,sz,_⟩
  have scr2 := scr.2
  change 8 ≤ GetTotalActiveBalance.scratchSize m a ∧
    Fits a.scratch (GetTotalActiveBalance.scratchSize m a) at scr2
  have ht : 0 < a.stateBytes := by
    have pos : 0 < GetTotalActiveBalance.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    omega
  refine ⟨al,ft,?_,?_⟩
  · exact apart_of_not_both_within ft st (by decide) ht
      (fun p t u => h.separate p (.inl u) (slotIn h v 32 (by decide) p t))
  · exact apart_of_not_both_within ft (by rw [sz]; exact scr2.2) (by decide) (by omega)
      (fun p t u => h.separate p (.inr (.inl u)) (slotIn h v 32 (by decide) p t))


def Clean (e : Contract.Env) (mem : Mem) := ∀ p, code e p → mem.read p = e.cpu.mem.read p

theorem cleanStack (v : Valid e m a) {mem : Mem}
    (out : ∀ p, ¬stack e p → mem.read p = e.cpu.mem.read p) : Clean e mem :=
  fun p hp => out p (fun q => (v.stackApart p q).1 hp)

theorem offset_lt {b : Val} {n i : Nat} (sz : n ≤ 2^64) (lt : i < n) :
    (b + BitVec.ofNat 64 i - b).toNat < n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact lt

theorem loadParent (h : Layout e a l) (v : Valid e m a) {mem : Mem} (cl : Clean e mem) :
    bytesLoaded (linkedBytes (disp e l) (rootDisp e l)) e.base mem := by
  have hl := v.loaded
  rw [h.loaded] at hl
  apply bytesLoaded_of_agree hl.1
  intro j
  apply cl
  unfold code
  rw [h.text]
  apply offset_lt (by decide)
  rw [← linkedBytes_size (disp e l) (rootDisp e l)]
  exact j.isLt

theorem atPC (h : Layout e a l) (v : Valid e m a) (cl : Clean e s.mem)
    (off : Nat) (i : Instr) (pc : s.rip = e.base + BitVec.ofNat 64 off)
    (ins : instrAt (disp e l) (rootDisp e l) off = some i) (fit : off + i.len ≤ 69) : e.fetch s = some i := by
  have got := fetchAt_of_loaded _ _ _ _ off _ (loadParent h v cl) pc ins
    (by rw [linkedBytes_size]; exact fit) (by omega)
  rw [h.code]
  unfold fetch
  rw [got]

theorem subFetch (h : Layout e a l) (s t : Cpu) (i : Instr)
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
  have no : fetchAt (linkedBytes (disp e l) (rootDisp e l)) (instrAt (disp e l) (rootDisp e l)) e.base t = none := by
    unfold fetchAt
    dsimp only
    split
    next ins got =>
      have lt := instrAt_lt got
      rw [linkedBytes_size] at lt
      exact (absent (by unfold code; rw [h.text]; exact lt)).elim
    next => rfl
  have noroot : (rootEnv e l e.cpu).fetch t = none := by
    change fetchAt rootBytes lantern_integer_squareroot.instrAt l.root t = none
    unfold fetchAt
    dsimp only
    have high : 71 ≤ (t.rip - l.root).toNat :=
      Nat.le_of_not_lt fun hi => (h.rootApart _ hi).2 inImage
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le' high
    rw [hu]
    simp [lantern_integer_squareroot.instrAt]
  rw [no,noroot]
  exact hit

theorem rootFetch (h : Layout e a l) (s t : Cpu) (i : Instr)
    (hit : (rootEnv e l s).fetch t = some i) : e.fetch t = some i := by
  have low : (t.rip - l.root).toNat < 71 := by
    apply Classical.byContradiction
    intro high
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp high)
    change fetchAt rootBytes lantern_integer_squareroot.instrAt l.root t = _ at hit
    unfold fetchAt at hit
    dsimp only at hit
    rw [hu] at hit
    simp [lantern_integer_squareroot.instrAt] at hit
  have absent := (h.rootApart _ low).1
  rw [h.code]
  unfold fetch
  have no : fetchAt (linkedBytes (disp e l) (rootDisp e l)) (instrAt (disp e l) (rootDisp e l)) e.base t = none := by
    unfold fetchAt
    dsimp only
    split
    next ins got =>
      have lt := instrAt_lt got
      rw [linkedBytes_size] at lt
      exact (absent (by unfold code; rw [h.text]; exact lt)).elim
    next => rfl
  rw [no]
  change (rootEnv e l e.cpu).fetch t = _ at hit
  rw [hit]

end Lantern.Proofs.X86_64.BaseReward
