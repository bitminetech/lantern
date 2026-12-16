import LanternProofs.X86_64.ValidatorReward.Program

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)

structure Site extends BaseReward.Site where
  inc : Val
  k : Bool

def own (l : Site) : Nat := if l.k then 56 else 40
def frame (e : Contract.Env) (l : Site) := rsp e - addr (own l)
def low (l : Site) : Nat := if l.k then 176 else 208
def target (l : Site) := if l.k then l.callee else l.inc
def disp (e : Contract.Env) (l : Site) := target l - (e.base + 31#64)
def rootDisp (e : Contract.Env) (l : Site) := l.root - (e.base + 51#64)
def rootEnv (e : Contract.Env) (l : Site) := BaseReward.rootEnv e l.toSite
def child (e : Contract.Env) (l : Site) := BaseReward.child e l.toSite
def incBytes (l : Site) := BaseReward.linkedBytes (l.callee - (l.inc + 18#64)) (l.root - (l.inc + 38#64))
def incEnv (e : Contract.Env) (l : Site) (s : Cpu) : Contract.Env :=
  let c := {e with base := l.inc, textSize := 69,entryOffset := 0,cpu := s,bound := 168,valid := True}
  { c with fetch := BaseReward.fetch c l.toSite
           loaded := fun mem => bytesLoaded (incBytes l) l.inc mem ∧
              (child e l e.cpu).loaded mem ∧ bytesLoaded rootBytes l.root mem }

def fetch (e : Contract.Env) (l : Site) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes l.k l.preset (disp e l) (rootDisp e l))
      (instrAt l.k l.preset (disp e l) (rootDisp e l)) e.base s with
  | some i => some i
  | none =>
    if l.k then
      match (rootEnv e l e.cpu).fetch s with
      | some i => some i
      | none => (child e l e.cpu).fetch s
    else (incEnv e l e.cpu).fetch s

structure Layout (e : Contract.Env) (a : Args) (l : Site) : Prop where
  preset : l.preset = a.preset
  fork : l.k = early a
  text : e.textSize = len l.k
  incReach : l.k = false → BaseReward.disp (incEnv e l e.cpu) l.toSite =
    ((BaseReward.disp (incEnv e l e.cpu) l.toSite).setWidth 32).signExtend 64 ∧
    BaseReward.rootDisp (incEnv e l e.cpu) l.toSite =
    ((BaseReward.rootDisp (incEnv e l e.cpu) l.toSite).setWidth 32).signExtend 64
  incName : l.k = false → e.calleeName l.inc = "lantern_get_base_reward_per_increment"
  incCanon : l.k = false → canonical l.inc = true
  incPerm : l.k = false → ∀ q, (q - l.inc).toNat < 69 →
    e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q
  incApart : l.k = false → ∀ p, (p-l.inc).toNat < 69 →
    ¬Contract.code e p ∧ ¬images l.toSite p ∧ ¬(p-l.root).toNat < 71
  rootReach : l.k = true → rootDisp e l = ((rootDisp e l).setWidth 32).signExtend 64
  rootName : e.calleeName l.root = "lantern_integer_squareroot"
  rootCanon : canonical l.root = true
  rootPerm : ∀ q, (q - l.root).toNat < 71 →
    e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q
  rootApart : ∀ p, (p - l.root).toNat < 71 → ¬Contract.code e p ∧ ¬images l.toSite p
  entry : e.entryOffset = 0
  bound : e.bound = low l + 8
  valid : e.valid = True
  link : lantern_get_total_active_balance.LinkedAt (child e l e.cpu) l.preset l.epoch l.slot
  reach : disp e l = ((disp e l).setWidth 32).signExtend 64
  name : e.calleeName l.callee = "lantern_get_total_active_balance"
  canon : canonical l.callee = true
  perm : ∀ q, (q - l.callee).toNat < 191 →
    e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q
  disjoint : ∀ p, Contract.code e p → ¬images l.toSite p
  code : e.fetch = fetch e l
  loaded : e.loaded = (fun mem => bytesLoaded (linkedBytes l.k l.preset (disp e l) (rootDisp e l)) e.base mem ∧
    (child e l e.cpu).loaded mem ∧ bytesLoaded rootBytes l.root mem ∧
    (l.k = false → bytesLoaded (incBytes l) l.inc mem))
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : ∀ p, Within a.state a.stateBytes p → e.authority.readable p
  scratch : ∀ p, Within a.scratch a.scratchBytes p →
    e.authority.readable p ∧ e.authority.writable p

abbrev Valid (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) (readable m a) (Within a.out 8) e m

variable {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def tmp (e : Contract.Env) (l : Site) := slot e (own l - 24)
def args (e : Contract.Env) (l : Site) (a : Args) := BalanceCall.redirect a.toArgs (tmp e l)

theorem dims (l : Site) : 40 ≤ own l ∧ own l ≤ 56 ∧ 176 ≤ low l ∧ low l ≤ 208 := by
  unfold own low;cases l.k <;> decide

theorem room (h : Layout e a l) (v : Valid e m a) :
    64 ≤ (rsp e).toNat ∧ (rsp e).toNat + 8 ≤ 2^64 := by
  have hv := v.stackFits
  rw [h.bound] at hv
  have := dims l
  unfold rsp
  omega

theorem slotNat (h : Layout e a l) (v : Valid e m a) (j : Nat) (hj : j ≤ 64) :
    slot e j = (rsp e).toNat - j := by
  have := room h v
  exact val_sub_toNat_lt (by omega) (by omega)

theorem slotFits (h : Layout e a l) (v : Valid e m a) (j : Nat) (hj : j ≤ 64) :
    Fits (slot e j) 8 := by
  have := room h v
  unfold Fits
  rw [slotNat h v j hj]
  omega

theorem slotByte (h : Layout e a l) (v : Valid e m a) (j : Nat) (hj : j ≤ 64)
    (i : Nat) (hi : i < 8) :
    Within (slot e j) 8 (rsp e - BitVec.ofNat 64 j + BitVec.ofNat 64 i) := by
  have eq : rsp e - BitVec.ofNat 64 j = addr (slot e j) := by simp only [addr,slot,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [eq]
  exact within_of_add (slotFits h v j hj) hi


theorem stackIff (h : Layout e a l) (v : Valid e m a) (p : Val) :
    stack e p ↔ Within ((rsp e).toNat - low l) (low l+8) p := by
  have hv := v.stackFits
  rw [h.bound] at hv
  change low l+8 ≤ (rsp e).toNat + 8 ∧ (rsp e).toNat + 8 ≤ 2^64 at hv
  have eq : stackLow e = rsp e - addr (low l) := by
    unfold stackLow rsp
    rw [h.bound]
    unfold addr; rw [BitVec.ofNat_add];bv_omega
  unfold stack Within
  rw [eq,h.bound,BitVec.toNat_sub,val_sub_toNat_lt (by omega) (by omega)]
  have := p.isLt
  omega
theorem slotIn (h : Layout e a l) (v : Valid e m a) (j : Nat) (hj : j ≤ 64) (p : Val)
    (hp : Within (slot e j) 8 p) : stack e p := by
  rw [stackIff h v]
  rw [slotNat h v j hj] at hp
  have := dims l
  have := room h v
  unfold Within at *
  omega

theorem tmpSlot (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    Lantern.Reference.BalanceCall.Slot a.toArgs (tmp e l) := by
  have dim := dims l
  have div : (own l - 24) % 8 = 0 := by unfold own;cases l.k <;> decide
  have ft := slotFits h v (own l-24) (by omega)
  have al : tmp e l % 8 = 0 := by
    have sp := room h v
    have al : (rsp e).toNat % 16 = 8 := v.aligned
    rw [tmp,slotNat h v (own l-24) (by omega)]
    omega
  rcases ent.balance with ⟨_,_,lo,_,_,scr,_,_,_,_,_,_,_,_,st,_,_,en,_,be,sz,_⟩
  have scr2 := scr.2
  change 8 ≤ GetTotalActiveBalance.scratchSize m a.toArgs ∧
    Fits a.scratch (GetTotalActiveBalance.scratchSize m a.toArgs) at scr2
  have ht : 0 < a.stateBytes := by
    have pos : 0 < GetTotalActiveBalance.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    omega
  refine ⟨al,ft,?_,?_⟩
  · exact BaseReward.apart_of_not_both_within ft st (by decide) ht
      (fun p t u => h.separate p (.inl (.inl u)) (slotIn h v (own l-24) (by omega) p t))
  · exact BaseReward.apart_of_not_both_within ft (by rw [sz]; exact scr2.2) (by decide) (by omega)
      (fun p t u => h.separate p (.inl (.inr (.inl u))) (slotIn h v (own l-24) (by omega) p t))


def Clean (e : Contract.Env) (mem : Mem) := ∀ p, Contract.code e p → mem.read p = e.cpu.mem.read p

theorem cleanStack (v : Valid e m a) {mem : Mem}
    (out : ∀ p, ¬stack e p → mem.read p = e.cpu.mem.read p) : Clean e mem :=
  fun p hp => out p (fun q => (v.stackApart p q).1 hp)

theorem offset_lt {b : Val} {n i : Nat} (sz : n ≤ 2^64) (lt : i < n) :
    (b + BitVec.ofNat 64 i - b).toNat < n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact lt

theorem loadParent (h : Layout e a l) (v : Valid e m a) {mem : Mem} (cl : Clean e mem) :
    bytesLoaded (linkedBytes l.k l.preset (disp e l) (rootDisp e l)) e.base mem := by
  have hl := v.loaded
  rw [h.loaded] at hl
  apply bytesLoaded_of_agree hl.1
  intro j
  apply cl
  unfold Contract.code
  rw [h.text]
  apply offset_lt (by cases l.k <;> decide)
  rw [← linkedBytes_size l.k l.preset (disp e l) (rootDisp e l)]
  exact j.isLt

theorem atPC (h : Layout e a l) (v : Valid e m a) (cl : Clean e s.mem)
    (off : Nat) (i : Instr) (pc : s.rip = e.base + BitVec.ofNat 64 off)
    (ins : instrAt l.k l.preset (disp e l) (rootDisp e l) off = some i) (fit : off + i.len ≤ len l.k) : e.fetch s = some i := by
  have high : len l.k ≤ 112 := by cases l.k <;> decide
  have got := fetchAt_of_loaded _ _ _ _ off _ (loadParent h v cl) pc ins
    (by rw [linkedBytes_size]; exact fit) (by omega)
  rw [h.code]
  unfold fetch
  rw [got]

end Lantern.Proofs.X86_64.ValidatorReward
