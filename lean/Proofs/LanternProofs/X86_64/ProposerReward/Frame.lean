import LanternProofs.X86_64.ProposerReward.Program

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)

structure Site extends base : ValidatorReward.Site where
  target : Val

def frame (e : Contract.Env) := rsp e - 24#64
def tmp (e : Contract.Env) := slot e 16
def args (e : Contract.Env) (a : Args) := redirect a (tmp e)
def disp (e : Contract.Env) (l : Site) := l.target - (e.base + 18#64)

def child (e : Contract.Env) (l : Site) (s : Cpu) : Contract.Env :=
  let c := {e with base := l.target, textSize := 112,entryOffset := 0,cpu := s,bound := 184,valid := True}
  let b := l.base
  { c with fetch := ValidatorReward.fetch c b
           loaded := fun mem => bytesLoaded (ValidatorReward.linkedBytes b.k b.preset
             (ValidatorReward.disp c b) (ValidatorReward.rootDisp c b)) l.target mem ∧
             (ValidatorReward.child c b s).loaded mem ∧ bytesLoaded rootBytes b.root mem ∧
             (b.k = false → bytesLoaded (ValidatorReward.incBytes b) b.inc mem) }

def fetch (e : Contract.Env) (l : Site) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes (disp e l)) (instrAt (disp e l)) e.base s with
  | some i => some i
  | none => (child e l e.cpu).fetch s

structure Layout (e : Contract.Env) (a : Args) (l : Site) : Prop where
  fork : l.k = true
  text : e.textSize = 52
  entry : e.entryOffset = 0
  bound : e.bound = 208 + 8
  valid : e.valid = True
  reach : disp e l = ((disp e l).setWidth 32).signExtend 64
  name : e.calleeName l.target = "lantern_get_base_reward"
  canon : canonical l.target = true
  perm : ∀ q, (q - l.target).toNat < 112 →
    e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q
  disjoint : ∀ p, Contract.code e p → ¬(p - l.target).toNat < 112 ∧ ¬images l.base.toSite p ∧ ¬(p-l.root).toNat < 71
  chain : ValidatorReward.Layout (child e l e.cpu) a l.base
  code : e.fetch = fetch e l
  loaded : e.loaded = (fun mem => bytesLoaded (linkedBytes (disp e l)) e.base mem ∧ (child e l e.cpu).loaded mem)
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : ∀ p, Within a.state a.stateBytes p → e.authority.readable p
  scratch : ∀ p, Within a.scratch a.scratchBytes p →
    e.authority.readable p ∧ e.authority.writable p

abbrev Valid (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) (readable m a) (Within a.out 8) e m

variable {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem room (h : Layout e a l) (v : Valid e m a) :
    64 ≤ (rsp e).toNat ∧ (rsp e).toNat + 8 ≤ 2^64 := by
  have hv := v.stackFits
  rw [h.bound] at hv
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
    stack e p ↔ Within ((rsp e).toNat - 208) (208+8) p := by
  have hv := v.stackFits
  rw [h.bound] at hv
  change 208+8 ≤ (rsp e).toNat + 8 ∧ (rsp e).toNat + 8 ≤ 2^64 at hv
  have eq : stackLow e = rsp e - addr (208) := by
    unfold stackLow rsp
    rw [h.bound]
    unfold addr;bv_omega
  unfold stack Within
  rw [eq,h.bound,BitVec.toNat_sub,val_sub_toNat_lt (by omega) (by omega)]
  have := p.isLt
  omega
theorem slotIn (h : Layout e a l) (v : Valid e m a) (j : Nat) (hj : j ≤ 64) (p : Val)
    (hp : Within (slot e j) 8 p) : stack e p := by
  rw [stackIff h v]
  rw [slotNat h v j hj] at hp
  have := room h v
  unfold Within at *
  omega

theorem tmpSlot (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    Room a (tmp e) := by
  have ft := slotFits h v 16 (by omega)
  have al : tmp e % 8 = 0 := by
    have sp := room h v
    have al : (rsp e).toNat % 16 = 8 := v.aligned
    rw [tmp,slotNat h v 16 (by omega)]
    omega
  rcases ent.base.balance with ⟨_,_,lo,_,_,scr,_,_,_,_,_,_,_,_,st,_,_,en,_,be,sz,_⟩
  have scr2 := scr.2
  change 8 ≤ GetTotalActiveBalance.scratchSize m a.toArgs ∧
    Fits a.scratch (GetTotalActiveBalance.scratchSize m a.toArgs) at scr2
  have ht : 0 < a.stateBytes := by
    have pos : 0 < GetTotalActiveBalance.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    omega
  refine ⟨⟨al,ft,?_,?_⟩,?_⟩
  · exact BaseReward.apart_of_not_both_within ft st (by decide) ht
      (fun p t u => h.separate p (.inl (.inl u)) (slotIn h v 16 (by omega) p t))
  · exact BaseReward.apart_of_not_both_within ft (by rw [sz]; exact scr2.2) (by decide) (by omega)
      (fun p t u => h.separate p (.inl (.inr (.inl u))) (slotIn h v 16 (by omega) p t))

  · exact BaseReward.apart_of_not_both_within ft ent.base.fits (by decide) (by decide)
      (fun p t u => h.separate p (.inr u) (slotIn h v 16 (by decide) p t))

def Clean (e : Contract.Env) (mem : Mem) := ∀ p, Contract.code e p → mem.read p = e.cpu.mem.read p

theorem cleanStack (v : Valid e m a) {mem : Mem}
    (out : ∀ p, ¬stack e p → mem.read p = e.cpu.mem.read p) : Clean e mem :=
  fun p hp => out p (fun q => (v.stackApart p q).1 hp)

theorem offset_lt {b : Val} {n i : Nat} (sz : n ≤ 2^64) (lt : i < n) :
    (b + BitVec.ofNat 64 i - b).toNat < n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact lt

theorem loadParent (h : Layout e a l) (v : Valid e m a) {mem : Mem} (cl : Clean e mem) :
    bytesLoaded (linkedBytes (disp e l)) e.base mem := by
  have hl := v.loaded
  rw [h.loaded] at hl
  apply bytesLoaded_of_agree hl.1
  intro j
  apply cl
  unfold Contract.code
  rw [h.text]
  apply offset_lt (by decide)
  rw [← linkedBytes_size (disp e l)]
  exact j.isLt

theorem atPC (h : Layout e a l) (v : Valid e m a) (cl : Clean e s.mem)
    (off : Nat) (i : Instr) (pc : s.rip = e.base + BitVec.ofNat 64 off)
    (ins : instrAt (disp e l) off = some i) (fit : off + i.len ≤ 52) : e.fetch s = some i := by
  have high : 52 ≤ 112 := by decide
  have got := fetchAt_of_loaded _ _ _ _ off _ (loadParent h v cl) pc ins
    (by rw [linkedBytes_size]; exact fit) (by omega)
  rw [h.code]
  unfold fetch
  rw [got]

end Lantern.Proofs.X86_64.ProposerReward
