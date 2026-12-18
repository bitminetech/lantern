import LanternProofs.ARM64.ChurnUpdate.Call

namespace Lantern.Proofs.ARM64.ChurnUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


abbrev Site := Lantern.Proofs.ARM64.ActivationChurn.Site
variable {l : Site}

def childSize (a : Args) := if later a then 88 else 68
def depth (a : Args) := if later a then 112 else 160
def childWords (e : Env) (a : Args) (l : Site) :=
  if later a then Lantern.Proofs.ARM64.BalanceChurn.linkedWords .exit (target e a) l.callee
  else Lantern.Proofs.ARM64.ActivationChurn.linkedWords .balance (target e a) l.target

def sub (e : Env) (a : Args) (l : Site) (s : State) : Env :=
  { e with state := s, base := target e a, entryOffset := 0, textBytes := childSize a, prog := Program.ofWords (target e a) (childWords e a l), stackBytes := depth a, mkEvent := mkEvent }

def nested (l : Site) (p : Reference.Address) := Within l.callee.toNat l.extent p ∨
  Within l.epoch.toNat 24 p ∨ Within l.slot.toNat 20 p

def layer (e : Env) (a : Args) (l : Site) (s : State) (b : Lantern.Reference.BalanceChurn.Args) : Prop :=
  if later a then Lantern.Proofs.ARM64.BalanceChurn.Layout .exit (sub e a l s) b l.toSite
  else Lantern.Proofs.ARM64.ActivationChurn.Layout .balance (sub e a l s) b l

structure Layout (e : Env) (a : Args) (l : Site) : Prop where
  loaded : (sub e a l e.state).prog.CodeLoaded e.state.mem
  fits : Fits (target e a).toNat (childSize a)
  free : ∀ p, image (sub e a l e.state) p → ¬stack e p ∧ ¬writable .exit a p ∧ ¬image e p
  inner : layer e a l e.state a.toLimit
  middle : later a = false → ∀ p, Within l.target.toNat 88 p → ¬stack e p ∧ ¬writable .exit a p ∧ ¬image e p
  images : ∀ p, nested l p → ¬stack e p ∧ ¬writable .exit a p ∧ ¬image e p
  separate : ∀ p, argumentByte a p → ¬stack e p
  scratch : ∀ p, Within a.scratch a.scratchBytes p →
    e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true

theorem spNat (h : Call e m a s) : s.sp.toNat = low e := by
  rw [h.sp,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have := e.state.sp.isLt
  unfold low; omega

theorem stackSub (ha : admitted e m a) (h : Call e m a s) {q : Reference.Address}
    (hs : stack (sub e a l s) q) : stack e q ∧ q.toNat < low e := by
  change s.sp.toNat - depth a ≤ q.toNat ∧ q.toNat < s.sp.toNat at hs
  have hd : depth a ≤ 160 := by unfold depth;split <;> decide
  rw [stack,ha.2.stackBytes]
  have := spNat h
  unfold low at *
  omega

theorem tmpIn (ha : admitted e m a) {q : Reference.Address} (ht : Within (tmp e) 8 q) : stack e q :=
  localByte ha (i:=48) (by decide) ht

theorem noTmp (ha : admitted e m a) (h : Call e m a s) {q : Reference.Address}
    (hs : stack (sub e a l s) q) : ¬Within (tmp e) 8 q := by
  have := (stackSub ha h hs).2
  unfold Within tmp;omega

theorem separate (ha : admitted e m a) (hl : Layout e a l) (h : Call e m a s)
    (p : Reference.Address) (hp : Lantern.Reference.BalanceChurn.argumentByte (childArgs a (tmp e)) p) (hs : stack (sub e a l s) p) : False := by
  have u := (stackSub ha h hs).1
  rcases hp with (b|b|b)|b
  · exact hl.separate p (.inl (.inl (.inl b))) u
  · exact hl.separate p (.inl (.inl (.inr (.inl b)))) u
  · exact noTmp ha h hs b
  · exact hl.separate p (.inl (.inr b)) u

theorem migrate {b : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    (loaded : (Arm64.Program.ofWords b ws).CodeLoaded e.state.mem)
    (len : 4 * ws.length = n) (valid : Fits b.toNat n)
    (apart : ∀ p, Within b.toNat n p → ¬stack e p) (ha : admitted e m a) (pre : Call e m a s) :
    (Arm64.Program.ofWords b ws).CodeLoaded s.mem := by
  refine Lantern.Proofs.ARM64.BalanceChurn.codeLoaded_of_mem_eq loaded (fun i hi => (pre.outside _ (apart _ ?_)).trans (ha.2.memory _).symm) pre.stable.perm pre.stable.lazy
  rw [ofWords_code_length] at hi
  unfold Fits at valid
  change Within b.toNat n (b + BitVec.ofNat 64 i)
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega


def reads (a : Args) (b : Reference.Memory) (t : Nat) (q : Reference.Address) :=
  if later a then Lantern.Reference.BalanceChurn.readable .exit b (childArgs a t) q
  else Lantern.Reference.ActivationChurn.readable .balance b (childArgs a t) q

abbrev ValidChild (e : Env) (a : Args) (l : Site) (s : State) :=
  Admissible (Lantern.Reference.BalanceChurn.argsList (childArgs a (tmp e))) (depth a)
    (reads a s.mem.read8 (tmp e)) (Within (tmp e) 8) (sub e a l s) s.mem.read8

theorem childRead (he : Entry .exit m a) (inp : SameExit m s.mem.read8 a) {t : Nat} {p : Reference.Address}
    (hr : reads a s.mem.read8 t p) : readable a p := by
  apply exitRead he
  unfold reads at hr
  have eq := inp.limits.readable_iff t p
  unfold limitKind at eq ⊢
  by_cases g : a.fork = .gloas
  · simp only [later,g,decide_true,ite_true] at eq hr ⊢
    exact .inl (eq.mp hr)
  · simp only [later,g,decide_false,Bool.false_eq_true,ite_false] at eq hr ⊢
    exact Or.imp eq.mp id hr

theorem movePerm (h : Call e m a s) (p : Reference.Address)
    (good : e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true) :
    s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true :=
  ⟨h.stable.read good.1,(Lantern.Proofs.ARM64.BalanceChurn.canWrite_of_perm_eq h.stable.perm p 1).trans good.2⟩

theorem valid (ha : admitted e m a) (he : Entry .exit m a) (hl : Layout e a l)
    (h : Call e m a s) : ValidChild e a l s := by
  have inp := h.inputs ha he
  have loaded : (sub e a l s).prog.CodeLoaded s.mem := by
    apply migrate hl.loaded _ hl.fits (fun p hp => (hl.free p hp).1) ha h
    unfold childWords childSize;split <;> rfl
  have sp := spNat h
  have room := ha.2.stackRoom
  refine ⟨loaded,hl.fits,h.running,by change s.pc = target e a + 0#64;rw [h.pc,BitVec.add_zero],
    fun _ => rfl,by change 4 ≤ 8;decide,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 4 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact h.x0
    · exact h.x1
    · exact h.x2
    · exact h.x3
  · intro x hx
    change x ∈ [a.state,a.config,a.scratch,tmp e] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx|hx|hx|rfl
    · exact ha.2.argFit x (by simp [argsList,hx])
    · exact ha.2.argFit x (by simp [argsList,hx])
    · exact ha.2.argFit x (by simp [argsList,hx])
    · have := lowFit ha;unfold Fits at this;unfold tmp;omega
  · exact sp.symm ▸ lowAligned ha
  · change depth a ≤ s.sp.toNat
    unfold low at sp
    unfold depth;split <;> omega
  · intro p hp
    have u := (stackSub ha h hp).1
    exact ⟨fun hi => (hl.free p hi).1 u,
      fun r => (ha.2.stackApart p u).2.1 (childRead he inp r),noTmp ha h hp⟩
  · exact fun p hp hi => (hl.free p hi).1 (tmpIn ha hp)
  · exact fun p hp => movePerm h p (ha.2.stackPerm p (stackSub ha h hp).1)
  · exact fun p hp => h.stable.read (ha.2.readPerm p (childRead he inp hp))
  · exact fun p hp => movePerm h p (ha.2.stackPerm p (tmpIn ha hp))

end Lantern.Proofs.ARM64.ChurnUpdate
