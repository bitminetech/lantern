import LanternProofs.ARM64.BuilderPaymentQuorum.Program

namespace Lantern.Proofs.ARM64.BuilderPaymentQuorum

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BuilderPaymentQuorum Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem



abbrev cell (e : Contract.Env) (i : Nat) := e.state.sp - BitVec.ofNat 64 (112-8*i)
def savedReg (i : Nat) := if i < 2 then i+29 else i+17

def Saved (e : Contract.Env) (mem : Arm64.Memory) (n : Nat) :=
  ∀ i < n, mem.read64 (cell e i) = e.state.readReg64 (argReg (savedReg i))

structure Frame (e : Contract.Env) (mem : Arm64.Memory) (n : Nat) : Prop where
  saved : Saved e mem n
  perm : ∀ p, mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → mem.isLazyFree p = false
  outside : ∀ p, ¬stack e p → mem.read8 p = e.state.mem.read8 p

variable {k : Preset} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {mem : Arm64.Memory} {n : Nat}

theorem cellIn (v : Valid k e m a) (i : Nat) (hi : i < 13) (j : Nat) (hj : j < 8) :
    stack e (cell e i + BitVec.ofNat 64 j) := by
  have := v.stackRoom
  unfold stack cell
  rw [v.stackBytes,bv64_sub_off_add_j_toNat _ (by omega) _ (by omega) (by omega) _ hj]
  omega

theorem Frame.push (v : Valid k e m a) (h : Frame e mem n) (hi : n < 12) :
    Frame e (mem.write64 (cell e n) (e.state.readReg64 (argReg (savedReg n)))) (n+1) := by
  refine ⟨?_,fun p => (perm_write64 ..).trans (h.perm p),
    fun p hp => isLazyFree_write64_false _ _ _ _ (h.lazy p hp),?_⟩
  · intro i il
    by_cases eq : i = n
    · subst i;exact read64_write64 _ _ _
    · have := v.stackRoom
      rw [read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj _ (by omega) (112-8*i)
        (112-8*n) (by omega) (by omega) (by omega) (by omega) (by omega))]
      exact h.saved _ (by omega)
  · intro p hp
    rw [read8_write64_ne_of_forall mem (cell e n) _ p (fun j hj eq => hp (eq.symm ▸ cellIn v n (by omega) j hj))]
    exact h.outside p hp

theorem Frame.write (v : Valid k e m a) (h : Frame e mem n) (i : Nat) (hi : i < 12) :
    mem.canWrite (cell e i) 8 = true := by
  rw [canWrite_of_perm_eq h.perm]
  exact canWrite8_of_canWrite1 _ _ fun j hj => (v.stackPerm _ (cellIn v i (by omega) j hj)).2

theorem Frame.loaded (h : Layout k e a l) (hadm : Valid k e m a) (f : Frame e mem n) :
    e.prog.CodeLoaded mem := by
  have hText := h.text
  have hProg := h.code
  refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) f.perm f.lazy
  apply f.outside
  have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
    have hb : e.prog.base = e.base := by rw [hProg]; rfl
    have hlen : e.prog.code.length = 144 := by rw [hProg, ofWords_code_length]; cases k <;> rfl
    unfold image Within; rw [hb]
    have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      have hpl := hadm.placed; rw [hText] at hpl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
    rw [htoNat, hText]; rw [hlen] at hi; omega
  exact fun hst => (hadm.stackApart _ hst).1 himg

def preTrace (b sp c : BitVec 64) : List Event :=
  [⟨b,sp,[⟨true,sp - 112#64,8⟩,⟨true,sp - 104#64,8⟩],none⟩,
   ⟨b + 4#64,sp - 112#64,[],none⟩,
   ⟨b + 8#64,sp - 112#64,[⟨true,sp - 96#64,8⟩,⟨true,sp - 88#64,8⟩],none⟩,
   ⟨b + 12#64,sp - 112#64,[⟨true,sp - 80#64,8⟩,⟨true,sp - 72#64,8⟩],none⟩,
   ⟨b + 16#64,sp - 112#64,[⟨true,sp - 64#64,8⟩,⟨true,sp - 56#64,8⟩],none⟩,
   ⟨b + 20#64,sp - 112#64,[⟨true,sp - 48#64,8⟩,⟨true,sp - 40#64,8⟩],none⟩,
   ⟨b + 24#64,sp - 112#64,[⟨true,sp - 32#64,8⟩,⟨true,sp - 24#64,8⟩],none⟩,
   ⟨b + 28#64,sp - 112#64,[],none⟩,
   ⟨b + 32#64,sp - 112#64,[],none⟩,
   ⟨b + 36#64,sp - 112#64,[],some c⟩]

structure Pre (e : Contract.Env) (a : Args) (l : Site) (s : Arm64.State) : Prop where
  run : s.status = .Running
  pc : s.pc = l.callee
  sp : s.sp = e.state.sp - 112
  x0 : s.readReg64 (argReg 0) = addr a.state
  x1 : s.readReg64 (argReg 1) = addr a.scratch
  x2 : s.readReg64 (argReg 2) = e.state.sp - 16
  lr : s.readReg64 (argReg 30) = e.base + 40
  x18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  dst : s.readReg64 (argReg 19) = addr a.out
  saved : Saved e s.mem 12
  perm : ∀ p, s.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false
  outside : ∀ p, ¬stack e p → s.mem.read8 p = e.state.mem.read8 p
  lift : ∀ f ev, DWalk e.prog e.mkEvent 1 s f ev →
    DWalk e.prog e.mkEvent 0 e.state f (preTrace e.base e.state.sp l.callee ++ ev)

end Lantern.Proofs.ARM64.BuilderPaymentQuorum
