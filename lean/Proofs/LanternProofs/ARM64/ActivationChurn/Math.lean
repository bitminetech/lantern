import LanternProofs.ARM64.ActivationChurn.Load

namespace Lantern.Proofs.ARM64.ActivationChurn

open Lantern.Proofs.ARM64.BalanceChurn (canRead_of_perm_mono read64_of_holdsU64 u64At_eq_of_agree within_of_add)
open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ActivationChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Kind} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

theorem configFit (ent : Entry k m a) (off : Nat) (ok : off = capOffset k) :
    Fits (a.config + off) 8 := by
  have cfg : a.config + 1928 ≤ 2^64 := ent.cfg
  have ub : capOffset k ≤ 1384 := by cases k <;> decide
  unfold Fits
  omega

theorem readConfig (v : Valid k e m a) (ent : Entry k m a) (r : Resume k e m a t)
    (off : Nat) (ok : off = capOffset k) :
    t.mem.canRead (addr (a.config + off)) 8 = true ∧
    t.mem.read64 (addr (a.config + off)) = BitVec.ofNat 64 (u64At m (a.config + off)) := by
  have fit := configFit ent off ok
  have inc (j : Nat) (hj : j < 8) : readable k m a (addr (a.config + off) + BitVec.ofNat 64 j) := by
    right
    subst off; exact within_of_add fit hj
  refine ⟨canRead_of_perm_mono r.perm r.lazy _ _ (canRead8_of_canRead1 _ _ fun j hj =>
    v.readPerm _ (inc j hj)),?_⟩
  have lt := GetTotalActiveBalance.u64At_lt m (a.config + off)
  apply read64_of_holdsU64 _ _ _ fit lt
  refine ⟨lt,u64At_eq_of_agree ?_⟩
  intro j hj
  unfold addr
  rw [BitVec.ofNat_add (a.config + off)]
  exact r.outside _ (fun hs => (v.stackApart _ hs).2.1 (inc j hj))

theorem step_csel_cc (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .CC) s
    let res := if ConditionHolds .CC s.pstate then s.readReg64 (.gpr rn) else s.readReg64 (.gpr rm)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = res ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .CC) s =
      (s.writeReg64 (.gpr rd)
        (if ConditionHolds .CC s.pstate then s.readReg64 (.gpr rn) else s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect,
      Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _


def mathTrace (k : Kind) (a : Args) (b sp : BitVec 64) : List Event :=
  [⟨b + BitVec.ofNat 64 (resumePC k + 12),sp - 48#64,[⟨false,addr (a.config + capOffset k),8⟩],none⟩,
   ⟨b + BitVec.ofNat 64 (resumePC k + 16),sp - 48#64,[],none⟩,
   ⟨b + BitVec.ofNat 64 (resumePC k + 20),sp - 48#64,[],none⟩] ++
   (match k with
    | .balance => [⟨b + 48#64,sp - 48#64,[⟨false,sp - 16#64,8⟩],none⟩]
    | .exit => []) ++
  [⟨b + BitVec.ofNat 64 (tailPC k - 8),sp - 48#64,[⟨true,addr a.out,8⟩],none⟩,
   ⟨b + BitVec.ofNat 64 (tailPC k - 4),sp - 48#64,[],none⟩]

structure Computed (k : Kind) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (t start stop : Arm64.State) : Prop where
  run : stop.status = .Running
  pc : stop.pc = e.base + BitVec.ofNat 64 (tailPC k)
  sp : stop.sp = e.state.sp - 48#64
  mem : stop.mem = t.mem.write64 (addr a.out) (BitVec.ofNat 64 (limit k m a))
  saved : ∀ i, 18 ≤ i → i ≤ 28 → stop.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  status : (stop.readReg64 (argReg 0)).toNat = Status.OK
  small : limit k m a < 2^64
  lift : ∀ f ev, DWalk e.prog e.mkEvent 0 stop f ev →
    DWalk e.prog e.mkEvent 0 start f (mathTrace k a e.base e.state.sp ++ ev)

theorem progBounds (h : Layout k e a l) : e.prog.base = e.base ∧ e.prog.code.length = e.textBytes := by
  rw [h.code,ofWords_code_length,h.text]
  exact ⟨rfl,by cases k <;> rfl⟩


end Lantern.Proofs.ARM64.ActivationChurn
