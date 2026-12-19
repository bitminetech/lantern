import LanternProofs.SlashingPenaltyMemory

namespace Lantern.Proofs.ProcessSlashings

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessSlashings
open EthLib.Consensus (Validator processSlashings getTotalActiveBalance getCurrentEpoch)
open EthLib.Consensus (TransitionError AccessorError getBalance getValidatorAt decreaseBalance
  liftArith liftAccessor applySlashingPenalty applySlashingPenaltyElectra slashingsSum)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked mulChecked divChecked)
open GetEligibleValidatorIndices (toEthLibPreset item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {xs ys : Array UInt64} {err : Nat}
variable {m b c : Memory} {a : Args} {s : Pre a} {p n i j k : Nat}


inductive Block where
  | scratch | init | test | activation (i : Nat) | exit (i : Nat) | sum (i : Nat)
  | commit | next | floor | raise | setup | recent (i : Nat) | storeSum | bump0
  | recent1 (i : Nat) | recent2 (i : Nat) | recent3 (i : Nat) | bump
  | multiply | cap | limit | fork | rate | enter | scan | flag (i : Nat) | due (i : Nat)
  | product (i : Nat) | forked | older | extra | balance (i : Nat) | clip | write (i : Nat)
  | advance | done | invalid | short

abbrev Tape := List Block

def permitted (a : Args) : Block → Prop
  | .activation i | .exit i | .sum i | .flag i | .due i | .product i | .balance i | .write i =>
    i < a.validators
  | .recent i | .recent1 i | .recent2 i | .recent3 i => i+4 ≤ window a.preset
  | _ => True

def Allowed (a : Args) (l : Tape) := ∀ x ∈ l, permitted a x

theorem allowHead (a : Args) (x : Block) (l : Tape) :
    Allowed a (x::l) ↔ permitted a x ∧ Allowed a l := by simp [Allowed]

theorem allowJoin (a : Args) (l r : Tape) :
    Allowed a (l++r) ↔ Allowed a l ∧ Allowed a r := by simp [Allowed,or_imp,forall_and]




inductive EndAt where
  | done | invalid | short

instance (a : Args) (i : Nat) : Decidable (valid a i) := by unfold valid;infer_instance

def payEnd (a : Args) : Nat → Nat → EndAt
  | 0, _ => .done
  | n+1, i => if selected a i then
      if valid a i then payEnd a n (i+1) else .invalid
    else payEnd a n (i+1)

def checks (a : Args) (i : Nat) : Tape :=
  .flag i :: if slashed a i = false then [] else [.due i]

def cost (a : Args) (i : Nat) : Tape :=
  .product i :: if 2^64 ≤ product a i then [] else
    .forked :: if modern a.fork then [] else
    .older :: if 2^64 ≤ penalty a i then [] else [.extra]

def charge (a : Args) (i : Nat) (xs : Array UInt64) : Tape :=
  .balance i :: if penalty a i ≤ bal xs i then [.write i] else [.clip,.write i]

def payments (a : Args) : Nat → Nat → Array UInt64 → Tape
  | 0, _, _ => [.scan,.done]
  | n+1, i, xs =>
    .scan :: (checks a i ++
      if selected a i then cost a i ++
        if valid a i then charge a i xs ++ (.advance :: payments a n (i+1) (debit a i xs))
        else [.invalid]
      else .advance :: payments a n (i+1) xs)

def enterPlan (a : Args) : Tape := .enter :: payments a a.validators 0 a.balances
def forkPlan (a : Args) : Tape :=
  .fork :: if modern a.fork = false then enterPlan a else .rate :: enterPlan a
def multiplyPlan (a : Args) : Tape :=
  .multiply :: if 2^64 ≤ scaled a then [.invalid] else
    .cap :: if scaled a < stake a then forkPlan a else .limit :: forkPlan a

def groups (a : Args) : Nat → Nat → Nat → Tape
  | 0, _, _ => multiplyPlan a
  | n+1, i, acc =>
    .recent i :: if 2^64 ≤ acc+(a.slashes i).toNat then [.invalid] else
    .storeSum :: .bump0 :: .recent1 i ::
    if 2^64 ≤ acc+(a.slashes i).toNat+(a.slashes (i+1)).toNat then [.invalid] else
    .storeSum :: .bump0 :: .recent2 i ::
    if 2^64 ≤ acc+(a.slashes i).toNat+(a.slashes (i+1)).toNat+(a.slashes (i+2)).toNat
      then [.invalid] else
    .storeSum :: .bump0 :: .recent3 i ::
    if 2^64 ≤ acc+(a.slashes i).toNat+(a.slashes (i+1)).toNat+(a.slashes (i+2)).toNat+
        (a.slashes (i+3)).toNat then [.invalid] else
    .storeSum :: .bump :: groups a n (i+4)
      (acc+(a.slashes i).toNat+(a.slashes (i+1)).toNat+(a.slashes (i+2)).toNat+(a.slashes (i+3)).toNat)

def settle (a : Args) : Tape :=
  .floor :: (if 1000000000 ≤ total a then [] else [.raise]) ++
    (.setup :: groups a (window a.preset / 4) 0 0)

def scan (a : Args) : Nat → Nat → Nat → Tape
  | 0, _, _ => .test :: settle a
  | n+1, i, acc =>
    .test :: .activation i ::
      if current a < (a.activation i).toNat then .next :: scan a n (i+1) acc
      else .exit i :: if (a.exitEpoch i).toNat ≤ current a then .next :: scan a n (i+1) acc
      else .sum i :: if 2^64 ≤ acc+(a.effective i).toNat then [.invalid]
        else .commit :: .next :: scan a n (i+1) (acc+(a.effective i).toNat)


def routePlan (a : Args) : Tape :=
  .scratch :: if a.capacity < need a then [.short] else .init :: scan a a.validators 0 0

def scaledEnd (a : Args) : EndAt :=
  if 2^64 ≤ scaled a then .invalid else payEnd a a.validators 0
def lastFor (a : Args) : EndAt := if 2^64 ≤ total a then .invalid else scaledEnd a

inductive Schedule (a : Args) : EndAt → Tape → Prop
  | go : Schedule a (if sufficient a then lastFor a else .short) (routePlan a)

theorem scheduleExists (a : Args) : ∃ last path, Schedule a last path := ⟨_,_,.go⟩

theorem payBounds (fuel : i+n = a.validators) (xs : Array UInt64) :
    Allowed a (payments a n i xs) ∧ (payments a n i xs).length ≤ 11*n+2 := by
  induction n generalizing i xs with
  | zero => simp [payments,Allowed,permitted]
  | succ n ih =>
    have hi : i < a.validators := by omega
    obtain ⟨ok,len⟩ := ih (i:=i+1) (by omega) xs
    obtain ⟨ok',len'⟩ := ih (i:=i+1) (by omega) (debit a i xs)
    have h : Allowed a (checks a i) ∧ (checks a i).length ≤ 2 := by
      unfold checks;split <;> simp [Allowed,permitted,hi]
    have g : Allowed a (cost a i) ∧ (cost a i).length ≤ 4 := by
      unfold cost;(repeat' split) <;> simp [Allowed,permitted,hi]
    have w : Allowed a (charge a i xs) ∧ (charge a i xs).length ≤ 3 := by
      unfold charge;split <;> simp [Allowed,permitted,hi]
    rw [payments]
    (repeat' split) <;> simp [allowHead,allowJoin,permitted,ok,ok',h.1,g.1,w.1,
      show Allowed a [] by simp [Allowed]] <;> omega

theorem groupBounds (fuel : i+4*n = window a.preset) (acc : Nat) :
    Allowed a (groups a n i acc) ∧ (groups a n i acc).length ≤ 12*n+11*a.validators+8 := by
  induction n generalizing i acc with
  | zero =>
    obtain ⟨ok,len⟩ := payBounds (a:=a) (Nat.zero_add _) a.balances
    rw [groups]
    unfold multiplyPlan forkPlan enterPlan
    (repeat' split) <;> simp [allowHead,permitted,ok,show Allowed a [] by simp [Allowed]] <;> omega
  | succ n ih =>
    have hi : i+4 ≤ window a.preset := by omega
    obtain ⟨ok,len⟩ := ih (i:=i+4) (by omega)
      (acc+(a.slashes i).toNat+(a.slashes (i+1)).toNat+(a.slashes (i+2)).toNat+(a.slashes (i+3)).toNat)
    rw [groups]
    (repeat' split) <;> simp [allowHead,permitted,hi,ok,show Allowed a [] by simp [Allowed]] <;> omega

theorem grouped (a : Args) : 0+4*(window a.preset / 4) = window a.preset := by
  cases a.preset <;> decide

theorem settleBounds (a : Args) :
    Allowed a (settle a) ∧ (settle a).length ≤ 11*a.validators+3*window a.preset+11 := by
  obtain ⟨ok,len⟩ := groupBounds (grouped a) 0
  unfold settle
  split <;> simp [allowHead,permitted,ok] <;> omega

theorem scanBounds (fuel : i+n = a.validators) (acc : Nat) :
    Allowed a (scan a n i acc) ∧ (scan a n i acc).length ≤ 6*n+11*a.validators+3*window a.preset+12 := by
  induction n generalizing i acc with
  | zero =>
    obtain ⟨ok,len⟩ := settleBounds a
    simp [scan,allowHead,permitted,ok]
    omega
  | succ n ih =>
    have hi : i < a.validators := by omega
    obtain ⟨ok,len⟩ := ih (i:=i+1) (by omega) acc
    obtain ⟨ok',len'⟩ := ih (i:=i+1) (by omega) (acc+(a.effective i).toNat)
    rw [scan]
    (repeat' split) <;> simp [allowHead,permitted,hi,ok,ok',show Allowed a [] by simp [Allowed]] <;> omega

theorem Schedule.bounds {last : EndAt} {path : Tape} (h : Schedule a last path) :
    Allowed a path ∧ path.length ≤ 17*a.validators+3*window a.preset+14 := by
  cases h
  unfold routePlan
  split
  · simp [Allowed,permitted]
  obtain ⟨ok,len⟩ := scanBounds (a:=a) (Nat.zero_add _) 0
  simp [allowHead,permitted,ok]
  omega

end Lantern.Proofs.ProcessSlashings
