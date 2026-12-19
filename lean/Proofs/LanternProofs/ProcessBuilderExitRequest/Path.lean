import LanternProofs.ProcessBuilderExitRequest.Decision

namespace Lantern.Proofs.ProcessBuilderExitRequest
open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open EthLib.Consensus (Builder BuilderPendingWithdrawal BuilderPendingPayment findBuilderByPubkey
  processBuilderExitRequest getBuilder isActiveBuilder getCurrentEpoch getPendingBalanceToWithdrawForBuilder
  initiateBuilderExit pendingBuilderTotal owedBy liftAccessor liftArith FAR_FUTURE_EPOCH)
open EthLib.Base
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
variable {m b c : Memory} {a : Args} {i j k p q n acc : Nat}

def cap := 2^64

def pack (v : Vector UInt8 48) (k : Nat) : Nat :=
  v[k]!.toNat + 256 * (v[k+1]!.toNat + 256 * (v[k+2]!.toNat + 256 * v[k+3]!.toNat))

def key (a : Args) (i k : Nat) := pack (a.builder i).pubkey.bytes k
def want (a : Args) (k : Nat) := pack a.query.pubkey.bytes k
def byte (a : Args) (i k : Nat) := (a.builder i).executionAddress[k]!.toNat
def source (a : Args) (k : Nat) := a.query.sourceAddress[k]!.toNat
def active (a : Args) (i : Nat) := (a.builder i).depositEpoch.toNat < a.finalized.toNat
def far (a : Args) (i : Nat) := (a.builder i).withdrawableEpoch = FAR_FUTURE_EPOCH
instance : Decidable (active a i) := by unfold active;infer_instance
instance : Decidable (far a i) := by unfold far;infer_instance

inductive Block where
  | init
  | search (i : Nat)
  | beginKey (i : Nat)
  | keyAt (i k : Nat)
  | keyNext (i k : Nat)
  | hit (i : Nat)
  | advance (i : Nat)
  | checkDeposit (i : Nat)
  | checkExit (i : Nat)
  | beginAddress (i : Nat)
  | addressAt (i k : Nat)
  | addressNext (i k : Nat)
  | beginQueue (i : Nat)
  | queue (i j acc : Nat)
  | owner (pay : Bool) (i j acc : Nat)
  | credit (pay : Bool) (i j acc : Nat)
  | bump (pay : Bool) (i j acc : Nat)
  | beginPay (i acc : Nat)
  | balance (i acc : Nat)
  | epochAt (i : Nat)
  | write (i : Nat)
  | valid
  | invalid
  | done (o : Outcome)

abbrev Tape := List Block

def limit (a : Args) (pay : Bool) := if pay then length a else a.count

def permitted (a : Args) : Block → Prop
  | .init | .valid | .invalid => True
  | .done _ => False
  | .search i => i ≤ a.size
  | .beginKey i | .hit i | .advance i | .checkDeposit i | .checkExit i
  | .beginAddress i | .beginQueue i | .epochAt i => i < a.size
  | .keyAt i k | .keyNext i k => i < a.size ∧ k%4 = 0 ∧ k+4 ≤ 48
  | .addressAt i k | .addressNext i k => i < a.size ∧ k < 20
  | .queue i j acc => i < a.size ∧ j ≤ a.count ∧ acc < cap
  | .owner pay i j acc | .credit pay i j acc | .bump pay i j acc =>
      i < a.size ∧ j < limit a pay ∧ acc < cap
  | .beginPay i acc | .balance i acc => i < a.size ∧ acc < cap
  | .write i => i < a.size ∧ deadline a < cap

def next (a : Args) : Block → Block
  | .init => .search 0
  | .search i => if i = a.size then .valid else .beginKey i
  | .beginKey i => .keyAt i 0
  | .keyAt i k => if key a i k = want a k then .keyNext i k else .advance i
  | .keyNext i k => if k+4 = 48 then .hit i else .keyAt i (k+4)
  | .hit i => .checkDeposit i
  | .advance i => .search (i+1)
  | .checkDeposit i => if active a i then .checkExit i else .valid
  | .checkExit i => if far a i then .beginAddress i else .valid
  | .beginAddress i => .addressAt i 0
  | .addressAt i k => if byte a i k = source a k then .addressNext i k else .valid
  | .addressNext i k => if k+1 = 20 then .beginQueue i else .addressAt i (k+1)
  | .beginQueue i => .queue i 0 0
  | .queue i j acc => if j = a.count then .beginPay i acc else .owner false i j acc
  | .owner pay i j acc =>
      if (item a pay j).builderIndex.toNat = i then .credit pay i j acc else .bump pay i j acc
  | .credit pay i j acc =>
      let more := acc+(item a pay j).amount.toNat
      if more < cap then .bump pay i j more else .invalid
  | .bump pay i j acc =>
      if pay then
        if j+1 = length a then .balance i acc else .owner true i (j+1) acc
      else .queue i (j+1) acc
  | .beginPay i acc => .owner true i 0 acc
  | .balance i acc => if acc = 0 then .epochAt i else .valid
  | .epochAt i => if deadline a < cap then .write i else .invalid
  | .write i => .done (.update i (deadline a))
  | .valid => .done .unchanged
  | .invalid => .done .overflow
  | .done o => .done o

def Allowed (a : Args) (l : Tape) := ∀ x ∈ l, permitted a x
inductive Path (a : Args) (o : Outcome) : Block → Tape → Prop
  | stop : Path a o (.done o) []
  | step {p path} : permitted a p → Path a o (next a p) path → Path a o p (p::path)

theorem Path.allowed {o : Outcome} {s : Block} {l : Tape} (h : Path a o s l) : Allowed a l := by
  induction h with
  | stop => simp [Allowed]
  | step hp _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hp
    · exact ih _ hx

def Reaches (a : Args) (o : Outcome) (s : Block) (n : Nat) :=
  ∃ l, Path a o s l ∧ l.length ≤ n
variable {o : Outcome} {s : Block}
theorem Reaches.weaken (h : Reaches a o s n) (le : n ≤ k) : Reaches a o s k := by
  obtain ⟨l,h,u⟩ := h
  exact ⟨l,h,Nat.le_trans u le⟩
theorem before (hs : permitted a s) (h : Reaches a o (next a s) n) : Reaches a o s (n+1) := by
  obtain ⟨l,h,u⟩ := h
  exact ⟨s::l,.step hs h,Nat.succ_le_succ u⟩
theorem valid (a : Args) : Reaches a .unchanged .valid 1 := ⟨_,.step True.intro .stop,by decide⟩
theorem invalid (a : Args) : Reaches a .overflow .invalid 1 := ⟨_,.step True.intro .stop,by decide⟩

end Lantern.Proofs.ProcessBuilderExitRequest
