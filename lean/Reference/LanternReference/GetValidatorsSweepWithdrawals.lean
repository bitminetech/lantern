import LanternReference.GetBuilderWithdrawals

namespace Lantern.Reference.GetValidatorsSweepWithdrawals

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Validator BeaconState Withdrawal getValidatorsSweepWithdrawals
  getCurrentEpoch getValidator getBalance getBalanceAfterWithdrawals credentialAddress
  isFullyWithdrawableValidator isPartiallyWithdrawableValidator withdrawalMaxEffectiveBalance
  TransitionError AccessorError appendWithdrawal liftArith liftAccessor)
open GetIndexForNewBuilder (toEthLibPreset u64At_lt slotsPerEpoch)
open WithdrawalAppend (addressAt word withdrawalAt)
open GetBuilderWithdrawals (listBytes maxCount Answer)

set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

inductive Era where
  | capella | deneb | electra | fulu | gloas
  deriving Repr, DecidableEq

def fork : Era → EthLib.Base.Fork
  | .capella => .shapella
  | .deneb => .dencun
  | .electra => .pectra
  | .fulu => .fusaka
  | .gloas => .glamsterdam

theorem supported (k : Era) : .shapella ≤ fork k := by cases k <;> decide

inductive Mode where
  | legacy | modern | gloas | legacyMin | modernMin | gloasMin
  deriving Repr, DecidableEq

def Mode.preset : Mode → Preset
  | .legacy | .modern | .gloas => .mainnet
  | _ => .minimal

structure Args where
  era : Era
  funds : Nat
  preset : Preset
  state : Nat
  number : Nat
  prior : Nat
  scratch : Nat
  out : Nat
  offset : Nat
  validators : Nat
  start : Nat
  slot : Nat
  used : Nat
  first : Nat
  capacity : Nat
  deriving Repr

def select : Preset → Era → Mode
  | .mainnet, .capella | .mainnet, .deneb => .legacy
  | .mainnet, .gloas => .gloas
  | .mainnet, _ => .modern
  | .minimal, .capella | .minimal, .deneb => .legacyMin
  | .minimal, .gloas => .gloasMin
  | .minimal, _ => .modernMin

def Args.mode (a : Args) := select a.preset a.era
theorem modePreset (a : Args) : a.mode.preset = a.preset := by
  unfold Args.mode
  cases a.preset <;> cases a.era <;> rfl

def validatorsOffset (p : Preset) := if p = .mainnet then 0x80128 else 0x1128
def cursorOffset (p : Preset) (k : Era) :=
  (if p = .mainnet then 0x29c270 else 0x2870) + if k = .gloas then 16 else 0
def lastPrefix (k : Era) : Nat := if .pectra ≤ fork k then 2 else 1
def cursorAddr (a : Args) := a.state + cursorOffset a.preset a.era
def pool (a : Args) := a.state + a.funds
def account (a : Args) (i : Nat) := pool a + i*8
def argsList (a : Args) := [a.state,a.number,a.prior,a.scratch,a.out]
def field (a : Args) := a.state + validatorsOffset a.preset
def base (a : Args) := a.state + a.offset
def source (a : Args) (i : Nat) := base a + i*128
def dest (a : Args) (i : Nat) := a.out + i*48
def limit (a : Args) := maxCount a.preset
def visits (a : Args) := min a.validators (toEthLibPreset a.preset).MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP.toNat
def need (a : Args) := 8 + listBytes a.preset
def extent (a : Args) := 16 + listBytes a.preset
def epoch (a : Args) := a.slot / slotsPerEpoch a.preset
def Readable (a : Args) (q : Address) :=
  Within (a.state+48) 8 q ∨ Within (field a) 24 q ∨ Within (base a) (128*a.validators) q ∨
  Within a.number 8 q ∨ Within a.prior (24+a.used*48) q ∨ Within a.scratch 8 q ∨
  Within (cursorAddr a) 8 q ∨ Within (pool a) (8*a.validators) q
def Writable (a : Args) := Within a.out (extent a)

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state (validatorsOffset a.preset+24)
  stateAligned : a.state%8 = 0
  numFit : Fits a.number 8
  numAligned : a.number%8 = 0
  priorFit : Fits a.prior (24+a.used*48)
  priorAligned : a.prior%8 = 0
  scratchFit : Fits a.scratch 8
  scratchAligned : a.scratch%8 = 0
  outFit : Fits a.out (extent a)
  outAligned : a.out%8 = 0
  off : u64At m (field a) = a.offset
  length : u64At m (field a+8) = a.validators
  funds : u64At m (field a+16) = a.funds
  money : Fits (pool a) (8*a.validators)
  fundsAligned : a.funds%8 = 0
  cursorFit : Fits (cursorAddr a) 8
  cursor : u64At m (cursorAddr a) = a.start
  clock : u64At m (a.state+48) = a.slot
  index : u64At m a.number = a.first
  priorSize : u64At m (a.prior+16) = a.used
  size : u64At m a.scratch = a.capacity
  rows : Fits (base a) (128*a.validators)
  aligned : a.offset%8 = 0
  separate : ∀ q, Readable a q → ¬ Writable a q

variable {m : Memory} {a : Args}
theorem Entry.firstLt (h : Entry m a) : a.first < 2^64 := h.index ▸ u64At_lt m _
theorem Entry.startLt (h : Entry m a) : a.start < 2^64 := h.cursor ▸ u64At_lt m _
theorem Entry.slotLt (h : Entry m a) : a.slot < 2^64 := h.clock ▸ u64At_lt m _
theorem Entry.usedLt (h : Entry m a) : a.used < 2^64 := h.priorSize ▸ u64At_lt m _
theorem Entry.validatorsLt (h : Entry m a) : a.validators < 2^64 := h.length ▸ u64At_lt m _
theorem Entry.capLt (h : Entry m a) : a.capacity < 2^64 := h.size ▸ u64At_lt m _

def prior (m : Memory) (a : Args) : Array Withdrawal :=
  Array.ofFn fun i : Fin a.used => withdrawalAt m (a.prior+24+i.val*48)
theorem priorSize (m : Memory) (a : Args) : (prior m a).size = a.used := Array.size_ofFn

abbrev Pre (a : Args) := BeaconState (toEthLibPreset a.preset) (fork a.era)
def balance (m : Memory) (a : Args) (i : Nat) := u64At m (account a i)
def due (m : Memory) (a : Args) (i : Nat) := u64At m (source a i+120)
def recipient (m : Memory) (a : Args) (i : Nat) := addressAt m (source a i+60)
def prefixByte (m : Memory) (a : Args) (i : Nat) := (m (source a i+48)).toNat
def effective (m : Memory) (a : Args) (i : Nat) := u64At m (source a i+80)
def accepts (m : Memory) (a : Args) (i : Nat) : Prop :=
  prefixByte m a i = 1 ∨ prefixByte m a i = lastPrefix a.era
instance (m : Memory) (a : Args) (i : Nat) : Decidable (accepts m a i) := by
  unfold accepts
  infer_instance
def ceilingAt (m : Memory) (a : Args) (i : Nat) : Nat :=
  if .pectra ≤ fork a.era ∧ prefixByte m a i = 2 then 2048000000000 else 32000000000

structure Matches (m : Memory) (a : Args) (s : Pre a) : Prop where
  slot : s.slot.toNat = a.slot
  start : (s.nextWithdrawalValidatorIndex (supported a.era)).toNat = a.start
  size : s.validators.data.size = a.validators
  funds : s.balances.data.size = a.validators
  balances : ∀ i (h : i < s.balances.data.size), (s.balances.data[i]'h).toNat = balance m a i
  rows : ∀ i (h : i < s.validators.data.size),
    let b := s.validators.data[i]'h
    b.withdrawalCredentials[0].toNat = prefixByte m a i ∧ b.effectiveBalance.toNat = effective m a i ∧
    b.withdrawableEpoch.toNat = due m a i ∧ credentialAddress b.withdrawalCredentials = recipient m a i

def named (i : Nat) := UInt64.ofNat i

def add (i : Nat) (sum : UInt64) (w : Withdrawal) : Except AccessorError UInt64 :=
  if w.validatorIndex = named i then liftArith (EthLib.Base.Uint64.addChecked sum w.amount)
  else .ok sum

def withdrawn (m : Memory) (a : Args) (i : Nat) (ws : Array Withdrawal) :=
  ((prior m a).toList ++ ws.toList).foldlM (add i) (0 : UInt64)

def remaining (m : Memory) (a : Args) (i : Nat) (sum : UInt64) :=
  liftArith (EthLib.Base.Uint64.subChecked (UInt64.ofNat (balance m a i)) sum)

def payment (m : Memory) (a : Args) (i : Nat) (amount : UInt64) (ws : Array Withdrawal)
    (next : UInt64) : Except TransitionError (Array Withdrawal × UInt64) :=
  if accepts m a i ∧ due m a i ≤ epoch a ∧ 0 < amount then
    liftAccessor (appendWithdrawal ws next (named i) (recipient m a i) amount)
  else if accepts m a i ∧ effective m a i = ceilingAt m a i ∧ ceilingAt m a i < amount.toNat then
    liftAccessor (appendWithdrawal ws next (named i) (recipient m a i) (amount - UInt64.ofNat (ceilingAt m a i)))
  else pure (ws,next)

def advance (i n : Nat) := if i+1 < n then i+1 else 0
def loop (m : Memory) (a : Args) : Nat → Array Withdrawal → UInt64 → Nat → Nat → Answer
  | 0, ws, next, _, processed => .ok (ws,next,processed)
  | fuel+1, ws, next, i, processed => do
    if limit a ≤ a.used + ws.size then return (ws,next,processed)
    if a.validators ≤ i then throw (.accessor (.indexOutOfRange (UInt64.ofNat i)))
    let sum ← liftAccessor (withdrawn m a i ws)
    let amount ← liftAccessor (remaining m a i sum)
    let (ws,next) ← payment m a i amount ws next
    loop m a fuel ws next (advance i a.validators) (processed+1)

def expected (m : Memory) (a : Args) : Answer :=
  if a.used < limit a then loop m a (visits a) #[] (UInt64.ofNat a.first) a.start 0
  else .error (.priorWithdrawalsAtLimit a.used (limit a))


variable {s : Pre a}

theorem advanceEq {i n : Nat} (hi : i < n) : (i+1)%n = advance i n := by
  unfold advance
  split
  · exact Nat.mod_eq_of_lt (by omega)
  rw [show i+1 = n by omega,Nat.mod_self]

theorem rest (he : Entry m a) (hs : Matches m a s)
    (fuel : Nat) (ws : Array Withdrawal) (next : UInt64) (i processed : Nat) (small : i < 2^64) :
    getValidatorsSweepWithdrawals.loop s (prior m a) (getCurrentEpoch s)
      a.validators (limit a) fuel ws next (UInt64.ofNat i) processed =
      loop m a fuel ws next i processed := by
  induction fuel generalizing ws next i processed with
  | zero => rw [getValidatorsSweepWithdrawals.loop,loop];rfl
  | succ fuel ih =>
    rw [getValidatorsSweepWithdrawals.loop,loop,priorSize]
    by_cases full : limit a ≤ a.used + ws.size
    · simp only [ite_eq_left full]
    simp only [ite_eq_right full]
    have ix := UInt64.toNat_ofNat_of_lt' small
    by_cases endOf : a.validators ≤ i
    · have bad : getValidator s (UInt64.ofNat i) =
          .error (.indexOutOfRange (UInt64.ofNat i)) := by
        unfold getValidator
        rw [Array.getElem?_eq_none (by rw [ix,hs.size];exact endOf)]
      rw [bad,ite_eq_left endOf]
      rfl
    have ok : i < s.validators.data.size := by rw [hs.size];omega
    let b := s.validators.data[i]'ok
    have row : getValidator s (UInt64.ofNat i) = .ok b := by
      unfold getValidator
      rw [ix,Array.getElem?_eq_getElem ok]
    obtain ⟨flag,eff,dueEq,addr⟩ : b.withdrawalCredentials[0].toNat = prefixByte m a i ∧
        b.effectiveBalance.toNat = effective m a i ∧ b.withdrawableEpoch.toNat = due m a i ∧
        credentialAddress b.withdrawalCredentials = recipient m a i := hs.rows i ok
    have funds : getBalance s (UInt64.ofNat i) = .ok (UInt64.ofNat (balance m a i)) := by
      have hi : i < s.balances.data.size := by rw [hs.funds];omega
      unfold getBalance
      rw [ix,Array.getElem?_eq_getElem hi,← hs.balances i hi,UInt64.ofNat_toNat]
    have pay : getBalanceAfterWithdrawals s (UInt64.ofNat i)
        (prior m a ++ ws) = (do
          let sum ← withdrawn m a i ws
          remaining m a i sum) := by
      unfold getBalanceAfterWithdrawals
      simp only [← Array.foldlM_toList,Array.toList_append,funds]
      rfl
    have whenDue : (b.withdrawableEpoch ≤ getCurrentEpoch s) = (due m a i ≤ epoch a) := by
      simp only [UInt64.le_iff_toNat_le,dueEq,getCurrentEpoch,EthLib.Consensus.computeEpochAtSlot,
        UInt64.toNat_div,hs.slot,epoch,slotsPerEpoch]
    have cap := he.validatorsLt
    have step : EthLib.Base.Uint64.addChecked (UInt64.ofNat i) 1 = .ok (UInt64.ofNat (i+1)) := by
      rw [EthLib.Base.Uint64.addChecked,ix,show (1 : UInt64).toNat = 1 from rfl,ite_eq_left (by omega),UInt64.ofNat_add];rfl
    have mod : ((UInt64.ofNat (i+1)).toNat % a.validators).toUInt64 =
        UInt64.ofNat (advance i a.validators) := by
      rw [UInt64.toNat_ofNat_of_lt' (show i+1 < 2^64 by omega),advanceEq (by omega)]
    have lt : advance i a.validators < 2^64 := by unfold advance;split <;> omega
    have address : (EthLib.Consensus.hasWithdrawalAddress (fork a.era) b = true) = accepts m a i := by
      have one : (b.withdrawalCredentials[0] == EthLib.Consensus.ETH1_ADDRESS_WITHDRAWAL_PREFIX[0]) =
          decide (prefixByte m a i = 1) := by
        rw [← flag];rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← UInt8.toNat_inj];rfl
      have two : (b.withdrawalCredentials[0] == EthLib.Consensus.COMPOUNDING_WITHDRAWAL_PREFIX[0]) =
          decide (prefixByte m a i = 2) := by
        rw [← flag];rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← UInt8.toNat_inj];rfl
      unfold EthLib.Consensus.hasWithdrawalAddress accepts lastPrefix
      split <;> simp only [EthLib.Consensus.hasExecutionWithdrawalCredential,
        EthLib.Consensus.hasCompoundingWithdrawalCredential,EthLib.Consensus.isCompoundingWithdrawalCredential,
        EthLib.Consensus.hasEth1WithdrawalCredential,one,two, Bool.or_eq_true,decide_eq_true_eq,or_self]
    have maxEq : withdrawalMaxEffectiveBalance (toEthLibPreset a.preset) (fork a.era) b =
        UInt64.ofNat (ceilingAt m a i) := by
      have two : (EthLib.Consensus.hasCompoundingWithdrawalCredential b = true) =
          (prefixByte m a i = 2) := by
        unfold EthLib.Consensus.hasCompoundingWithdrawalCredential EthLib.Consensus.isCompoundingWithdrawalCredential
        rw [← flag];rw [beq_iff_eq,← UInt8.toNat_inj];rfl
      unfold withdrawalMaxEffectiveBalance ceilingAt
      split
      · unfold EthLib.Consensus.getMaxEffectiveBalance
        rename_i modern
        simp only [two, modern, true_and]
        split <;> cases a.preset <;> rfl
      · rename_i legacy
        simp only [legacy,false_and,ite_false];cases a.preset <;> rfl
    have maxNat : (UInt64.ofNat (ceilingAt m a i)).toNat = ceilingAt m a i := by
      apply UInt64.toNat_ofNat_of_lt';unfold ceilingAt;split <;> decide
    have fullEq (v : UInt64) :
        (isFullyWithdrawableValidator (fork a.era) b v (getCurrentEpoch s) = true) =
        (accepts m a i ∧ due m a i ≤ epoch a ∧ 0 < v) := by
      simp only [isFullyWithdrawableValidator,Bool.and_eq_true,decide_eq_true_eq,address,whenDue,and_assoc]
    have partialEq (v : UInt64) :
        (isPartiallyWithdrawableValidator (toEthLibPreset a.preset) (fork a.era) b v = true) =
        (accepts m a i ∧ effective m a i = ceilingAt m a i ∧ ceilingAt m a i < v.toNat) := by
      simp only [isPartiallyWithdrawableValidator,Bool.and_eq_true,decide_eq_true_eq,address,maxEq,
        beq_iff_eq,UInt64.lt_iff_toNat_lt,and_assoc,maxNat]
      rw [← eff,← UInt64.toNat_inj,maxNat]
    simp only [ite_eq_right endOf,row,pay,step,mod,liftAccessor,liftArith,Except.mapError,bind,Except.bind,
      addr,fullEq,partialEq,maxEq,pure,Except.pure,payment,named]
    cases h : withdrawn m a i ws with
    | error err => rfl
    | ok sum =>
      simp only
      cases r : remaining m a i sum with
      | error err => rfl
      | ok v =>
        simp only
        split
        · cases appendWithdrawal ws next (UInt64.ofNat i) (recipient m a i) v with
          | error err => rfl
          | ok p => exact ih p.1 p.2 _ _ lt
        · split
          · cases appendWithdrawal ws next (UInt64.ofNat i) (recipient m a i)
                (v - UInt64.ofNat (ceilingAt m a i)) with
            | error err => rfl
            | ok p => exact ih p.1 p.2 _ _ lt
          · exact ih ws next _ _ lt

theorem agreement (he : Entry m a) (hs : Matches m a s) :
    getValidatorsSweepWithdrawals s (supported a.era) (UInt64.ofNat a.first) (prior m a) = expected m a := by
  have start : s.nextWithdrawalValidatorIndex (supported a.era) = UInt64.ofNat a.start := by
    rw [← hs.start,UInt64.ofNat_toNat]
  unfold getValidatorsSweepWithdrawals
  simp only [bind,Except.bind,EthLib.Base.ensure,priorSize,expected,hs.size,start,limit,maxCount]
  by_cases ok : a.used < (toEthLibPreset a.preset).MAX_WITHDRAWALS_PER_PAYLOAD.toNat
  · simp [ok]
    exact rest he hs _ _ _ _ _ he.startLt
  · simp [ok]

structure Published (m : Memory) (a : Args) (b : Memory)
    (ws : Array Withdrawal) (next : UInt64) (processed : Nat) : Prop where
  index : HoldsU64 b a.out next.toNat
  done : HoldsU64 b (a.out+8) processed
  bytes : HoldsU64 b (a.out+16) (listBytes a.preset)
  off : HoldsU64 b (a.out+24) 24
  count : HoldsU64 b (a.out+32) ws.size
  rows : ∀ i (hi : i < ws.size), ∀ j, j < 6 →
    HoldsU64 b (dest a i+40+j*8) (word ws[i] j)
  untouched : ∀ q, ¬Within a.out (40+ws.size*48) q → b q = m q

def Post (m : Memory) (a : Args) (st : Nat) (b : Memory) : Answer → Prop
  | .ok (ws,next,processed) => st = Status.OK ∧ Published m a b ws next processed
  | .error (.priorWithdrawalsAtLimit _ _) => st = Status.INVALID_WITHDRAWALS_LIMIT ∧ b = m
  | .error (.accessor (.indexOutOfRange _)) => st = Status.INVALID_VALIDATOR_INDEX
  | .error (.accessor (.arith (.underflow _ _))) => st = Status.INVALID_OVERFLOW
  | .error (.accessor (.arith .overflow)) => st = Status.INVALID_OVERFLOW
  | _ => False

structure Result (m : Memory) (a : Args) (st : Nat) (b : Memory) : Prop where
  outcome : if need a ≤ a.capacity then Post m a st b (expected m a)
    else st = Status.BUFFER_TOO_SMALL ∧ b = m
  ethlib : ∀ s : Pre a, Matches m a s →
    getValidatorsSweepWithdrawals s (supported a.era) (UInt64.ofNat a.first) (prior m a) = expected m a

def spec : Spec Args where
  name := "lantern_get_validators_sweep_withdrawals"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := Result
  sufficient := fun _ a => need a ≤ a.capacity
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ enough res
  change Result m a st b at res
  have h := res.outcome
  rw [ite_eq_left (show need a ≤ a.capacity from enough)] at h
  unfold Post at h
  split at h
  · rw [h.1];decide
  · rw [h.1];decide
  · rw [h];decide
  · rw [h];decide
  · rw [h];decide
  · exact h.elim

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetValidatorsSweepWithdrawals
