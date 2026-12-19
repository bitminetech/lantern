import LanternProofs.StoreResizeAfter
import LanternProofs.ForkDataRoot
import LanternProofs.StoreResizeArithmetic

namespace Lantern.Proofs.StoreCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Reference.StoreSize (nodeStride validatorStride fixedBytes)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


inductive Site where
  | fixed | nodes | votes
  deriving DecidableEq

def region (a : Args) : Site → Region
  | .fixed => header a
  | .nodes => nodes a
  | .votes => votes a

theorem validRegion (he : Entry m a) (en : sufficient a) (site : Site) : Valid a (region a site) := by
  obtain ⟨x,y,z⟩ := regions he en
  cases site
  · exact x
  · exact y
  · exact z

variable {r : Region} {w : Nat}

theorem Valid.source (he : Entry m a) (v : Valid a r) (hi : i+n ≤ r.len) :
    Fits (r.src+i) n ∧ ∀ q, Within (r.src+i) n q → Readable a q := by
  have := v.lo
  have := v.hi
  have := bounds he
  refine ⟨by unfold Fits;omega,fun _ h => .inl ?_⟩
  unfold Within at *;omega

theorem Valid.destRange (he : Entry m a) (v : Valid a r) (hi : i+n ≤ r.len) :
    Fits (r.dst+i) n ∧ ∀ q, Within (r.dst+i) n q → Writable a q := by
  have := v.last
  have := bounds he
  refine ⟨by unfold Fits;omega,fun q h => v.wr q ?_⟩
  unfold Within at *;omega

inductive Block where
  | blocks | count | multiply | offset | header | capacity | setup
  | fixfirst | fixsecond | fixthird | nodesetup | votesetup
  | gate (s : Site) | bulk (s : Site) (i : Nat) | tail (s : Site) | word (s : Site) (i : Nat)
  | check | init | blank0 (i : Nat) | blank1 (i : Nat) | blank2 (i : Nat) | blank3 (i : Nat)
  | next (i : Nat) | good | bad

abbrev Tape := List Block

def permitted (w : Nat) (a : Args) : Block → Prop
  | .fixfirst | .fixsecond | .fixthird => sufficient a
  | .blank0 i | .blank1 i | .blank2 i | .blank3 i => sufficient a ∧ i < a.validators
  | .bulk s i => sufficient a ∧ i+w ≤ (region a s).len
  | .word s i => sufficient a ∧ i+8 ≤ (region a s).len
  | _ => True

def Allowed (w : Nat) (a : Args) (l : Tape) := ∀ x ∈ l, permitted w a x

theorem allowHead (a : Args) (x : Block) (l : Tape) :
    Allowed w a (x::l) ↔ permitted w a x ∧ Allowed w a l := by simp [Allowed]

theorem allowJoin (a : Args) (l r : Tape) :
    Allowed w a (l++r) ↔ Allowed w a l ∧ Allowed w a r := by simp [Allowed,or_imp,forall_and]

inductive EndAt where
  | done | short

def chunks (w : Nat) (s : Site) : Nat → Nat → Tape
  | 0,_ => []
  | n+1,i => .bulk s i :: chunks w s n (i+w)

def finishWords (s : Site) : Nat → Nat → Tape
  | 0,_ => []
  | n+1,i => .word s i :: finishWords s n (i+8)

def copyPath (w : Nat) (a : Args) (s : Site) :=
  let n := (region a s).len
  [.gate s] ++ (chunks w s (n/w) 0 ++ (.tail s :: finishWords s (n%w/8) (n/w*w)))

def clearCells : Nat → Nat → Tape
  | 0,_ => []
  | n+1,i => .blank0 i :: .blank1 i :: .blank2 i :: .blank3 i :: .next i :: clearCells n (i+1)

def spare (a : Args) : Tape :=
  .check :: if a.count = a.validators then [] else .init :: clearCells (a.validators-a.count) a.count

def moved (w : Nat) (a : Args) :=
  copyPath w a .fixed ++ ([.fixfirst,.fixsecond,.fixthird,.nodesetup] ++
    (copyPath w a .nodes ++ ([.votesetup] ++ (copyPath w a .votes ++ (spare a ++ [.good])))))

def successful (w : Nat) (a : Args) :=
  [.blocks,.count,.multiply,.offset,.header,.capacity,.setup] ++ moved w a

inductive Schedule (w : Nat) (a : Args) : EndAt → Tape → Prop where
  | blocks (h : a.nodes < a.blocks) : Schedule w a .short [.blocks,.bad]
  | count (b : a.blocks ≤ a.nodes) (h : a.validators < a.count) :
    Schedule w a .short [.blocks,.count,.bad]
  | mul (b : a.blocks ≤ a.nodes) (c : a.count ≤ a.validators) (h : 2^64 ≤ allocated a) :
    Schedule w a .short [.blocks,.count,.multiply,.bad]
  | add (b : a.blocks ≤ a.nodes) (c : a.count ≤ a.validators)
      (j : allocated a < 2^64) (h : 2^64 ≤ offsetOf a) :
    Schedule w a .short [.blocks,.count,.multiply,.offset,.bad]
  | offset (b : a.blocks ≤ a.nodes) (c : a.count ≤ a.validators)
      (j : allocated a < 2^64) (k : offsetOf a < 2^64) (h : a.capacity < offsetOf a) :
    Schedule w a .short [.blocks,.count,.multiply,.offset,.header,.bad]
  | space (b : a.blocks ≤ a.nodes) (c : a.count ≤ a.validators)
      (j : allocated a < 2^64) (k : offsetOf a < 2^64) (l : offsetOf a ≤ a.capacity)
      (h : slots a < a.validators) :
    Schedule w a .short [.blocks,.count,.multiply,.offset,.header,.capacity,.bad]
  | ok (en : sufficient a) : Schedule w a .done (successful w a)

theorem scheduleExists (w : Nat) (he : Entry m a) : ∃ last path, Schedule w a last path := by
  by_cases b : a.nodes < a.blocks
  · exact ⟨_,_,.blocks b⟩
  have b := Nat.le_of_not_lt b
  by_cases c : a.validators < a.count
  · exact ⟨_,_,.count b c⟩
  have c := Nat.le_of_not_lt c
  by_cases j : 2^64 ≤ allocated a
  · exact ⟨_,_,.mul b c j⟩
  have j := Nat.lt_of_not_ge j
  by_cases k : 2^64 ≤ offsetOf a
  · exact ⟨_,_,.add b c j k⟩
  have k := Nat.lt_of_not_ge k
  by_cases l : a.capacity < offsetOf a
  · exact ⟨_,_,.offset b c j k l⟩
  have l := Nat.le_of_not_lt l
  by_cases h : slots a < a.validators
  · exact ⟨_,_,.space b c j k l h⟩
  exact ⟨_,_,.ok ((tests he).mpr ⟨b,c,j,k,l,Nat.le_of_not_lt h⟩)⟩

theorem Allowed_nil : Allowed w a [] := by simp [Allowed]

theorem copyBounds (en : sufficient a) (hw : 0 < w) (s : Site) :
    Allowed w a (copyPath w a s) ∧ (copyPath w a s).length ≤ (region a s).len+2 := by
  have bulk (n i : Nat) (hi : i+n*w ≤ (region a s).len) :
      Allowed w a (chunks w s n i) ∧ (chunks w s n i).length ≤ n*w := by
    induction n generalizing i with
    | zero => simp [chunks,Allowed]
    | succ n ih =>
      rw [Nat.succ_mul] at hi ⊢
      obtain ⟨ok,sz⟩ := ih (i+w) (by omega)
      simp only [chunks,allowHead,permitted,List.length_cons,ok,en,true_and,and_true]
      omega
  have tail (n i : Nat) (hi : i+n*8 ≤ (region a s).len) :
      Allowed w a (finishWords s n i) ∧ (finishWords s n i).length ≤ n*8 := by
    induction n generalizing i with
    | zero => simp [finishWords,Allowed]
    | succ n ih =>
      obtain ⟨ok,sz⟩ := ih (i+8) (by omega)
      simp only [finishWords,allowHead,permitted,List.length_cons,ok,en,true_and,and_true]
      omega
  have eq := Nat.mod_add_div (region a s).len w
  rw [Nat.mul_comm w] at eq
  obtain ⟨ok,sz⟩ := bulk ((region a s).len/w) 0 (by omega)
  obtain ⟨ok',sz'⟩ := tail ((region a s).len%w/8) ((region a s).len/w*w) (by omega)
  simp only [copyPath,allowJoin,allowHead,permitted,List.length_append,List.length_cons,List.length_nil,
    ok,ok',true_and,Allowed_nil]
  omega

theorem spareBounds (w : Nat) (en : sufficient a) :
    Allowed w a (spare a) ∧ (spare a).length ≤ 2+5*a.validators := by
  have loop (n i : Nat) (hi : i+n ≤ a.validators) :
      Allowed w a (clearCells n i) ∧ (clearCells n i).length ≤ 5*n := by
    induction n generalizing i with
    | zero => simp [clearCells,Allowed]
    | succ n ih =>
      obtain ⟨ok,sz⟩ := ih (i+1) (by omega)
      simp only [clearCells,allowHead,permitted,List.length_cons,ok,en,true_and,and_true,
        show i < a.validators by omega]
      omega
  obtain ⟨ok,sz⟩ := loop (a.validators-a.count) a.count (by have := en.2.1;omega)
  unfold spare
  split <;> simp only [allowHead,permitted,List.length_cons,List.length_nil,true_and,Allowed_nil,ok] <;> omega

def tapeBound (a : Args) := 2240+16+live a+used a+5*a.validators

theorem Schedule.bounds {last : EndAt} {path : Tape} (sched : Schedule w a last path)
    (hw : 0 < w) : Allowed w a path ∧ path.length ≤ tapeBound a := by
  cases sched with
  | ok en =>
    obtain ⟨f,fl⟩ := copyBounds en hw .fixed
    obtain ⟨b,bl⟩ := copyBounds en hw .nodes
    obtain ⟨v,vl⟩ := copyBounds en hw .votes
    obtain ⟨p,pl⟩ := spareBounds w en
    change _ ≤ 2216+2 at fl
    change _ ≤ live a+2 at bl
    change _ ≤ used a+2 at vl
    simp only [successful,moved,allowHead,allowJoin,permitted,Allowed_nil,en,f,b,v,p,true_and,
      List.length_cons,List.length_append,List.length_nil,tapeBound]
    omega
  | _ => simp [Allowed,permitted,tapeBound] <;> omega

end Lantern.Proofs.StoreCopy
