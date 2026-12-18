import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Flow

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




variable {j : Nat}
abbrev iterationBound (a : Args) := 120 + ShuffledIndex.iterationBound*rounds a.preset

def pass (e : Env) (a : Args) (v : Seed) (n x j : Nat) : Trace :=
  localTrace (testLog e) []
    |>.cat (localTrace (setupLog e) (setupAcc e))
    |>.cat (childTrace e a v n (x+j))
    |>.cat (localTrace (checkedLog e) [])
    |>.cat (localTrace (loadLog e) (loadAcc e a (prefixIndex v n (x+j) (rounds a.preset))))
    |>.cat (localTrace (writeLog e) (writeAcc a j))

def history (e : Env) (a : Args) (v : Seed) (n x : Nat) : Nat → Trace
  | 0 => ⟨[],[],[]⟩
  | j+1 => (history e a v n x j).cat (pass e a v n x j)

theorem iter (l : Layout m a) (ha : admitted e m a) (hi : j < width m a) (p : Loop e m a s 140 j) :
    ∃ t log, Loop e m a t 140 (j+1) ∧ Flow e a s t log
      (pass e a (seedAt m a.seed) (len m a) (start m a) j) (iterationBound a) := by
  obtain ⟨_,b,w1⟩ := checkLoop l ha hi.le p
  rw [ite_eq_left hi.ne] at b
  obtain ⟨_,t,f,log,r,ok,ix,w2,tr⟩ := shuffle l hi ha b
  obtain ⟨_,q,val,w3⟩ := checked ha r ok ix
  obtain ⟨_,read,member,w4⟩ := loadMember l hi ha q val
  obtain ⟨_,fin,w5⟩ := publishMember l hi ha read member
  have setup : ∀ z ∈ setupAcc e, Safe e a z := by
    intro z hz;obtain rfl := List.mem_singleton.mp hz;exact sk ha true 48 (by decide)
  have load : ∀ z ∈ loadAcc e a (selected m a j), Safe e a z := by
    intro z hz
    simp only [loadAcc,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact sk ha false 56 (by decide)
    · have lt := selectedLt l.valid hi
      exact readPerm (l.entry.sourceFit lt) fun q z => (l.entry.sourceRead lt z).read
  have write : ∀ z ∈ writeAcc a j, Safe e a z := by
    intro z hz;obtain rfl := List.mem_singleton.mp hz
    exact writePerm (l.slotFit hi) (fun _ => l.slotRange hi)
  have w := (w1.empty a 2 le_rfl).join (w2.flow a setup 6 le_rfl)
    |>.join (tr.flow ha) |>.join (w3.empty a 2 le_rfl) |>.join (w4.flow a load 2 le_rfl)
    |>.join (w5.flow a write 4 le_rfl)
  refine ⟨_,_,fin,w.relax ?_⟩
  change 2 + 6 + (1 + (80 + ShuffledIndex.iterationBound*rounds a.preset)) + 2 + 2 + 4 ≤ iterationBound a
  unfold iterationBound;omega

theorem repeatLoop (l : Layout m a) (ha : admitted e m a) (h : Loop e m a s 140 0)
    (hj : j ≤ width m a) :
    ∃ t log, Loop e m a t 140 j ∧ Flow e a s t log
      (history e a (seedAt m a.seed) (len m a) (start m a) j) (iterationBound a*j) := by
  induction j with
  | zero =>
    have empty : Segment e s s [] [] := ⟨.nil _,by simp,rfl,by simp [obs,observe]⟩
    exact ⟨s,[],h,empty.empty a 0 (by decide)⟩
  | succ j ih =>
    have hi : j < width m a := hj
    obtain ⟨_,_,p,seg⟩ := ih hi.le
    obtain ⟨_,_,fin,w⟩ := iter l ha hi p
    rw [Nat.mul_succ]
    exact ⟨_,_,fin,seg.join w⟩

end Lantern.X86_64.ComputeCommittee
