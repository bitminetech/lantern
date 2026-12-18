import LanternProofs.X86_64.ShuffledPermutation.Safe

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

private theorem closes_append_of_closed {tr1 tr2 : List (Val × Instr)} :
    ∀ {d1 d2 : Nat},
      closes d1 tr1 = true →
      closes d2 tr2 = true →
      closes (d1 + d2 + 1) (tr1 ++ tr2) = true := by
  induction tr1 with
  | nil =>
    intro d1 d2 h1 _
    simp [closes] at h1
  | cons p rest ih =>
    intro d1 d2 h1 h2
    rcases p with ⟨pc, ins⟩
    by_cases hret : isReturn ins = true
    · cases d1 with
      | zero =>
        simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at h1
        subst h1
        simpa [closes, hret] using h2
      | succ d1' =>
        simp only [closes, hret, ↓reduceIte] at h1
        simp only [List.cons_append, closes, hret, ↓reduceIte]
        simpa [Nat.succ_add, Nat.add_assoc] using ih h1 h2
    · have hretf : isReturn ins = false := Bool.eq_false_iff.mpr hret
      by_cases hcall : isCall ins = true
      · simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall]
        have hsub : (d1 + d2).succ + 1 = (d1 + 1) + d2 + 1 := by omega
        rw [hsub]; exact ih h1 h2
      · have hcallf : isCall ins = false := Bool.eq_false_iff.mpr hcall
        simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf]
        exact ih h1 h2

private theorem closes_call_append {pc : Val} {ins : Instr} {tr1 tr2 : List (Val × Instr)}
    (hcall : isCall ins = true) (hnr : isReturn ins = false)
    (h1 : closes 0 tr1 = true) (h2 : closes 0 tr2 = true) :
    closes 0 ((pc, ins) :: (tr1 ++ tr2)) = true := by
  simp only [closes, hnr, Bool.false_eq_true, ↓reduceIte, hcall]
  simpa using closes_append_of_closed (d1 := 0) (d2 := 0) h1 h2


theorem observed {l : Log} (h : Run e.fetch s l t) (r : Log) :
    obs s (l++r) = obs s l ++ obs t r := by
  rw [obs,List.map_append,observe_append,run_foldl_eq h]

theorem accessApp (l r : Events) : accessList (l++r) = accessList l ++ accessList r := List.flatMap_append


structure Trace where
  pcs : List Val
  access : List DataAccess
  names : List String

def Trace.cat (v w : Trace) : Trace := ⟨v.pcs ++ w.pcs,v.access ++ w.access,v.names ++ w.names⟩
def localTrace (l : Log) (ds : List DataAccess) : Trace := ⟨l.map Prod.fst,ds,[]⟩
def hashTrace (e : Env) (n p : Nat) : Trace :=
  ⟨(front e n).map Prod.fst ++ Lantern.Proofs.X86_64.lantern_sha256_short.shortPCs
    e.base (shaAddress e) (addr (low e)) (hashArgs (buf e) p) n,
   frontAcc e ++ Lantern.Proofs.X86_64.lantern_sha256_short.shortAccess
    (shaAddress e) (addr (low e)) (hashArgs (buf e) p) n,["lantern_sha256_short","crypto_sha256"]⟩

structure Path (e : Env) (a : Args) (s t : Cpu) (l : Log) (v : Trace) (k : Nat) : Prop where
  run : Run e.fetch s l t
  good : Good e a (obs s l)
  size : l.length ≤ k
  pc : l.map Prod.fst = v.pcs
  access : accessList (obs s l) = v.access
  names : calls e (obs s l) = v.names

structure Flow (e : Env) (a : Args) (s t : Cpu) (l : Log) (v : Trace) (k : Nat) : Prop
    extends Path e a s t l v k where
  close : ∀ {r : Log}, closes 0 r = true → closes 0 (l++r) = true

variable {v w : Trace} {l r : Log} {ds : List DataAccess}

theorem Path.join (h : Path e a s t l v k) (g : Path e a t b r w n) :
    Path e a s b (l++r) (v.cat w) (k+n) := by
  refine ⟨h.run.append g.run,?_,by rw [List.length_append];exact Nat.add_le_add h.size g.size,?_,?_,?_⟩
  · rw [observed h.run];exact h.good.join g.good
  · rw [List.map_append,h.pc,g.pc];rfl
  · rw [observed h.run,accessApp,h.access,g.access];rfl
  · rw [observed h.run,calls_append,h.names,g.names];rfl

theorem Flow.join (h : Flow e a s t l v k) (g : Flow e a t b r w n) :
    Flow e a s b (l++r) (v.cat w) (k+n) :=
  ⟨h.toPath.join g.toPath,by intro d hd;rw [List.append_assoc];exact h.close (g.close hd)⟩

theorem Segment.flow (h : Segment e s t l ds) (a : Args)
    (ok : ∀ x ∈ ds, Safe e a x) (k : Nat) (len : l.length ≤ k) :
    Flow e a s t l (localTrace l ds) k :=
  ⟨⟨h.run,h.good ok,len,rfl,h.accesses,h.silent⟩,fun {_} => h.close⟩

theorem Segment.empty (h : Segment e s t l []) (a : Args) (k : Nat) (len : l.length ≤ k) :
    Flow e a s t l (localTrace l []) k :=
  h.flow a (by simp) k len

theorem HashRun.flow (ha : admitted e m a) (dest : Destination e a p) (h : HashRun e a s t b n p l) :
    Flow e a s b (front e n ++ l) (hashTrace e n p) (n+18+Crypto.X86_64.callSteps n) := by
  have f := h.call
  refine ⟨⟨f.run.append (liftRun ha.1 h.path),?_,?_,?_,?_,?_⟩,?_⟩
  · rw [observed f.run];exact (f.good ha).join (h.good ha dest)
  · have len : (front e n).length = 1 := by unfold front;split <;> rfl
    rw [List.length_append,h.steps,len];omega
  · rw [List.map_append,h.pcs];rfl
  · rw [observed f.run,accessApp,f.access,h.access];rfl
  · rw [observed f.run,calls_append,f.names,h.names];rfl
  · intro r hr
    rw [List.append_assoc]
    unfold front
    split
    · exact closes_call_append (tr1 := l) (tr2 := r) (ins := i217) rfl rfl h.close hr
    · exact closes_call_append (tr1 := l) (tr2 := r) (ins := i297) rfl rfl h.close hr

theorem Flow.relax {l : Log} {v : Trace} (h : Flow e a s t l v k) (le : k ≤ n) :
    Flow e a s t l v n :=
  ⟨{h.toPath with size := h.size.trans le},h.close⟩


end Lantern.X86_64.ShuffledPermutation
