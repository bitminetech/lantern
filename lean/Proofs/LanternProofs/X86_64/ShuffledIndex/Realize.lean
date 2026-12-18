import LanternProofs.X86_64.ShuffledIndex.Done

namespace Lantern.X86_64.ShuffledIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {f : Cpu} {l : Log}

def expected (e : Env) (a : Args) (seed : Seed) (n x : Nat) : Trace :=
  (localTrace (prefixLog e) (prefixAcc e a)).cat
    (if x < n then
       (localTrace (limitLog e) []).cat
         (if n ≤ 2^40 then
           (localTrace (seedLog e) (seedAcc e a)).cat
             ((history e a seed n x (rounds a.preset)).cat (successTrace e a))
          else rejectTrace e)
     else rejectTrace e)

theorem execute (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Done e m a e.cpu f l
      (expected e a (seedAt m a.seed) (total m a) (start m a)) (stepBound m a) := by
  obtain ⟨s,hs,path,src⟩ := before he ha
  have pre := path.flow a (prefixSafe ha he) 12 le_rfl
  unfold expected
  change ∃ f l, Done _ _ _ _ f l _ (80 + iterationBound * rounds a.preset)
  by_cases lt : start m a < total m a
  · rw [ite_eq_left lt] at hs ⊢
    obtain ⟨t,ht,guardPath,seed⟩ := limit ha hs lt
    have head := guardPath.empty a 3 le_rfl
    by_cases bound : total m a ≤ 2^40
    · rw [ite_eq_left bound] at ht ⊢
      have ok : Accepted m a := ⟨lt,bound⟩
      obtain ⟨u,hu,copy⟩ := beginRounds he ha ht (seed.trans src)
      obtain ⟨w,l,hw,loop⟩ := repeatRounds ha ok hu (le_refl (rounds a.preset))
      obtain ⟨f,r,tail⟩ := complete he ha ok hw
      have init := copy.flow a (seedSafe ha he) 9 le_rfl
      exact ⟨_,_,(pre.finish (head.finish (init.finish (loop.finish tail)))).relax (by omega)⟩
    · rw [ite_eq_right bound] at ht ⊢
      obtain ⟨f,l,tail⟩ := invalid he ha (fun ok => bound ok.2) ht
      exact ⟨_,_,(pre.finish (head.finish tail)).relax (by omega)⟩
  · rw [ite_eq_right lt] at hs ⊢
    obtain ⟨f,l,tail⟩ := invalid he ha (fun ok => lt ok.1) hs
    exact ⟨_,_,(pre.finish tail).relax (by omega)⟩

theorem pack (ha : admitted e m a) (res : result m a (f.regs.get .rax).toNat f.mem.read)
    (frame : Frame e a f)
    (acc : ∀ w q, q ∈ dataBytes e w (obs e.cpu l) → allowed a w q)
    (names : ∀ c ∈ calls e (obs e.cpu l), c ∈ spec.callees)
    (peak : stackUse e (obs e.cpu l) ≤ 832)
    (count : l.length ≤ stepBound m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e f l) := by
  refine ⟨res,fun q hq => Or.inl (acc true q hq),?_,
    fun q nw _ ns => (frame q nw (fun sk => ns (inStack ha sk))).trans (ha.2.1.memory q),
    fun _ _ no => no.elim,fun _ => rfl,names,peak,count,rfl⟩
  exact fun q hq => (show Readable a q ∨ Writable a q from acc false q hq).imp id Or.inl

def Verified (e : Env) (m : Memory) (a : Args) :=
  ∃ f l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e f l) ∧ machine.returned e f


theorem realize (he : Entry m a) (ha : admitted e m a) : Verified e m a := by
  obtain ⟨f,l,d⟩ := execute he ha
  exact ⟨_,_,d.run,d.close,pack ha d.value d.frame d.good.access d.good.names
    (stackUse_le_of_all e _ 832 d.good.low) d.size,d.returned⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨f,l,w,c,g,r⟩ := realize he ha
  refine ⟨⟨f,_,l,w,c,rfl⟩,?_⟩
  intro f' run ex
  obtain ⟨l',w',c',rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique w c w' c'
  exact ⟨g,r⟩


end Lantern.X86_64.ShuffledIndex
