import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Loop
import LanternProofs.X86_64.ShuffledPermutation.Scalar14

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



variable {v w : Trace} {l r : Log} {f : Cpu}
structure Done (e : Env) (m : Memory) (a : Args) (s f : Cpu) (l : Log) (v : Trace) (k : Nat) : Prop
    extends Path e a s f l v k where
  close : closes 0 l = true
  returned : machine.returned e f
  frame : Frame e a f
  value : result m a (f.regs.get .rax).toNat f.mem.read

theorem Flow.finish (h : Flow e a s t l v k) (g : Done e m a t f r w n) :
    Done e m a s f (l++r) (v.cat w) (k+n) :=
  ⟨h.toPath.join g.toPath,h.close g.close,g.returned,g.frame,g.value⟩

theorem Done.relax (h : Done e m a s f l v k) (le : k ≤ n) : Done e m a s f l v n :=
  ⟨{h.toPath with size := h.size.trans le},h.close,h.returned,h.frame,h.value⟩


def exitBad (e : Env) := (localTrace [entry e 408 i408] []).cat (localTrace (returnBad e) (retAcc e))

theorem doneBad (ha : admitted e m a) (h408 : Ready e a s408 408) (saved : Saved e s408.mem.read)
    (res : result m a Status.INVALID_SHUFFLED_INDEX s408.mem.read) :
    ∃ f l, Done e m a s408 f l (exitBad e) 9 := by
  generalize st408 : X86.step i408 s408 = s413
  obtain ⟨pc408,l408,fp408,df408,m408,x408,r408⟩ := exec408 h408.live st408.symm
  have p408 := single ha h408 i408 rfl (by decide) (by decide) st408.symm (xs := []) (rfl)
  have h413 : Ready e a s413 413 := h408.move pc408 l408 fp408 df408 m408 .rax r408 ((r408 _ (by decide)).trans h408.slot)
  obtain ⟨f,run,cl,ret,frame,mem,rax,acc,names,low⟩ := finishBad ha h413 (m408.symm ▸ saved)
  have tail : Done e m a s413 f (returnBad e) (localTrace (returnBad e) (retAcc e)) 8 := by
    have good := localGood low acc (retSafe ha) (by rw [names];simp)
    refine ⟨⟨run,good,le_rfl,rfl,acc,names⟩,cl,ret,frame,?_⟩
    rw [rax,x408,mem,m408];exact res
  exact ⟨_,_,(p408.empty a 1 le_rfl).finish tail⟩

def exitShort (e : Env) := (localTrace [entry e 428 i428] []).cat (localTrace (returnShort e) (retAcc e))

theorem doneShort (ha : admitted e m a) (h428 : Ready e a s428 428) (saved : Saved e s428.mem.read)
    (res : result m a Status.BUFFER_TOO_SMALL s428.mem.read) :
    ∃ f l, Done e m a s428 f l (exitShort e) 9 := by
  generalize st428 : X86.step i428 s428 = s433
  obtain ⟨pc428,l428,fp428,df428,m428,x428,r428⟩ := exec428 h428.live st428.symm
  have p428 := single ha h428 i428 rfl (by decide) (by decide) st428.symm (xs := []) (rfl)
  have h433 : Ready e a s433 433 := h428.move pc428 l428 fp428 df428 m428 .rax r428 ((r428 _ (by decide)).trans h428.slot)
  obtain ⟨f,run,cl,ret,frame,mem,rax,acc,names,low⟩ := finishShort ha h433 (m428.symm ▸ saved)
  have tail : Done e m a s433 f (returnShort e) (localTrace (returnShort e) (retAcc e)) 8 := by
    have good := localGood low acc (retSafe ha) (by rw [names];simp)
    refine ⟨⟨run,good,le_rfl,rfl,acc,names⟩,cl,ret,frame,?_⟩
    rw [rax,x428,mem,m428];exact res
  exact ⟨_,_,(p428.empty a 1 le_rfl).finish tail⟩

def exitOk (e : Env) := (localTrace [entry e 391 i391] []).cat (localTrace (returnOk e) (retAcc e))

theorem doneOk (ha : admitted e m a) (h391 : Ready e a s391 391) (saved : Saved e s391.mem.read)
    (res : result m a Status.OK s391.mem.read) :
    ∃ f l, Done e m a s391 f l (exitOk e) 9 := by
  generalize st391 : X86.step i391 s391 = s393
  obtain ⟨pc391,l391,fp391,df391,m391,x391,r391⟩ := exec391 h391.live st391.symm
  have p391 := single ha h391 i391 rfl (by decide) (by decide) st391.symm (xs := []) (rfl)
  have h393 : Ready e a s393 393 := h391.move pc391 l391 fp391 df391 m391 .rax r391 ((r391 _ (by decide)).trans h391.slot)
  obtain ⟨f,run,cl,ret,frame,mem,rax,acc,names,low⟩ := finishOk ha h393 (m391.symm ▸ saved)
  have tail : Done e m a s393 f (returnOk e) (localTrace (returnOk e) (retAcc e)) 8 := by
    have good := localGood low acc (retSafe ha) (by rw [names];simp)
    refine ⟨⟨run,good,le_rfl,rfl,acc,names⟩,cl,ret,frame,?_⟩
    rw [rax,x391,mem,m391];exact res
  exact ⟨_,_,(p391.empty a 1 le_rfl).finish tail⟩
theorem prefixSafe (ha : admitted e m a) (he : Entry m a) :
    ∀ z ∈ prefixAcc e a, Safe e a z := by
  intro z hx
  simp only [prefixAcc,savedAcc,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sk ha true 168 (by decide)
  · exact sk ha true 160 (by decide)
  · exact sk ha true 152 (by decide)
  · exact sk ha true 144 (by decide)
  · exact sk ha true 136 (by decide)
  · exact sk ha true 128 (by decide)
  · exact readPerm he.countFit (fun _ h => .inl h)

theorem seedSafe (ha : admitted e m a) (he : Entry m a) :
    ∀ z ∈ seedAcc e a, Safe e a z := by
  have seed (i) (hi : i+8 ≤ 32) : Safe e a (rd (a.seed+i) 8) := by
    have := he.seedFit
    exact readPerm (by unfold Fits at *;omega) (fun _ h => .inr (.inl (by unfold Within at *;omega)))
  intro z hx
  simp only [seedAcc,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed 0 (by decide)
  · exact sk ha true 40 (by decide)
  · exact seed 8 (by decide)
  · exact sk ha true 48 (by decide)
  · exact seed 16 (by decide)
  · exact sk ha true 56 (by decide)
  · exact seed 24 (by decide)
  · exact sk ha true 64 (by decide)


theorem headSafe (l : Layout m a n) : ∀ d ∈ headAcc a, Safe e a d := by
  intro d hd q hq _
  simp only [headAcc,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (l.outRange (k := 8) (by omega) (within_of_add (l.outFit (k := 8) (by omega)) (List.mem_range.mp hi)))
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (l.outRange (k := 8) (by omega) (within_of_add (l.outFit (k := 8) (by omega)) (List.mem_range.mp hi)))

theorem initSafe (l : Layout m a n) : ∀ d ∈ identityAcc a n, Safe e a d := by
  intro d hd q hq _
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp hd
  have lt := List.mem_range.mp hk
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  exact Or.inr (l.slotRange lt (within_of_add (l.slotFit lt) (List.mem_range.mp hi)))

theorem initLength (e : Env) (k : Nat) : (identityLog e k).length ≤ 8*k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [identityLog,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      show (initLog e).length = 4 from rfl]
    unfold identityLog at ih;omega

end Lantern.X86_64.ShuffledPermutation
