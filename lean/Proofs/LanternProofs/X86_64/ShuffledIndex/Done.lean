import LanternProofs.X86_64.ShuffledIndex.Loop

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


variable {v w : Trace} {l r : Log} {f : Cpu}
structure Done (e : Env) (m : Memory) (a : Args) (s f : Cpu) (l : Log) (v : Trace) (k : Nat) : Prop
    extends Path e a s f l v k where
  close : closes 0 l = true
  returned : machine.returned e f
  live : f.ms = none
  frame : Frame e a f
  value : result m a (f.regs.get .rax).toNat f.mem.read

theorem Flow.finish (h : Flow e a s t l v k) (g : Done e m a t f r w n) :
    Done e m a s f (l++r) (v.cat w) (k+n) :=
  ⟨h.toPath.join g.toPath,h.close g.close,g.returned,g.live,g.frame,g.value⟩

theorem Done.relax (h : Done e m a s f l v k) (le : k ≤ n) : Done e m a s f l v n :=
  ⟨{h.toPath with size := h.size.trans le},h.close,h.returned,h.live,h.frame,h.value⟩

def rejectTrace (e : Env) :=
  (localTrace [entry e 271 i271] []).cat (localTrace (returnBad e) (retAcc e))

theorem invalid (he : Entry m a) (ha : admitted e m a) (bad : ¬ Accepted m a)
    (h : Base e m a s 271 (start m a)) :
    ∃ f l, Done e m a s f l (rejectTrace e) 9 := by
  let s271 := s
  have h271 : Ready e a s271 271 := h.toReady
  generalize st271 : X86.step i271 s271 = s276
  obtain ⟨pc271,l271,fp271,df271,m271,x271,r271⟩ := exec271 h271.live st271.symm
  have p271 := single ha h271 i271 rfl (by decide) (by decide) st271.symm (xs := []) (rfl)
  have h276 : Ready e a s276 276 := h271.move pc271 l271 fp271 df271 m271 .rax r271 ((r271 _ (by decide)).trans h271.slot)
  obtain ⟨f,run,cl,ret,live,frame,mem,rax,acc,names,low⟩ := finishBad ha h276 (m271.symm ▸ h.saved)
  have tail : Done e m a s276 f (returnBad e) (localTrace (returnBad e) (retAcc e)) 8 := by
    have good := localGood low acc (retSafe ha) (by rw [names];simp)
    refine ⟨⟨run,good,le_rfl,rfl,acc,names⟩,cl,ret,live,frame,?_⟩
    rw [rax,x271,mem,m271]
    apply failure bad
    intro i hi
    exact h.original _ (fun ns => (ha.2.1.stackApart _ (inStack ha ns)).2.2 (inside he.outFit hi))
  exact ⟨_,_,(p271.empty a 1 le_rfl).finish tail⟩

def publishLog (e : Env) := [entry e 251 i251,entry e 254 i254]
def publishAcc (a : Args) := [wr a.out 8]
def successTrace (e : Env) (a : Args) :=
  (localTrace (testLog e a) []).cat
    ((localTrace (publishLog e) (publishAcc a)).cat (localTrace (returnOk e) (retAcc e)))

theorem complete (he : Entry m a) (ha : admitted e m a) (ok : Accepted m a)
    (h : Round e m a s 84 (finalIndex m a) (rounds a.preset)) :
    ∃ f l, Done e m a s f l (successTrace e a) 12 := by
  obtain ⟨s251,h1,test⟩ := testRounds ha h le_rfl
  rw [ite_eq_right (Nat.lt_irrefl _)] at h1
  have h251 := h1.toReady
  generalize st251 : X86.step i251 s251 = s254
  obtain ⟨pc251,l251,fp251,df251,m251,r251⟩ := exec251 h251.live st251.symm
  have p251 := single ha h251 i251 rfl (by decide) (by decide) st251.symm (xs := [wr a.out 8]) (by simp [accessOf,dataAccesses,operandAccess,i251,Ea.addr,Ea.offset,h1.out,wr,Size.bytes])
  rw [h1.out,h1.idx] at m251
  have intact (q) (nw : ¬Writable a q) : s254.mem.read q = s251.mem.read q := by
    rw [m251];exact writeSize_q_unchanged _ _ _ he.outFit q nw
  have fr : Frame e a s254 := fun q nw ns => (intact q nw).trans (h1.frame q nw ns)
  have saved : Saved e s254.mem.read := h1.saved.keep ha fun q hq =>
    intact q (ha.2.1.stackApart _ (inStack ha (localByte ha (by decide) hq))).2.2
  have h254 : Ready e a s254 254 := h251.store pc251 l251 fp251 df251 r251 fr rfl
  generalize st254 : X86.step i254 s254 = s256
  obtain ⟨pc254,l254,fp254,df254,m254,x254,r254⟩ := exec254 h254.live st254.symm
  have p254 := single ha h254 i254 rfl (by decide) (by decide) st254.symm (xs := []) (rfl)
  have h256 : Ready e a s256 256 := h254.move pc254 l254 fp254 df254 m254 .rax r254 ((r254 _ (by decide)).trans h254.slot)
  obtain ⟨f,run,cl,ret,live,frame,mem,rax,acc,names,low⟩ := finishOk ha h256 (m254.symm ▸ saved)
  have tail : Done e m a s256 f (returnOk e) (localTrace (returnOk e) (retAcc e)) 8 := by
    have good := localGood low acc (retSafe ha) (by rw [names];simp)
    refine ⟨⟨run,good,le_rfl,rfl,acc,names⟩,cl,ret,live,frame,?_⟩
    rw [rax,x254,mem,m254,m251]
    apply success ok
    exact (readLE_write8 _ _ _ he.outFit).trans (Nat.mod_eq_of_lt
      (Nat.lt_trans (prefixBound _ ok.1 _) (u64At_lt m a.count)))
  have safe : ∀ z ∈ publishAcc a, Safe e a z := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    intro q hq _
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    exact within_of_add he.outFit (List.mem_range.mp hi)
  have publish : Segment e s251 s256 (publishLog e) (publishAcc a) := p251.join p254
  exact ⟨_,_,(test.empty a 2 le_rfl).finish ((publish.flow a safe 2 le_rfl).finish tail)⟩

end Lantern.X86_64.ShuffledIndex
