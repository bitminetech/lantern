import LanternProofs.X86_64.SeenAddBits.Advance

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def loopData (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | _,0 => returnData e
  | i,n+1 => (if i < span a then [⟨false,addr (a.bits+i),1⟩] else []) ++
    [⟨true,addr (dest m a+64+i),1⟩] ++ loopData e m a (i+1) n

def loopLog (e : Env) (_m : Memory) (a : Args) : Nat → Nat → Log
  | _,0 => exitPath e 129
  | i,n+1 => testLog e ++
    (if i < span a then [(e.base+addr 107,op107)] else []) ++
    tailLog e ++ loopLog e _m a (i+1) n

theorem loop (he : Entry m a) (ha : admitted e m a) (len : i+n = 256)
    (b : Cursor e m a i s (if i < 256 then 100 else 129)) :
    Runs e m a s (loopLog e m a i n) (loopData e m a i n) := by
  induction n generalizing i s  with
  | zero =>
    have eq : i = 256 := by omega
    subst i
    exact exitRun he ha b
  | succ n ih =>
    have hi : i < 256 := by omega
    rw [ite_eq_left hi] at b
    obtain ⟨q,c,z,test⟩ := testByte he ha hi b
    by_cases small : i < span a
    · simp only [small,↓reduceIte] at c;rw [loopLog,loopData];simp only [small,↓reduceIte]
      obtain ⟨_,c,v,fetch⟩ := fetchByte he ha small c
      obtain ⟨_,d,step⟩ := advance he ha hi c v
      have walk := ih (i := i+1) (by omega) d
      exact test _ _ (fetch _ _ (step _ _ (walk)))
    · simp only [small,↓reduceIte] at c;rw [loopLog,loopData];simp only [small,↓reduceIte]
      have v : (q.regs.get .rax).setWidth 8 = payload m a i := by rw [z,payload,ite_eq_right small];rfl
      obtain ⟨_,d,step⟩ := advance he ha hi c v
      have walk := ih (i := i+1) (by omega) d
      exact test _ _ (step _ _ (walk))

def footprintData (e : Env) (m : Memory) (a : Args) :=
  introData a ++ copyData m a ++ loopData e m a 0 256

def footprint (e : Env) (m : Memory) (a : Args) :=
  introLog e ++ (copyLog e ++ (spanLog e ++ loopLog e m a 0 256))

attribute [local irreducible] loopLog loopData in
theorem execute (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (footprint e m a) (footprintData e m a) := by
  obtain ⟨_,b,introPath⟩ := prepare he ha
  obtain ⟨_,c,v,headerPath⟩ := copyAll he ha b
  obtain ⟨_,d,spanPath⟩ := prepareSpan he ha c v
  have walk := loop he ha (i := 0) (n := 256) (by decide) d
  exact introPath _ _ (headerPath _ _ (spanPath _ _ (walk)))

end Lantern.X86_64.SeenAddBits
