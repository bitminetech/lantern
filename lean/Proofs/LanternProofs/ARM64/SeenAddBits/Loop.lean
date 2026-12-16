import LanternProofs.ARM64.SeenAddBits.Exit

namespace Lantern.ARM64.SeenAddBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBits
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}


def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 35,quiet e 36]
  | i,n+1 => [quiet e 27,quiet e 28,quiet e 29] ++
    (if i < span a then [octetLog e 30 false (a.bits + i)] else []) ++
    [octetLog e 31 true (dest m a+64 + i),quiet e 32,quiet e 33,quiet e 34] ++ loopLog e m a (i+1) n

theorem loop (he : Entry m a) (ha : admitted e m a) (len : i+n = 256)
    (b : Cursor e m a i s (if i < 256 then 27 else 35)) :
    Runs e m a s (loopLog e m a i n) := by
  induction n generalizing i s  with
  | zero =>
    have eq : i = 256 := by omega
    subst i
    exact exitRun he ha b
  | succ n ih =>
    have hi : i < 256 := by omega
    rw [ite_eq_left hi] at b
    obtain ⟨t,c,z,start⟩ := clear ha b
    obtain ⟨q,c,z,test⟩ := testByte he ha hi c z
    by_cases small : i < span a
    · simp only [small,↓reduceIte] at c;rw [loopLog];simp only [small,↓reduceIte]
      obtain ⟨_,c,v,fetch⟩ := fetchByte he ha small c
      obtain ⟨_,h,post,num,ptr,lim,bits,save⟩ := storeByte he ha hi c v
      obtain ⟨_,d,step⟩ := advance ha hi h post num ptr lim bits
      have walk := ih (i := i+1) (by omega) d
      obtain ⟨last,walk,ret,ok⟩ := walk
      have walk := step _ _ walk
      exact ⟨last,start _ _ (test _ _ (fetch _ _ (save _ _ walk))),ret,ok⟩
    · simp only [small,↓reduceIte] at c;rw [loopLog];simp only [small,↓reduceIte]
      have v : (get q 10).setWidth 8 = payload m a i := by rw [z,payload,ite_eq_right small];rfl
      obtain ⟨_,h,post,num,ptr,lim,bits,save⟩ := storeByte he ha hi c v
      obtain ⟨_,d,step⟩ := advance ha hi h post num ptr lim bits
      have walk := ih (i := i+1) (by omega) d
      obtain ⟨last,walk,ret,ok⟩ := walk
      have walk := step _ _ walk
      exact ⟨last,start _ _ (test _ _ (save _ _ walk)),ret,ok⟩

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  introLog e a ++ (copyLog e m a ++ (spanLog e ++ loopLog e m a 0 256))

attribute [local irreducible] loopLog in
theorem execute (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  obtain ⟨_,b,introPath⟩ := prepare he ha
  obtain ⟨_,c,v,headerPath⟩ := copyAll he ha b
  obtain ⟨_,d,spanPath⟩ := prepareSpan he ha c v
  have walk := loop he ha (i := 0) (n := 256) (by decide) d
  obtain ⟨last,walk,ret,ok⟩ := walk
  exact ⟨last,introPath _ _ (headerPath _ _ (spanPath _ _ walk)),ret,ok⟩

end Lantern.ARM64.SeenAddBits
