import LanternProofs.ARM64.SeenIndex.Advance

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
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


variable {l : Layout} {T : Index}
variable {stop : Lantern.Reference.Address} {U : Index} {xs : List (Nat × Lantern.Reference.Address)}

def scanLog (e : Env) (l : Layout) (h : Lantern.Reference.Address) : Nat → List Event
  | 0 => probeLog e l h
  | n+1 => probeLog e l h ++ advanceLog e ++ scanLog e l (l.next h) n

theorem scan (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (pr : Probe l T h n stop) (b : Cursor e a l i h s 26)
    (c : Installed m l s.mem.read8 T) :
    ∃ t, Cursor e a l i (l.slot stop) t 31 ∧ Installed m l t.mem.read8 T ∧
       Path e s t (scanLog e l h n) := by
  have hv : Valid l a := eq.symm ▸ he.valid
  induction pr generalizing s with
  | hit z =>
    obtain ⟨t,b',c',path⟩ := inspectCell hv ha b c
    rw [ite_eq_left z] at b'
    exact ⟨t,b',c',path⟩
  | more ne _ ih =>
    obtain ⟨t,b',c',path⟩ := inspectCell hv ha b c
    rw [ite_eq_right ne] at b'
    obtain ⟨t',b'',c'',hop⟩ := advance ha b' c'
    obtain ⟨t'',b3,c3,rest⟩ := ih b'' c''
    refine ⟨_,b3,c3,?_⟩
    intro f z run
    simp only [scanLog,List.append_assoc]
    exact path _ _ (hop _ _ (rest _ _ run))

def testLog (e : Env) := [quiet e 16,quiet e 17]
def fillLog (e : Env) (l : Layout) (i : Nat) : List (Nat × Lantern.Reference.Address) → List Event
  | [] => testLog e
  | (n,h)::xs => testLog e ++ digestLog e l i ++ scanLog e l (l.digest i) n ++
      putLog e l h ++ fillLog e l (i+1) xs

theorem rebuild (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (pr : Fill l i T xs U) (b : Row e a l i s 16) (c : Installed m l s.mem.read8 T) :
    ∃ t, Row e a l l.count t 34 ∧ Installed m l t.mem.read8 U ∧
      Path e s t (fillLog e l i xs) := by
  have hv : Valid l a := eq.symm ▸ he.valid
  induction pr generalizing s with
  | done =>
    obtain ⟨t,hb,hm,p⟩ := test16 hv ha (Nat.le_refl _) b
    rw [ite_eq_right (Nat.lt_irrefl _)] at hb
    exact ⟨t,hb,by rw [hm];exact c,p⟩
  | @step idx tbl n term tail fin hi search _ _ ih =>
    obtain ⟨t,hb,hm,p⟩ := test16 hv ha (Nat.le_of_lt hi) b
    rw [ite_eq_left hi] at hb
    obtain ⟨s₁,b₁,c₁,p₁⟩ := digest he ha eq hi hb (T := tbl) (by rw [hm];exact c)
    obtain ⟨s₂,b₂,c₂,p₂⟩ := scan he ha eq search b₁ c₁
    obtain ⟨s₃,b₃,c₃,p₃⟩ := putKey hv ha hi b₂ c₂
    obtain ⟨s₄,b₄,c₄,p₄⟩ := ih b₃ c₃
    refine ⟨_,b₄,c₄,?_⟩
    intro f z run
    simp only [fillLog,List.append_assoc]
    exact p _ _ (p₁ _ _ (p₂ _ _ (p₃ _ _ (p₄ _ _ run))))

end Lantern.ARM64.SeenIndex
