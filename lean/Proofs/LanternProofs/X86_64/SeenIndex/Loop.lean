import LanternProofs.X86_64.SeenIndex.Advance

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

variable {l : Layout} {T : Index}
variable {stop : Lantern.Reference.Address} {U : Index} {xs : List (Nat × Lantern.Reference.Address)}

def scanData (l : Layout) (h : Lantern.Reference.Address) : Nat → List DataAccess
  | 0 => probeData l h
  | n+1 => probeData l h ++ scanData l (l.next h) n

def scanLog (e : Env) (l : Layout) (h : Lantern.Reference.Address) : Nat → Log
  | 0 => probeLog e
  | n+1 => probeLog e ++ advanceLog e ++ scanLog e l (l.next h) n

theorem scan (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (pr : Probe l T h n stop) (b : Cursor e a l i h s 103)
    (c : Installed m l s.mem.read T) :
    ∃ t, Cursor e a l i (l.slot stop) t 118 ∧ Installed m l t.mem.read T ∧
       Path e m a s t (scanLog e l h n) (scanData l h n) := by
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
    intro z y run
    simp only [scanLog,scanData,List.append_assoc]
    exact path _ _ (hop _ _ (rest _ _ run))

def testLog (e : Env) := [(e.base+addr 49,op49),(e.base+addr 52,op52)]
def fillLog (e : Env) (l : Layout) (i : Nat) : List (Nat × Lantern.Reference.Address) → Log
  | [] => testLog e
  | (n,_)::xs => testLog e ++ digestLog e ++ scanLog e l (l.digest i) n ++
      putLog e ++ fillLog e l (i+1) xs

def fillData (l : Layout) (i : Nat) : List (Nat × Lantern.Reference.Address) → List DataAccess
  | [] => []
  | (n,h)::xs => digestData l i ++ scanData l (l.digest i) n ++ putData l h ++ fillData l (i+1) xs

theorem rebuild (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (pr : Fill l i T xs U) (b : Row e a l i s 49) (c : Installed m l s.mem.read T) :
    ∃ t, Row e a l l.count t 131 ∧ Installed m l t.mem.read U ∧
      Path e m a s t (fillLog e l i xs) (fillData l i xs) := by
  have hv : Valid l a := eq.symm ▸ he.valid
  induction pr generalizing s with
  | done =>
    obtain ⟨t,hb,hm,p⟩ := test49 ha (by have := hv.count64;omega) b
    rw [ite_eq_left (Nat.sub_self _)] at hb
    exact ⟨t,hb,by rw [hm];exact c,p⟩
  | @step idx tbl n term tail fin hi search _ _ ih =>
    obtain ⟨t,hb,hm,p⟩ := test49 ha (by have := hv.count64;omega) b
    rw [ite_eq_right (by omega : l.count - idx ≠ 0)] at hb
    obtain ⟨s₁,b₁,c₁,p₁⟩ := digest he ha eq hi hb (T := tbl) (by rw [hm];exact c)
    obtain ⟨s₂,b₂,c₂,p₂⟩ := scan he ha eq search b₁ c₁
    obtain ⟨s₃,b₃,c₃,p₃⟩ := putKey hv ha hi b₂ c₂
    obtain ⟨s₄,b₄,c₄,p₄⟩ := ih b₃ c₃
    refine ⟨_,b₄,c₄,?_⟩
    intro z y run
    simp only [fillLog,fillData,List.append_assoc]
    exact p _ _ (p₁ _ _ (p₂ _ _ (p₃ _ _ (p₄ _ _ run))))

end Lantern.X86_64.SeenIndex
