import LanternProofs.RISCV64.SeenIndex.Advance

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

variable {l : Layout} {T : Index}
variable {stop : Addr} {U : Index} {xs : List (Nat × Addr)}

def scanLog (e : Env) (l : Layout) (h : Addr) : Nat → List Event
  | 0 => probeLog e l h
  | n+1 => probeLog e l h ++ advanceLog e ++ scanLog e l (l.next h) n

theorem scan (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (pr : Probe l T h n stop) (b : Cursor e a l i h u s 92)
    (c : Installed m l s.mem T) :
    ∃ v t, Cursor e a l i (l.slot stop) v t 114 ∧ Installed m l t.mem T ∧
      t.reg 5 = addr (l.cell (l.slot stop).toNat) ∧ Path e m a u s v t (scanLog e l h n) := by
  have hv : Valid l a := eq.symm ▸ he.valid
  induction pr generalizing u s with
  | hit z =>
    obtain ⟨v,t,b',c',ptr,path⟩ := inspectCell he ha eq b c
    rw [ite_eq_left z] at b'
    exact ⟨v,t,b',c',ptr,path⟩
  | more ne _ ih =>
    obtain ⟨v,t,b',c',_,path⟩ := inspectCell he ha eq b c
    rw [ite_eq_right ne] at b'
    obtain ⟨w,t',b'',c'',hop⟩ := advance b' c'
    obtain ⟨w,t'',b3,c3,loc,rest⟩ := ih b'' c''
    refine ⟨_,_,b3,c3,loc,?_⟩
    intro z run
    simp only [scanLog,List.append_assoc]
    exact path _ (hop _ (rest _ run))

def testLog (e : Env) := [quiet e 44]
def fillLog (e : Env) (l : Layout) (i : Nat) : List (Nat × Addr) → List Event
  | [] => testLog e
  | (n,h)::xs => testLog e ++ digestLog e l i ++ scanLog e l (l.digest i) n ++
      putLog e l h ++ fillLog e l (i+1) xs

theorem rebuild (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (pr : Fill l i T xs U) (b : Row e a l i u s 44) (c : Installed m l s.mem T) :
    ∃ v t, Row e a l l.count v t 124 ∧ Installed m l t.mem U ∧
      Path e m a u s v t (fillLog e l i xs) := by
  have hv : Valid l a := eq.symm ▸ he.valid
  induction pr generalizing u s with
  | done =>
    obtain ⟨v,t,hb,hm,p⟩ := test44 hv (Nat.le_refl _) b
    rw [ite_eq_right (Nat.lt_irrefl _)] at hb
    exact ⟨v,t,hb,by rw [hm];exact c,fun _ run => p.pre run⟩
  | @step idx tbl n term tail fin hi search _ _ ih =>
    obtain ⟨v,t,hb,hm,p⟩ := test44 hv (Nat.le_of_lt hi) b
    rw [ite_eq_left hi] at hb
    obtain ⟨w,s₁,b₁,c₁,p₁⟩ := digest he ha eq hi hb (T := tbl) (by rw [hm];exact c)
    obtain ⟨w,s₂,b₂,c₂,ptr,p₂⟩ := scan he ha eq search b₁ c₁
    obtain ⟨w,s₃,b₃,c₃,p₃⟩ := putKey he ha eq hi b₂ c₂ ptr
    obtain ⟨w,s₄,b₄,c₄,p₄⟩ := ih b₃ c₃
    refine ⟨_,_,b₄,c₄,?_⟩
    intro z run
    simp only [fillLog,List.append_assoc]
    exact p.pre (p₁ _ (p₂ _ (p₃ _ (p₄ _ run))))

end Lantern.Proofs.RISCV64.SeenIndex
