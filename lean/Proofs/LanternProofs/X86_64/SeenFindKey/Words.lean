import LanternProofs.X86_64.SeenFindKey.Pairs

namespace Lantern.X86_64.SeenFindKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def compareLog (e : Env) (m : Memory) (a : Args) (h : Lantern.Reference.Address) :=
  [(e.base+addr 71,op71),(e.base+addr 75,op75)] ++ (pairLog79 e ++
    if same m a h 0 then pairLog89 e ++
      if same m a h 8 then pairLog100 e ++
        if same m a h 16 then pairLog111 e else []
      else []
    else [])
def compareData (m : Memory) (a : Args) (h : Lantern.Reference.Address) : List DataAccess :=
  ⟨false,addr (a.seen+8),8⟩ :: (pairData m a h 0 ++
    if same m a h 0 then pairData m a h 8 ++
      if same m a h 8 then pairData m a h 16 ++
        if same m a h 16 then pairData m a h 24 else []
      else []
    else [])

theorem compareRun (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (b : Row e a m (slot m a h) s 71) (p : s.regs.get .rax = addr (pos m a h)) :
    ∃ t, Row e a m (slot m a h) t (if candidate m a h = query m a then 131 else 122) ∧
      Path e m a s t (compareLog e m a h) (compareData m a h) := by
  obtain ⟨s79,h79,p79,f71⟩ := follow he ha hn b p
  simp only [compareLog,compareData,candidate_eq]
  obtain ⟨s89,h89,p89,f79⟩ := checkWord79 he ha hn h79 p79
  by_cases e0 : same m a h 0
  case neg =>
    simp only [e0,false_and,↓reduceIte] at h89 ⊢
    exact ⟨s89,h89,fun _ _ walk => f71 _ _ (f79 _ _ (walk))⟩
  simp only [e0,true_and,↓reduceIte] at h89 ⊢
  obtain ⟨s100,h100,p100,f89⟩ := checkWord89 he ha hn h89 p89
  by_cases e1 : same m a h 8
  case neg =>
    simp only [e1,false_and,↓reduceIte] at h100 ⊢
    exact ⟨s100,h100,fun _ _ walk => f71 _ _ (f79 _ _ (f89 _ _ (walk)))⟩
  simp only [e1,true_and,↓reduceIte] at h100 ⊢
  obtain ⟨s111,h111,p111,f100⟩ := checkWord100 he ha hn h100 p100
  by_cases e2 : same m a h 16
  case neg =>
    simp only [e2,false_and,↓reduceIte] at h111 ⊢
    exact ⟨s111,h111,fun _ _ walk => f71 _ _ (f79 _ _ (f89 _ _ (f100 _ _ (walk))))⟩
  simp only [e2,true_and,↓reduceIte] at h111 ⊢
  obtain ⟨s122,h122,p122,f111⟩ := checkWord111 he ha hn h111 p111
  exact ⟨s122,h122,fun _ _ walk => f71 _ _ (f79 _ _ (f89 _ _ (f100 _ _ (f111 _ _ (walk)))))⟩

end Lantern.X86_64.SeenFindKey
