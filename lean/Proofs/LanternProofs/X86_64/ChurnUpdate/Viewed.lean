import LanternProofs.X86_64.ChurnUpdate.Valid

namespace Lantern.Proofs.X86_64.ActivationChurn

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ActivationChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


variable {viewer : Contract.Env}
theorem checkReadsIn (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (p : Val) (hp : p ∈ nestedReadsIn viewer e k m a ++ added viewer k m a) : readable k m a p := by
  rcases List.mem_append.mp hp with rd|rd
  · rcases List.mem_append.mp rd with hit|extra
    · exact .inl (.inl (Lantern.Proofs.X86_64.BalanceChurn.readsValid viewer m (activeArgs e a) (activeEntry h v ent) p hit))
    · unfold Lantern.Proofs.X86_64.BalanceChurn.added at extra
      split at extra
      · rcases List.mem_append.mp extra with left|right
        · exact .inl (.inr (.inl (Lantern.Proofs.X86_64.BalanceChurn.withinVisible (Lantern.Proofs.X86_64.BalanceChurn.configFit ent _ (.inl rfl)) left)))
        · exact .inl (.inr (.inr (Lantern.Proofs.X86_64.BalanceChurn.withinVisible (Lantern.Proofs.X86_64.BalanceChurn.configFit ent _ (.inr rfl)) right)))
      · cases extra
  · unfold added at rd
    split at rd
    · exact .inr (withinVisible (configFit ent _ rfl) rd)
    · cases rd

structure Viewed (e viewer : Contract.Env) (k : Kind) (m : Memory) (a : Args) (l : Site)
    (f : Cpu) (tr : Trace) : Prop where
  part : Chunk e viewer e.cpu f tr (nestedReadsIn viewer e k m a ++ added viewer k m a) (stores viewer m a)
    [(Lantern.Reference.BalanceChurn.spec k).name,"lantern_get_total_active_balance","lantern_get_current_epoch"]
  closed : closes 0 tr = true
  pcs : tr.map Prod.fst = control e k m a l
  len : tr.length ≤ stepBound m a

set_option linter.constructorNameAsVariable false in
theorem evalIn (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (inc : ∀ p, stack e p → stack viewer p) :
    ∃ f tr, Viewed e viewer k m a l f tr ∧ Returned e f ∧
      f.ms = none ∧ Stable e m a f ∧ result k m a (f.regs.get .rax).toNat f.mem.read := by
  obtain ⟨s,pre⟩ := beginCall h v inc
  obtain ⟨t,xs,inv⟩ := invoke h v inc ent pre
  obtain ⟨f,done'⟩ := complete h v inc ent inv.post
  let tr := combined e k m a l xs
  have o : Viewed e viewer k m a l f tr := by
    refine ⟨?_,fullClose e l k m a inv.closed,?_,
      lengthBound e k m a l xs inv.len⟩
    · simpa only [tr,combined,List.nil_append,List.cons_append,List.append_nil]
        using pre.chunk.join (inv.part.join done'.part)
    unfold tr combined control
    rw [List.map_append,List.map_append,inv.pcs]
  refine ⟨f,tr,o,done'.ret,done'.live,done'.stable,?_⟩
  with_reducible exact done'.result

end Lantern.Proofs.X86_64.ActivationChurn

namespace Lantern.Proofs.X86_64.BalanceChurn

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BalanceChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


variable {viewer : Contract.Env}
theorem checkReadsIn (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (p : Val) (hp : p ∈ calleeReads viewer m (args e a) ++ added viewer k m a) : readable k m a p := by
  rcases List.mem_append.mp hp with rd|rd
  · exact .inl (readsValid viewer m (args e a) (relocated h v ent) p rd)
  · unfold added at rd
    split at rd
    · rcases List.mem_append.mp rd with left|right
      · exact .inr (.inl (withinVisible (configFit ent _ (.inl rfl)) left))
      · exact .inr (.inr (withinVisible (configFit ent _ (.inr rfl)) right))
    · cases rd

end Lantern.Proofs.X86_64.BalanceChurn
