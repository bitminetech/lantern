import LanternProofs.X86_64.lantern_is_merge_transition_complete.Frame

/-! Ordered observations of real execution fragments before wrapper filtering. -/
namespace Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

abbrev Trace := List (Val × Instr)

structure Observed (e : Env) (s : Cpu) (trace : Trace) (data : List DataAccess) : Prop where
  access : accessList (observe s (trace.map Prod.snd)) = data
  within : ∀ x ∈ observe s (trace.map Prod.snd),
    (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 136

theorem Observed.nil (e : Env) (s : Cpu) : Observed e s [] [] :=
  ⟨rfl, fun _ h => (List.not_mem_nil h).elim⟩

theorem Observed.one {e : Env} {s : Cpu} {pc : Val} {i : Instr} {data : List DataAccess}
    (ha : accessOf i s = data) (hs : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 136) :
    Observed e s [(pc, i)] data := by
  refine ⟨?_, ?_⟩
  · simpa only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] using ha
  · simpa only [List.map_cons, List.map_nil, observe, List.mem_singleton] using
      (fun y (hy : y = (s, i)) => hy.symm ▸ hs)

theorem Observed.append {e : Env} {s t : Cpu} {tr tail : Trace} {a b : List DataAccess}
    (hr : Lantern.Models.X86_64.Run e.fetch s tr t)
    (hp : Observed e s tr a) (hq : Observed e t tail b) : Observed e s (tr ++ tail) (a ++ b) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append, observe_append, run_foldl_eq hr]
    simp only [accessList, List.flatMap_append]
    change accessList (observe s (tr.map Prod.snd)) ++ accessList (observe t (tail.map Prod.snd)) = _
    rw [hp.access, hq.access]
  · simp only [List.map_append, observe_append, run_foldl_eq hr, List.mem_append]
    exact fun x h => h.elim (hp.within x) (hq.within x)

theorem stackHeight {e : Env} {m : Memory} {a : Args} (ha : Admit e m a)
    {k : Nat} (hk : k ≤ 128) :
    (e.cpu.regs.get .rsp + 8 - addr (origin e - k)).toNat ≤ 136 := by
  have hr := (originRoom ha).1
  have hf := (originRoom ha).2
  have hrsp : addr (origin e) = e.cpu.regs.get .rsp := BitVec.ofNat_toNat 64 _
  have he : origin e - k + (k + 8) = origin e + 8 := by omega
  have hb : e.cpu.regs.get .rsp + 8 - addr (origin e - k) = addr (k + 8) := by
    rw [← hrsp, ← show addr (origin e + 8) = addr (origin e) + 8 from BitVec.ofNat_add _ _,
      ← he]
    change BitVec.ofNat 64 (origin e - k + (k + 8)) - BitVec.ofNat 64 (origin e - k) =
      BitVec.ofNat 64 (k + 8)
    rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem frameHeight {e : Env} {m : Memory} {a : Args} (ha : Admit e m a) {s : Cpu}
    (hs : s.regs.get .rsp = addr (localBase e)) :
    (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 136 := by
  rw [hs]
  exact stackHeight ha (k := 120) (by decide)

theorem leafHeight {e : Env} {m : Memory} {a : Args} (ha : Admit e m a) :
    (e.cpu.regs.get .rsp + 8 - addr (stackBase e)).toNat ≤ 136 :=
  stackHeight ha (k := 128) (by decide)

structure Plan where
  trace : Trace
  accesses : List DataAccess

def Plan.append (a b : Plan) : Plan := ⟨a.trace ++ b.trace, a.accesses ++ b.accesses⟩

def Follows (e : Env) (s : Cpu) (t : Trace) (p : Plan) : Prop :=
  t = p.trace ∧ Observed e s t p.accesses

theorem Follows.append {e : Env} {s u : Cpu} {t v : Trace} {a b : Plan}
    (hr : Lantern.Models.X86_64.Run e.fetch s t u)
    (h : Follows e s t a) (k : Follows e u v b) : Follows e s (t ++ v) (a.append b) :=
  ⟨by rw [h.1, k.1]; rfl, Observed.append hr h.2 k.2⟩

end Lantern.Proofs.X86_64.lantern_is_merge_transition_complete
