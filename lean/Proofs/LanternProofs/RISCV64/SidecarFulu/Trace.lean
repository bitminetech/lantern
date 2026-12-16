import LanternProofs.RISCV64.SidecarFulu.Equal
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

structure Same (e f : Env) (xs ys : List Event) : Prop where
  pcs : xs.map Event.pc = ys.map Event.pc
  bytes : xs.flatMap Event.accesses = ys.flatMap Event.accesses
  called : calls e xs = calls f ys

theorem Same.append {e f xs ys us vs} (h : Same e f xs ys) (k : Same e f us vs) :
    Same e f (xs ++ us) (ys ++ vs) := by
  refine ⟨by rw [List.map_append,List.map_append,h.pcs,k.pcs],
    by rw [List.flatMap_append,List.flatMap_append,h.bytes,k.bytes],?_⟩
  simp only [calls,List.filterMap_append]
  exact congr (congrArg List.append h.called) k.called

private theorem quiet {f : Env} {xs ys : List Event} (hx : ∀ x ∈ xs, x.target = none)
    (hy : ∀ y ∈ ys, y.target = none) : calls e xs = calls f ys := by
  have noneOf (z : Env) (l : List Event) (h : ∀ x ∈ l, x.target = none) : calls z l = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨x,hx,hc⟩ := List.mem_filterMap.mp hc
    simp [h x hx] at hc
  rw [noneOf e xs hx,noneOf f ys hy]

open GetBlobParameters (blobScheduleCount blobEntryEpoch)
open Lantern.Proofs.RISCV64.lantern_get_blob_parameters (pcs loopPCs loopAccesses)

private theorem calleeSame {f : Env} {n : Lantern.Reference.Memory} {c xs ys}
    (hx : Observed e m a c xs) (hy : Observed f n a c ys) (base : buf e = buf f)
    (ep : epoch m a = epoch n a) (sc : SameSchedule m n a.source) : Same e f xs ys := by
  obtain ⟨u,su,xp,xpc,xa⟩ := hx.log
  obtain ⟨v,sv,yp,ypc,ya⟩ := hy.log
  have eq : u64At u (buf e) = u64At v (buf f) := xp.trans (ep.trans yp.symm)
  have cnt := su.count.symm.trans (sc.count.trans sv.count)
  have same (k : Nat) (lt : k < blobScheduleCount u a.source) :
      blobEntryEpoch u a.source k = blobEntryEpoch v a.source k := by
    rw [← su.first k (by rwa [su.count]), ← sv.first k (by rwa [← sc.count,su.count]),
      sc.first k (by rwa [su.count])]
  have loop (k) (le : k ≤ blobScheduleCount u a.source) :
      loopPCs c.callee u (inputs e a) k = loopPCs c.callee v (inputs f a) k ∧
      loopAccesses u (inputs e a) k = loopAccesses v (inputs f a) k := by
    induction k with
    | zero => simp [loopPCs,loopAccesses,inputs,params,base]
    | succ k ih =>
      have arg : inputs e a = inputs f a := by simp [inputs,params,base]
      have test : (blobEntryEpoch u (inputs e a).config k ≤ u64At u (inputs e a).epoch) =
          (blobEntryEpoch v (inputs f a).config k ≤ u64At v (inputs f a).epoch) :=
        congr (congrArg Nat.le (same k le)) eq
      obtain ⟨p,b⟩ := ih (by omega)
      rw [arg] at test p b ⊢
      simp only [loopPCs,loopAccesses,test,p,b,and_self]
  obtain ⟨p,b⟩ := loop _ (Nat.le_refl _)
  refine ⟨?_,?_,quiet (fun z hz => (hx.quiet z hz).1) (fun z hz => (hy.quiet z hz).1)⟩
  · rw [xpc,ypc,pcs,pcs]
    exact congrArg (List.append _) (p.trans (congrArg (loopPCs c.callee v (inputs f a)) cnt))
  · rw [xa,ya,b,cnt,show buf e = buf f from base]

private theorem sameTrace {f : Env} {n : Lantern.Reference.Memory} {c xs ys}
    (he : Entry m a) (hf : a.era = .fulu)
    {g g'} (l : Layout g e a c) (r : Layout g' f a c) (hp : SamePublic e f)
    (hm : ∀ p, readable m a p → m p = n p)
    (h : Result e m a c xs (outcome m a)) (k : Result f n a c ys (outcome n a)) :
    Same e f (trace e a c xs (outcome m a)) (trace f a c ys (outcome n a)) := by
  obtain ⟨ep,sc,way⟩ := sameInputs he hf hm
  have sp := hp.2.2.2.2.2.2.1
  have base : buf e = buf f := by unfold buf;change e.cpu.reg 2#5 = f.cpu.reg 2#5 at sp;rw [sp]
  have hx := h.1
  have hy := k.1
  rw [way] at hx ⊢
  clear h k
  generalize outcome n a = o at hx hy ⊢
  have init : Same e f (beforeTrace e a) (beforeTrace f a) := by
    constructor <;> simp [beforeTrace,startTrace,tick,row,base,hp.1,calls,saveEvents,stackRow]
  have last : Same e f (endTrace e) (endTrace f) := by
    constructor <;> simp [endTrace,returnEvents,tick,row,base,hp.1,calls,restoreEvents,stackRow]
  have step (na : o ≠ .high) (nb : o ≠ .empty) :
      Same e f (tick e 74 [] (some c.callee) :: xs) (tick f 74 [] (some c.callee) :: ys) := by
    have callee := calleeSame (hx na nb) (hy na nb) base ep sc
    have call : Same e f [tick e 74 [] (some c.callee)] [tick f 74 [] (some c.callee)] := by
      constructor <;> simp [tick,row,hp.1,calls,l.name,r.name]
    exact call.append callee
  cases o <;> simp only [trace]
  all_goals repeat' first | exact init | exact last | exact step (by decide) (by decide) | apply Same.append
  all_goals constructor <;> simp [setupTrace,tick,row,base,hp.1,calls]

def controlExecution (z : Instance) (f : Final) (pc : List Address) :=
  ∃ xs, z.execRun z.sail z.cpu f.sail f.cpu xs ∧ pc = xs.map Event.pc

theorem publicTrace : contract.PublicTrace machine := by
  intro z w m n a f g i j he hn ha hb hp hm h k
  change Instance at z w
  change Final at f g
  change SamePublic z.toEnv w.toEnv ∧ z.link = w.link at hp
  obtain ⟨b,l,a1⟩ : ∃ b, Layout b z.toEnv a z.link ∧ Valid z.toEnv m a := ha
  obtain ⟨d,r,a2⟩ : ∃ d, Layout d w.toEnv a w.link ∧ Valid w.toEnv n a := hb
  rw [← hp.2] at r
  obtain ⟨xs,u⟩ := execution l a1 he.2 he.1
  obtain ⟨ys,v⟩ := execution r a2 hn.2 hn.1
  have same := sameTrace he.2 he.1 l r hp.1 (fun p h => hm p h (fun q => q)) u v
  obtain ⟨_,wu,_⟩ := u.2
  obtain ⟨_,wv,_⟩ := v.2
  generalize trace z.toEnv a z.link xs (outcome m a) = ev at wu same
  generalize trace w.toEnv a z.link ys (outcome n a) = ev' at wv same
  obtain ⟨xx,wx,rfl⟩ := h
  obtain ⟨yy,wy,rfl⟩ := k
  rw [l.run] at wx
  rw [r.run] at wy
  rw [(unique wx wu).2.2,(unique wy wv).2.2]

  have hd (b : Bool) :
      dataBytes z.toEnv b ev = dataBytes w.toEnv b ev' := by
    have p := hp.1
    simp only [dataBytes,same.bytes,stack,image,p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.2.2.1]
  exact ⟨hd false,hd true,same.called,rfl,by simpa [project] using congrArg List.length same.pcs⟩

theorem controlTrace : VerifyDataColumnSidecar.ControlTrace contract machine controlExecution := by
  intro z w m n a f g i j he hn ha hb hp hm h k
  change Instance at z w
  change Final at f g
  change SamePublic z.toEnv w.toEnv ∧ z.link = w.link at hp
  obtain ⟨b,l,a1⟩ : ∃ b, Layout b z.toEnv a z.link ∧ Valid z.toEnv m a := ha
  obtain ⟨d,r,a2⟩ : ∃ d, Layout d w.toEnv a w.link ∧ Valid w.toEnv n a := hb
  rw [← hp.2] at r
  obtain ⟨xs,u⟩ := execution l a1 he.2 he.1
  obtain ⟨ys,v⟩ := execution r a2 hn.2 hn.1
  have same := sameTrace he.2 he.1 l r hp.1 (fun p h => hm p h (fun q => q)) u v
  obtain ⟨_,wu,_⟩ := u.2
  obtain ⟨_,wv,_⟩ := v.2
  generalize trace z.toEnv a z.link xs (outcome m a) = ev at wu same
  generalize trace w.toEnv a z.link ys (outcome n a) = ev' at wv same
  obtain ⟨xx,wx,rfl⟩ := h
  obtain ⟨yy,wy,rfl⟩ := k
  rw [l.run] at wx
  rw [r.run] at wy
  rw [(unique wx wu).2.2,(unique wy wv).2.2]
  exact same.pcs

end Lantern.Proofs.RISCV64.SidecarFulu
