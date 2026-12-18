import LanternProofs.X86_64.GetDomain.Safety

namespace Lantern.X86_64.GetDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def Verified (e : Env) (m : Memory) (a : Args) :=
  ∃ f l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e f l) ∧ machine.returned e f

theorem realize (he : Entry m a) (ha : admitted e m a) :
    Verified e m a := by
  obtain ⟨t,h,path⟩ := prepare he ha
  have pre := h.jump ha path
  obtain ⟨f,l,w,c,g,ret⟩ := h.tail he ha
  have bound : (fullLog e).length ≤ 10 := by simp [fullLog,prepLog,entry]
  generalize fullLog e = front at bound pre
  refine ⟨f,front++l,pre.run.append (liftRun ha.1 w),pre.close c,
    ⟨fromChild g.result,?_,?_,?_,fun _ _ no => no.elim,fun _ => rfl,?_,?_,?_,rfl⟩,ret⟩
  · intro q hq
    change q ∈ dataBytes e true (obs e.cpu (front++l)) at hq
    rw [pre.observed,dataBytes_append,h.data ha true (obs (target e t) l),List.mem_append] at hq
    rcases hq with x | y
    · exact Or.inl (safe he pre.accesses true q x)
    · exact g.writes q y
  · intro q hq
    change q ∈ dataBytes e false (obs e.cpu (front++l)) at hq
    rw [pre.observed,dataBytes_append,h.data ha false (obs (target e t) l),List.mem_append] at hq
    rcases hq with x | y
    · exact Or.inl (safe he pre.accesses false q x)
    · exact (g.reads q y).imp he.readChild id
  · intro q nw ns sk
    exact g.unchanged q nw ns (mt (h.stackEq ha q).mp sk)
  · intro x hx
    change x ∈ calls e (obs e.cpu (front++l)) at hx
    rw [pre.observed,calls_append,pre.silent,List.nil_append] at hx
    exact List.mem_cons_of_mem _ (g.calls x hx)
  · change stackUse e (obs e.cpu (front++l)) ≤ 592
    rw [pre.observed]
    apply heightAppend _ _ _ pre.height
    have hg : stackUse (nested e t) (obs (target e t) l) ≤ 592 := g.stack
    simpa only [stackUse,nested,sub,target,h.ready.sp] using hg
  · change (front++l).length ≤ 10 + ComputeDomain.stepBound m (child m a)
    rw [List.length_append]
    exact Nat.add_le_add bound g.steps

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨f,l,w,c,g,r⟩ := realize he ha
  refine ⟨⟨f,_,l,w,c,rfl⟩,?_⟩
  intro f' run ex
  obtain ⟨l',w',c',rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique w c w' c'
  exact ⟨g,r⟩

theorem publicObservations (e₁ e₂ : Env) (m₁ m₂ : Reference.Memory) (a : Args)
    (f₁ f₂ : Cpu) (tr₁ tr₂ : List (Val × Instr))
    (entry₁ : spec.entry m₁ a) (entry₂ : spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (inputs : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (run₁ : Run e₁.fetch e₁.cpu tr₁ f₁) (close₁ : closes 0 tr₁ = true)
    (run₂ : Run e₂.fetch e₂.cpu tr₂ f₂) (close₂ : closes 0 tr₂ = true) :
    tr₁.map Prod.fst = tr₂.map Prod.fst ∧
    accessList (observe e₁.cpu (tr₁.map Prod.snd)) = accessList (observe e₂.cpu (tr₂.map Prod.snd)) ∧
    calls e₁ (observe e₁.cpu (tr₁.map Prod.snd)) = calls e₂ (observe e₂.cpu (tr₂.map Prod.snd)) := by

  have base : e₁.base = e₂.base := pub.1

  obtain ⟨t,h,path⟩ := prepare entry₁ adm₁
  obtain ⟨u,h',path'⟩ := prepare entry₂ adm₂
  have p := h.jump adm₁ path
  have q := h'.jump adm₂ path'
  obtain ⟨f,l,w,c,_⟩ := h.tail entry₁ adm₁
  obtain ⟨f',l',w',c',_⟩ := h'.tail entry₂ adm₂
  obtain ⟨eq₁,_⟩ := closes_unique run₁ close₁ (p.run.append (liftRun adm₁.1 w)) (p.close c)
  obtain ⟨eq₂,_⟩ := closes_unique run₂ close₂ (q.run.append (liftRun adm₂.1 w')) (q.close c')
  have he₁ : Entry m₁ a := entry₁
  have he₂ : Entry m₂ a := entry₂
  have eq := publicChild he₁ inputs
  have sel := congrArg ComputeDomain.Args.version eq
  simp only [child] at sel
  have ent := he₂.childEntry
  have ad := h'.admissible he₂ adm₂
  rw [← eq] at ent ad
  obtain ⟨pc,ac,ca⟩ := ComputeDomain.publicObservations
    (nested e₁ t) (nested e₂ u) m₁ m₂ (child m₁ a) f f' l l'
    he₁.childEntry ent (h.admissible he₁ adm₁) ad
    (h.samePublic h' pub sel) w c w' c'
  have log : fullLog e₁ = fullLog e₂ := by simp only [fullLog,prepLog,entry,origin,base]
  rw [eq₁,eq₂]
  refine ⟨by rw [List.map_append,List.map_append,log,pc],?_,?_⟩
  · change accessList (obs e₁.cpu _) = accessList (obs e₂.cpu _)
    rw [p.observed,q.observed]
    have ap (x y : List (Cpu × Instr)) : accessList (x++y) = accessList x ++ accessList y :=
      List.flatMap_append
    rw [ap,ap,p.accesses,q.accesses]
    exact congrArg (fullAcc a ++ ·) ac
  · change calls e₁ (obs e₁.cpu _) = calls e₂ (obs e₂.cpu _)
    rw [p.observed,q.observed,calls_append,calls_append,p.silent,q.silent,List.nil_append,List.nil_append]
    exact ca

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ entry₁ entry₂ adm₁ adm₂ pub inputs hex₁ hex₂
  rcases hex₁ with ⟨tr₁, run₁, close₁, proj₁⟩
  rcases hex₂ with ⟨tr₂, run₂, close₂, proj₂⟩
  obtain ⟨pc, acc, call⟩ :=
    publicObservations e₁ e₂ m₁ m₂ a f₁ f₂ tr₁ tr₂ entry₁ entry₂ adm₁ adm₂ pub inputs run₁ close₁ run₂ close₂
  rcases pub with ⟨base, text, _, bound, _, rsp, _, _⟩
  have hst (p : Val) : stack e₁ p ↔ stack e₂ p := by simp only [stack, stackLow, rsp, bound]
  have hcd (p : Val) : Lantern.Proofs.X86_64.Contract.code e₁ p ↔ Lantern.Proofs.X86_64.Contract.code e₂ p := by simp only [Lantern.Proofs.X86_64.Contract.code, base, text]
  have filtered (write : Bool) :
      dataBytes e₁ write (observe e₁.cpu (tr₁.map Prod.snd)) =
        dataBytes e₂ write (observe e₂.cpu (tr₂.map Prod.snd)) := by
    unfold dataBytes
    rw [acc]
    refine congrArg (fun f => List.filter f _) (funext fun p => ?_)
    by_cases hs : stack e₁ p <;> by_cases hc : Lantern.Proofs.X86_64.Contract.code e₁ p
    · simp [hs, hc, (hst p).mp hs, (hcd p).mp hc]
    · simp [hs, hc, (hst p).mp hs, mt (hcd p).mpr hc]
    · simp [hs, hc, mt (hst p).mpr hs, (hcd p).mp hc]
    · simp [hs, hc, mt (hst p).mpr hs, mt (hcd p).mpr hc]
  rw [proj₁, proj₂]
  refine ⟨filtered false, filtered true, call, rfl, ?_⟩
  simpa [project] using congrArg List.length pc

end Lantern.X86_64.GetDomain
