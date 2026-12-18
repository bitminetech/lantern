import LanternProofs.X86_64.ForkDataRoot.Safety

namespace Lantern.X86_64.ForkDataRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ForkDataRoot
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

theorem good (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity) :
    Verified e m a := by
  obtain ⟨t,path,h⟩ := prepare he ha space
  have pre := h.jump ha path
  obtain ⟨f,l,w,c,g,ret⟩ := h.tail he ha space
  have bound : (fullLog e).length ≤ 23 := by simp [fullLog,prepLog,testLog]
  generalize fullLog e = front at bound pre
  refine ⟨f,front++l,pre.run.append (liftRun ha.1 w),pre.close c,
    ⟨tailResult space h.payload g.result,?_,?_,?_,fun _ _ no => no.elim,fun _ => rfl,?_,?_,?_,rfl⟩,ret⟩
  · intro q hq
    change q ∈ dataBytes e true (obs e.cpu (front++l)) at hq
    rw [pre.observed,dataBytes_append,h.data true (obs (target e t) l),List.mem_append] at hq
    rcases hq with x | y
    · exact Or.inl (safe he space pre.accesses true q x)
    · exact Or.inl (tailWrite (b := t.mem.read) space q ((g.writes q y).resolve_right id))
  · intro q hq
    change q ∈ dataBytes e false (obs e.cpu (front++l)) at hq
    rw [pre.observed,dataBytes_append,h.data false (obs (target e t) l),List.mem_append] at hq
    rcases hq with x | y
    · exact Or.inl (safe he space pre.accesses false q x)
    · rcases g.reads q y with hr | hw | no
      · exact Or.inl (tailRead (b := t.mem.read) space q hr)
      · exact Or.inr (Or.inl (tailWrite (b := t.mem.read) space q hw))
      · exact no.elim
  · intro q nw _ ns
    have nr := g.unchanged q (fun w => nw (tailWrite (b := t.mem.read) space q w))
      (fun no => no.elim) (mt (h.stackEq q).mp ns)
    refine nr.trans (h.payload.outside _ (fun hw => nw ?_))
    exact Mutable.wr (a := a) (p := a.work+32) (n := 72) (by unfold Mutable;omega) space q hw
  · intro x hx
    change x ∈ calls e (obs e.cpu (front++l)) at hx
    rw [pre.observed,calls_append,pre.silent,List.nil_append] at hx
    exact List.mem_cons_of_mem _ (g.calls x hx)
  · change stackUse e (obs e.cpu (front++l)) ≤ 528
    rw [pre.observed]
    apply heightAppend _ _ _ pre.height
    have hg : stackUse (sub e t) (obs (target e t) l) ≤ 528 := g.stack
    simpa only [stackUse,sub,tailEnv,target,h.ready.sp] using hg
  · change (front++l).length ≤ 23 + lantern_sr_hash.stepBound m (pair a)
    rw [List.length_append]
    exact Nat.add_le_add bound g.steps

theorem short (he : Entry m a) (ha : admitted e m a) (no : ¬required ≤ a.capacity) :
    Verified e m a := by
  obtain ⟨f,w,c,ret,val,mem,acc,silent,sp⟩ := shortRun he ha no
  obtain ⟨nw,rd⟩ := shortAccess he ha acc
  have bound : (shortLog e).length ≤ 23 := by simp [shortLog,testLog]
  generalize shortLog e = l at w c nw rd silent sp bound
  refine ⟨f,l,w,c,⟨?_,?_,fun q hq => Or.inl (rd q hq),fun p _ _ _ => congrFun mem p,
    fun _ _ h => h.elim,fun _ => rfl,?_,sp,Nat.le_trans bound (Nat.le_add_right _ _),rfl⟩,ret⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    rw [result,ite_eq_right no,val]
    exact ⟨rfl,mem⟩
  · intro q hq
    exact (List.not_mem_nil (nw ▸ (show q ∈ dataBytes e true (obs e.cpu l) from hq))).elim
  · intro x hx
    exact (List.not_mem_nil (silent ▸ (show x ∈ calls e (obs e.cpu l) from hx))).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨f,l,w,c,g,r⟩ := Classical.byCases (good he ha) (short he ha)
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
    (run₁ : Run e₁.fetch e₁.cpu tr₁ f₁) (close₁ : closes 0 tr₁ = true)
    (run₂ : Run e₂.fetch e₂.cpu tr₂ f₂) (close₂ : closes 0 tr₂ = true) :
    tr₁.map Prod.fst = tr₂.map Prod.fst ∧
    accessList (observe e₁.cpu (tr₁.map Prod.snd)) = accessList (observe e₂.cpu (tr₂.map Prod.snd)) ∧
    calls e₁ (observe e₁.cpu (tr₁.map Prod.snd)) = calls e₂ (observe e₂.cpu (tr₂.map Prod.snd)) := by

  have base : e₁.base = e₂.base := pub.1
  by_cases space : required ≤ a.capacity
  · obtain ⟨t,path,h⟩ := prepare entry₁ adm₁ space
    obtain ⟨u,path',h'⟩ := prepare entry₂ adm₂ space
    have p := h.jump adm₁ path
    have q := h'.jump adm₂ path'
    obtain ⟨f,l,w,c,_⟩ := h.tail entry₁ adm₁ space
    obtain ⟨f',l',w',c',_⟩ := h'.tail entry₂ adm₂ space
    obtain ⟨eq₁,_⟩ := closes_unique run₁ close₁ (p.run.append (liftRun adm₁.1 w)) (p.close c)
    obtain ⟨eq₂,_⟩ := closes_unique run₂ close₂ (q.run.append (liftRun adm₂.1 w')) (q.close c')
    obtain ⟨pc,ac,ca⟩ := Lantern.Proofs.X86_64.lantern_sha256_at.publicObservations
      (sub e₁ t) (sub e₂ u) t.mem.read u.mem.read (pair a) f f' l l'
      (tailEntry entry₁ space h.payload).1 (tailEntry entry₂ space h'.payload).1
      (h.admissible entry₁ adm₁ space).2 (h'.admissible entry₂ adm₂ space).2
      (h.samePublic h' pub) w c w' c'
    have log : fullLog e₁ = fullLog e₂ := by simp only [fullLog,prepLog,testLog,entry,origin,base]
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
  · obtain ⟨f,w,c,_,_,_,ac,ca,_⟩ := shortRun entry₁ adm₁ space
    obtain ⟨f',w',c',_,_,_,ac',ca',_⟩ := shortRun entry₂ adm₂ space
    obtain ⟨eq₁,_⟩ := closes_unique run₁ close₁ w c
    obtain ⟨eq₂,_⟩ := closes_unique run₂ close₂ w' c'
    have log : shortLog e₁ = shortLog e₂ := by simp only [shortLog,testLog,entry,origin,base]
    rw [eq₁,eq₂]
    rw [show e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp from pub.2.2.2.2.2.1] at ac
    exact ⟨congrArg (List.map Prod.fst) log,ac.trans ac'.symm,ca.trans ca'.symm⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ entry₁ entry₂ adm₁ adm₂ pub _ hex₁ hex₂
  rcases hex₁ with ⟨tr₁, run₁, close₁, proj₁⟩
  rcases hex₂ with ⟨tr₂, run₂, close₂, proj₂⟩
  obtain ⟨pc, acc, call⟩ :=
    publicObservations e₁ e₂ m₁ m₂ a f₁ f₂ tr₁ tr₂ entry₁ entry₂ adm₁ adm₂ pub run₁ close₁ run₂ close₂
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

end Lantern.X86_64.ForkDataRoot
