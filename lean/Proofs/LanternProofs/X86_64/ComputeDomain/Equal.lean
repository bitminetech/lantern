import LanternProofs.X86_64.ComputeDomain.Safety

namespace Lantern.X86_64.ComputeDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

private theorem closes_append_of_closed {tr1 tr2 : List (Val × Instr)} :
    ∀ {d1 d2 : Nat},
      closes d1 tr1 = true →
      closes d2 tr2 = true →
      closes (d1 + d2 + 1) (tr1 ++ tr2) = true := by
  induction tr1 with
  | nil =>
    intro d1 d2 h1 _
    simp [closes] at h1
  | cons p rest ih =>
    intro d1 d2 h1 h2
    rcases p with ⟨pc, ins⟩
    by_cases hret : isReturn ins = true
    · cases d1 with
      | zero =>
        simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at h1
        subst h1
        simpa [closes, hret] using h2
      | succ d1' =>
        simp only [closes, hret, ↓reduceIte] at h1
        simp only [List.cons_append, closes, hret, ↓reduceIte]
        simpa [Nat.succ_add, Nat.add_assoc] using ih h1 h2
    · have hretf : isReturn ins = false := Bool.eq_false_iff.mpr hret
      by_cases hcall : isCall ins = true
      · simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall]
        have hsub : (d1 + d2).succ + 1 = (d1 + 1) + d2 + 1 := by omega
        rw [hsub]; exact ih h1 h2
      · have hcallf : isCall ins = false := Bool.eq_false_iff.mpr hcall
        simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf]
        exact ih h1 h2

private theorem closes_call_append {pc : Val} {ins : Instr} {tr1 tr2 : List (Val × Instr)}
    (hcall : isCall ins = true) (hnr : isReturn ins = false)
    (h1 : closes 0 tr1 = true) (h2 : closes 0 tr2 = true) :
    closes 0 ((pc, ins) :: (tr1 ++ tr2)) = true := by
  simp only [closes, hnr, Bool.false_eq_true, ↓reduceIte, hcall]
  simpa using closes_append_of_closed (d1 := 0) (d2 := 0) h1 h2


def trace (e : Env) (a : Args) (l : Log) := front e ++ l ++ post e a

variable {l : Log} {f : Cpu}

theorem Call.compose (h : Call e a s) (ha : admitted e m a)
    (child : Run (tailFetch e) s l t) (c : closes 0 l = true)
    (after : Run e.fetch t (post e a) f) (z : closes 0 (post e a) = true) :
    Run e.fetch e.cpu (trace e a l) f ∧ closes 0 (trace e a l) = true ∧
      obs e.cpu (trace e a l) = obs e.cpu (front e) ++ obs s l ++ obs t (post e a) := by
  have w := liftRun ha.1 child
  refine ⟨(h.run.append w).append after,?_,?_⟩
  · rw [trace,List.append_assoc]
    exact closes_call_append (pc := origin e + addr 27) (ins := i27) (tr1 := l) (tr2 := post e a) rfl rfl c z
  · rw [trace,obs,List.map_append,observe_append,run_foldl_eq (h.run.append w),
      List.map_append,observe_append,run_foldl_eq h.run]

theorem lengthBound (e : Env) (a : Args) (l : Log) :
    (trace e a l).length ≤ 25 + l.length := by
  have f : (front e).length = 8 := rfl
  have b : (post e a).length ≤ 17 := by
    unfold post middle
    split <;> simp [back,body,testLog,restoreLog]
  rw [trace,List.length_append,List.length_append];omega

theorem pack (ha : admitted e m a) (res : result m a (f.regs.get .rax).toNat f.mem.read)
    (frame : Frame e a f)
    (acc : ∀ w q, q ∈ dataBytes e w (obs e.cpu l) → allowed a w q)
    (names : ∀ c ∈ calls e (obs e.cpu l), c ∈ spec.callees)
    (peak : stackUse e (obs e.cpu l) ≤ 592)
    (count : l.length ≤ stepBound m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e f l) := by
  refine ⟨res,fun q hq => Or.inl (acc true q hq),?_,
    fun q nw _ ns => (frame q nw (fun sk => ns (inStack ha sk))).trans (ha.2.1.memory q),
    fun _ _ no => no.elim,fun _ => rfl,names,peak,count,rfl⟩
  exact fun q hq => (show Readable a q ∨ Writable a q from acc false q hq).imp id Or.inl

def Verified (e : Env) (m : Memory) (a : Args) :=
  ∃ f l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e f l) ∧ machine.returned e f


theorem realize (he : Entry m a) (ha : admitted e m a) : Verified e m a := by
  obtain ⟨_,b⟩ := prepare ha
  obtain ⟨s,h⟩ := b.call ha
  obtain ⟨t,l,w,c,g,r⟩ := h.runChild he ha
  obtain ⟨f,u,z,ret,res,fr,ac,ca,st⟩ := completed he ha r
  obtain ⟨path,cl,eq⟩ := h.compose ha w c u z
  refine ⟨f,_,path,cl,pack ha res fr ?_ ?_ ?_ ?_,ret⟩
  · rw [eq]
    exact access he ha h g h.access ac
  · rw [eq,calls_append,calls_append,h.names,ca,List.append_nil,List.singleton_append]
    exact fun j hj => List.mem_cons.mpr ((List.mem_cons.mp hj).imp id (g.calls j))
  · rw [eq]
    exact traceStack ha h g h.shallow st
  · have bound : l.length ≤ ForkDataRoot.stepBound s.mem.read (fork a (dst e)) := g.steps
    exact Nat.le_trans (lengthBound e a l) (Nat.add_le_add (Nat.le_refl 25) bound)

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
    (run₁ : Run e₁.fetch e₁.cpu tr₁ f₁) (close₁ : closes 0 tr₁ = true)
    (run₂ : Run e₂.fetch e₂.cpu tr₂ f₂) (close₂ : closes 0 tr₂ = true) :
    tr₁.map Prod.fst = tr₂.map Prod.fst ∧
    accessList (observe e₁.cpu (tr₁.map Prod.snd)) = accessList (observe e₂.cpu (tr₂.map Prod.snd)) ∧
    calls e₁ (observe e₁.cpu (tr₁.map Prod.snd)) = calls e₂ (observe e₂.cpu (tr₂.map Prod.snd)) := by

  have base : e₁.base = e₂.base := pub.1

  have sp : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp := pub.2.2.2.2.2.1
  obtain ⟨_,p⟩ := prepare adm₁
  obtain ⟨_,p'⟩ := prepare adm₂
  obtain ⟨s,h⟩ := p.call adm₁
  obtain ⟨s',h'⟩ := p'.call adm₂
  obtain ⟨t,l,w,c,_,r⟩ := h.runChild entry₁ adm₁
  obtain ⟨t',l',w',c',_,r'⟩ := h'.runChild entry₂ adm₂
  obtain ⟨f,u,z,_,_,_,ac,ca,_⟩ := completed entry₁ adm₁ r
  obtain ⟨f',u',z',_,_,_,ac',ca',_⟩ := completed entry₂ adm₂ r'
  obtain ⟨path,cl,obs₁⟩ := h.compose adm₁ w c u z
  obtain ⟨path',cl',obs₂⟩ := h'.compose adm₂ w' c' u' z'
  obtain ⟨eq₁,_⟩ := closes_unique run₁ close₁ path cl
  obtain ⟨eq₂,_⟩ := closes_unique run₂ close₂ path' cl'
  have eq : dst e₁ = dst e₂ := by rw [dst,dst,low,low,sp]
  have ent := (h'.prepared adm₂).entry entry₂
  have ad := h'.admissible adm₂
  rw [← eq] at ent ad
  obtain ⟨pcs,acc,callsEq⟩ := ForkDataRoot.publicObservations (sub e₁ s) (sub e₂ s') s.mem.read s'.mem.read
    (fork a (dst e₁)) t t' l l' ((h.prepared adm₁).entry entry₁) ent
    (h.admissible adm₁) ad (h.samePublic h' pub) w c w' c'
  rw [eq₁,eq₂]
  refine ⟨?_,?_,?_⟩
  · have fr : front e₁ = front e₂ := by simp only [front,moves,setup,entry,origin,base]
    have bk : post e₁ a = post e₂ a := by simp only [post,middle,body,back,testLog,restoreLog,entry,origin,base]
    simp only [trace,List.map_append,fr,bk,pcs]
  · change accessList (obs e₁.cpu _) = accessList (obs e₂.cpu _)
    have ap (x y : List (Cpu × Instr)) : accessList (x++y) = accessList x ++ accessList y :=
      List.flatMap_append
    have same : accessList (obs s l) = accessList (obs s' l') := acc
    rw [obs₁,obs₂,ap,ap,ap,ap,h.access,h'.access,ac,ac',same]
    simp only [frontAcc,savedAcc,postAcc,retAcc,middleAcc,bodyAcc,restoreAcc,dst,low,sp]
  · change calls e₁ (obs e₁.cpu _) = calls e₂ (obs e₂.cpu _)
    rw [obs₁,obs₂,calls_append,calls_append,calls_append,calls_append,h.names,h'.names,ca,ca']
    exact congrArg (fun names => ["lantern_compute_fork_data_root"] ++ names ++ []) callsEq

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

end Lantern.X86_64.ComputeDomain
