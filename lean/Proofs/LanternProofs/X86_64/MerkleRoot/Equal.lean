import LanternProofs.X86_64.MerkleRoot.History

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

variable {l : Log} {f : Cpu}
theorem pack (ha : admitted e m a) (res : result m a (f.regs.get .rax).toNat f.mem.read)
    (frame : Frame e a f)
    (acc : ∀ w q, q ∈ dataBytes e w (obs e.cpu l) → allowed a w q)
    (names : ∀ c ∈ calls e (obs e.cpu l), c ∈ spec.callees)
    (peak : stackUse e (obs e.cpu l) ≤ 784)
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
  obtain ⟨s,h,pre⟩ := before he ha
  obtain ⟨f,l,w,c,hist,good,ret,frame,z,out⟩ := runLoop he ha h
  have res : result m a (f.regs.get .rax).toNat f.mem.read := by
    refine ⟨?_,?_⟩
    · rw [z];rfl
    · rw [calculate_eq he,out,digest,Args.z,Nat.sub_self,Nat.add_zero];rfl
  have full : Good e a (obs e.cpu (prefixLog e ++ l)) := by
    rw [pre.observed];exact (pre.good (prefixSafe ha he)).join good
  have total : (prefixLog e ++ l).length ≤ stepBound m a := by
    rw [List.length_append,show (prefixLog e).length = 17 by rfl]
    have := hist.length
    unfold stepBound
    omega
  exact ⟨_,_,pre.run.append w,pre.close c,pack ha res frame full.access full.names
    (stackUse_le_of_all e _ 784 full.low) total,ret⟩

theorem History.same {e' : Env} {m' : Memory} {idx cur : Nat} {l' : Log}
    {xs ys : List DataAccess} {cs cs' : List String}
    (ha : admitted e m a) (ha' : admitted e' m' a) (pub : SamePublic e e')
    (h : History e a p idx n cur l xs cs) (h' : History e' a p idx n cur l' ys cs') :
    l.map Prod.fst = l'.map Prod.fst ∧ xs = ys ∧ cs = cs' := by
  have sp : e.cpu.regs.get .rsp = e'.cpu.regs.get .rsp := pub.2.2.2.2.2.1
  have lo : low e = low e' := congrArg (fun x : Val => x.toNat - 256) sp
  have pc : origin e = origin e' := congrArg (· + 624#64) pub.1
  induction h generalizing l' ys cs' with
  | @stop s t b log p idx cur hash =>
    cases h' with
    | @stop s' t' b' log' _ _ _ hash' =>
      obtain ⟨lpc,lacc,lnames⟩ := hash.same ha ha' hash' pub
      refine ⟨?_,?_,by rw [lnames]⟩
      · simp only [passLog,List.map_append,prepareLog,choose,copies,front,moves,outputLog,decision,
          advanceLog,entry,pc,back,restoreLog,lpc]
      · simp only [passAcc,prepareAcc,copyAcc,frontAcc,lo,lacc,outputAcc,retAcc,restoreAcc,sp]
  | @more s t b log p idx n cur tail ds cs hash rest ih =>
    cases h' with
    | @more s' t' b' log' _ _ _ _ tail' ds' cs' hash' rest' =>
      rw [← lo] at rest'
      obtain ⟨pcs,acc,names⟩ := ih rest'
      obtain ⟨lpc,lacc,lnames⟩ := hash.same ha ha' hash' pub
      refine ⟨?_,?_,by rw [lnames,names]⟩
      · rw [passLog,passLog]
        simp only [List.map_append,prepareLog,choose,copies,front,moves,advanceLog,decision,outputLog,entry,pc,pcs,lpc]
      · simp only [passAcc,prepareAcc,copyAcc,frontAcc,outputAcc,lo,acc,lacc]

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
  obtain ⟨s,h,pre⟩ := before entry₁ adm₁
  obtain ⟨s',h',pre'⟩ := before entry₂ adm₂
  obtain ⟨f,l,w,c,hist,_⟩ := runLoop entry₁ adm₁ h
  obtain ⟨f',l',w',c',hist',_⟩ := runLoop entry₂ adm₂ h'
  obtain ⟨eq₁,_⟩ := closes_unique run₁ close₁ (pre.run.append w) (pre.close c)
  obtain ⟨eq₂,_⟩ := closes_unique run₂ close₂ (pre'.run.append w') (pre'.close c')
  obtain ⟨pcs,acc,names⟩ := hist.same adm₁ adm₂ pub hist'
  have plog : prefixLog e₁ = prefixLog e₂ := by unfold prefixLog setup entry origin;rw [base]
  have pac : prefixAcc e₁ a = prefixAcc e₂ a := by unfold prefixAcc savedAcc low;rw [sp]
  change tr₁.map Prod.fst = tr₂.map Prod.fst ∧
    accessList (obs e₁.cpu tr₁) = accessList (obs e₂.cpu tr₂) ∧
    calls e₁ (obs e₁.cpu tr₁) = calls e₂ (obs e₂.cpu tr₂)
  rw [eq₁,eq₂,pre.observed,pre'.observed,accessApp,accessApp,calls_append,calls_append,
    pre.accesses,pre'.accesses,pre.silent,pre'.silent,List.map_append,List.map_append,pcs,acc,names,plog,pac]
  exact ⟨rfl,rfl,rfl⟩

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

end Lantern.X86_64.MerkleRoot
