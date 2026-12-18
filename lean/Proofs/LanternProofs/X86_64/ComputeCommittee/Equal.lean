import LanternProofs.ComputeCommitteePublic
import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Realize

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




theorem expectedSame {e' : Env} {m' : Memory} (pub : SamePublic e e') (d : Public a m m') :
    expected e m a = expected e' m' a := by
  have base := pub.1
  have rsp := pub.2.2.2.2.2.1
  have originEq : origin e = origin e' := by rw [origin,origin,base]
  have lo : low e = low e' := congrArg (fun r : Val => r.toNat - 128) rsp
  have argsEq : child e a = child e' a := by simp only [child,buf,lo]
  have subEq : (shuffleEnv e a).cpu.regs.get .rsp = (shuffleEnv e' a).cpu.regs.get .rsp := by
    rw [shuffleSP,shuffleSP,lo]
  have childEq (v : Seed) (n x : Nat) : childTrace e a v n x = childTrace e' a v n x := by
    have h := ShuffledIndex.expectedSame (a := child e' a) (e := shuffleEnv e a) (e' := shuffleEnv e' a)
      ⟨base,pub.2.1,subEq⟩ v n x
    simp only [childTrace,argsEq,h,front,entry,originEq,frontAcc,lo]
  have hist (v : Seed) (n x j : Nat) : history e a v n x j = history e' a v n x j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [history,history,ih]
      simp only [pass,childEq,testLog,setupLog,setupAcc,checkedLog,loadLog,loadAcc,writeLog,buf,lo,entry,originEq]
  simp only [expected,afterCount,afterIndex,afterDivide,afterRange,afterSize,d.ix,d.count,d.seed,d.size,
    d.first,d.last,d.span,d.nextEq,d.mulEq,hist,prefixLog,setup,prefixAcc,savedAcc,buf,exit0,exit1,exit4,exit5,
    sizeLog,headLog,testLog,recover,restoreLog,retAcc,restoreAcc,entry,originEq,lo,rsp]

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


  obtain ⟨f,l,d⟩ := execute entry₁ adm₁
  obtain ⟨f',l',d'⟩ := execute entry₂ adm₂
  obtain ⟨eq₁,_⟩ := closes_unique run₁ close₁ d.run d.close
  obtain ⟨eq₂,_⟩ := closes_unique run₂ close₂ d'.run d'.close
  have dpub := publicData entry₁ inputs
  rw [eq₁,eq₂]
  change l.map Prod.fst = l'.map Prod.fst ∧ accessList (obs e₁.cpu l) = accessList (obs e₂.cpu l') ∧
    calls e₁ (obs e₁.cpu l) = calls e₂ (obs e₂.cpu l')

  rw [d.pc,d'.pc,d.access,d'.access,d.names,d'.names,expectedSame pub dpub]
  exact ⟨rfl,rfl,rfl⟩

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


end Lantern.X86_64.ComputeCommittee
