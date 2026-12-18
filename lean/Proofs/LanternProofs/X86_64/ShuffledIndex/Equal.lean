import LanternProofs.X86_64.ShuffledIndex.Realize

namespace Lantern.X86_64.ShuffledIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


theorem expectedSame {e' : Env} (pub : e.base = e'.base ∧ e.textSize = e'.textSize ∧ e.cpu.regs.get .rsp = e'.cpu.regs.get .rsp) (v : Seed) (n x : Nat) :
    expected e a v n x = expected e' a v n x := by
  have base := pub.1
  have rsp := pub.2.2
  have sha : shaAddress e = shaAddress e' := congrArg₂ (fun b t => b + addr (t - 1200)) base pub.2.1
  have originEq : origin e = origin e' := by rw [origin,origin,base]
  have lo : low e = low e' := congrArg (fun r : Val => r.toNat - 176) rsp
  have passEq (p : Nat) : pass e a p = pass e' a p := by
    simp only [pass,hashTrace,frontAcc,front,movesAcc,moves33,moves37,divLog,divAcc,flipLog,
      packLog,byteLog,byteAcc,nextLog,testLog,entry,buf,originEq,lo,sha,base]
  have hist (j : Nat) : history e a v n x j = history e' a v n x j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [history,history,ih,passEq]
  simp only [expected,hist,prefixLog,prefixAcc,setup,savedAcc,limitLog,seedLog,seedAcc,successTrace,
    testLog,publishLog,rejectTrace,returnOk,returnBad,restoreLogOk,restoreLogBad,retAcc,restoreAcc,
    entry,originEq,lo,rsp]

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
  have same {b n : Nat} (apart : Apart a.work a.capacity b n)
      (rd : ∀ q, Within b n q → Readable a q) (q) (h : Within b n q) : m₁ q = m₂ q := by
    apply inputs q (rd q h)
    intro sec
    have := sec.1
    unfold Within Apart at *
    omega
  have ix : start m₁ a = start m₂ a := wordEq entry₁.indexFit (same entry₁.workIndex (fun _ h => .inl h))
  have cnt : total m₁ a = total m₂ a :=
    wordEq entry₁.countFit (same entry₁.workCount (fun _ h => .inr (.inl h)))
  have seed : seedAt m₁ a.seed = seedAt m₂ a.seed :=
    preserveSeed entry₁.seedFit (same entry₁.workSeed (fun _ h => .inr (.inr (.inl h))))
  rw [eq₁,eq₂]
  change l.map Prod.fst = l'.map Prod.fst ∧ accessList (obs e₁.cpu l) = accessList (obs e₂.cpu l') ∧
    calls e₁ (obs e₁.cpu l) = calls e₂ (obs e₂.cpu l')
  rw [d.pc,d'.pc,d.access,d'.access,d.names,d'.names,expectedSame ⟨pub.1,pub.2.1,pub.2.2.2.2.2.1⟩,ix,cnt,seed]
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

end Lantern.X86_64.ShuffledIndex
