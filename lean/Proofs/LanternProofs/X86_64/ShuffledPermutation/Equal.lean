import LanternProofs.X86_64.ShuffledPermutation.Realize

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


theorem expectedSame {e' : Env} (pub : SamePublic e e') (v : Seed) (n : Nat) :
    expected e a v n = expected e' a v n := by
  have base := pub.1
  have rsp := pub.2.2.2.2.2.1
  have sha : shaAddress e = shaAddress e' := congrArg₂ (fun b t => b + addr (t - 1200)) base pub.2.1
  have originEq : origin e = origin e' := by rw [origin,origin,base]
  have lo : low e = low e' := congrArg (fun r : Val => r.toNat - 176) rsp

  have bucket (k : Nat) : bucketHistory e a k = bucketHistory e' a k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [bucketHistory,bucketHistory,ih]
      simp only [bucketTrace,checkTrace,checkLog,checkAcc,packLog,moves37,movesAcc,incLog,incAcc,
        hashTrace,front,frontAcc,entry,originEq,sha,base,buf,lo]
  have swap (j k : Nat) : swapTrace e a v n j k = swapTrace e' a v n j k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [swapTrace,swapTrace,ih]
      simp only [stepLog,flipLog,byteLog,writeLog,entry,originEq]
  have passEq (j : Nat) : pass e a v n j = pass e' a v n j := by
    simp only [pass,pivotTrace,hashTrace,frontAcc,front,movesAcc,moves33,divLog,divAcc,resetLog,
      bucket,checkTrace,checkAcc,checkLog,swap,nextLog,testLog,entry,buf,originEq,lo,sha,base]
  have hist (j : Nat) : history e a v n j = history e' a v n j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [history,history,ih,passEq]
  simp only [expected,hist,startTrace,guard2,guard1,prefixLog,prefixAcc,setup,savedAcc,countLog,
    checkWorkLog,checkOutLog,headLog,prepLog,identityLog,initLog,seedLog,seedAcc,
    testLog,exitOk,exitBad,exitShort,returnOk,returnBad,returnShort,restoreLogOk,restoreLogBad,
    restoreLogShort,retAcc,restoreAcc,entry,originEq,lo,rsp]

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
  have same {b n : Nat} (work : Apart a.work a.workBytes b n) (out : Apart a.out a.outBytes b n)
      (rd : ∀ q, Within b n q → Readable a q) (q) (h : Within b n q) : m₁ q = m₂ q := by
    apply inputs q (rd q h)
    change ¬((Within a.work a.workBytes q ∧ _) ∨ (Within a.out a.outBytes q ∧ _))
    unfold Within Apart at *
    omega
  have cnt : total m₁ a = total m₂ a := wordEq entry₁.countFit (same entry₁.workCount entry₁.outCount (fun _ h => .inl h))
  have seed : seedAt m₁ a.seed = seedAt m₂ a.seed := by
    apply rootExt
    intro k hk
    exact congrArg UInt8.ofBitVec (same entry₁.workSeed entry₁.outSeed (fun _ h => .inr (.inl h)) _ (inside entry₁.seedFit hk))
  rw [eq₁,eq₂]
  change l.map Prod.fst = l'.map Prod.fst ∧ accessList (obs e₁.cpu l) = accessList (obs e₂.cpu l') ∧
    calls e₁ (obs e₁.cpu l) = calls e₂ (obs e₂.cpu l')
  rw [d.pc,d'.pc,d.access,d'.access,d.names,d'.names,expectedSame pub,cnt,seed]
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

end Lantern.X86_64.ShuffledPermutation
