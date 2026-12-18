import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Run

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



theorem pack (ha : admitted e m a) (res : result m a (f.regs.get .rax).toNat f.mem.read)
    (frame : Frame e a f)
    (acc : ∀ w q, q ∈ dataBytes e w (obs e.cpu l) → allowed a w q)
    (names : ∀ c ∈ calls e (obs e.cpu l), c ∈ spec.callees)
    (peak : stackUse e (obs e.cpu l) ≤ 960)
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
  obtain ⟨f,l,d⟩ := execute he ha
  exact ⟨_,_,d.run,d.close,pack ha d.value d.frame d.good.access d.good.names
    (stackUse_le_of_all e _ 960 d.good.low) d.size,d.returned⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨f,l,w,c,g,r⟩ := realize he ha
  refine ⟨⟨f,_,l,w,c,rfl⟩,?_⟩
  intro f' run ex
  obtain ⟨l',w',c',rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique w c w' c'
  exact ⟨g,r⟩



end Lantern.X86_64.ComputeCommittee
