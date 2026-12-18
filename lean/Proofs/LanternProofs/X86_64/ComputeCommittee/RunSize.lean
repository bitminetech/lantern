import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Exit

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




def afterSize (e : Env) (m : Reference.Memory) (a : Args) :=
  (localTrace (sizeLog e) [rd a.out 8]).cat (if 24+8*width m a ≤ a.outBytes then (((localTrace (headLog e) (headAcc a)).cat (history e a (seedAt m a.seed) (len m a) (start m a) (width m a))).cat (localTrace (testLog e) [])).cat (exit0 e) else exit1 e)
def afterRange (e : Env) (m : Reference.Memory) (a : Args) :=
  (localTrace [entry e 100 i100,entry e 103 i103] []).cat (if len m a < stop m a then exit5 e else afterSize e m a)
def afterDivide (e : Env) (m : Reference.Memory) (a : Args) :=
  ((localTrace [entry e 72 i72,entry e 75 i75,entry e 78 i78,entry e 81 i81,entry e 84 i84,entry e 87 i87,entry e 89 i89,entry e 92 i92] []).cat (localTrace [entry e 95 i95,entry e 98 i98] [])).cat (if start m a = stop m a then afterSize e m a else afterRange e m a)
def afterIndex (e : Env) (m : Reference.Memory) (a : Args) :=
  (localTrace [entry e 60 i60,entry e 63 i63,entry e 66 i66] []).cat (if product m a < 2^64 then afterDivide e m a else exit4 e)
def afterCount (e : Env) (m : Reference.Memory) (a : Args) :=
  (localTrace [entry e 47 i47,entry e 50 i50,entry e 54 i54] []).cat (if next m a < 2^64 then afterIndex e m a else exit4 e)
def expected (e : Env) (m : Reference.Memory) (a : Args) :=
  ((localTrace (prefixLog e) (prefixAcc e a)).cat (localTrace [entry e 38 i38,entry e 41 i41] [])).cat (if u64At m a.count = 0 then exit5 e else afterCount e m a)

theorem runSize (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 105) (valid : Valid m a)
    (st : s.regs.get .r12 = addr (start m a)) (en : s.regs.get .r13 = addr (stop m a)) :
    ∃ f log, Done e m a s f log (afterSize e m a) (24+iterationBound a*width m a) := by
  obtain ⟨_,b,w,first,last,sz⟩ := space he ha h valid st en

  have pre := w.flow a (by
    intro z hz;obtain rfl := List.mem_singleton.mp hz
    exact readPerm (by have := he.outFit;have := he.outHeader;unfold Fits at *;omega)
      (fun _ h => .inr (.inr (.inr (.inr (.inr (by have := he.outHeader;unfold Within at *;omega))))))) 5 le_rfl
  unfold afterSize
  by_cases cap : 24+8*width m a ≤ a.outBytes
  · rw [ite_eq_left cap] at b
    simp only [ite_eq_left cap]
    have l : Layout m a := ⟨he,valid,cap⟩
    obtain ⟨_,p,head⟩ := writeHeaders l ha b first last sz

    have hd := head.flow a (by
      intro z hz
      have := he.outHeader
      simp only [headAcc,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact writePerm (l.outFit (by omega)) (fun _ => l.outRange (by omega))
      · exact writePerm (l.outFit (by omega)) (fun _ => l.outRange (by omega))) 3 le_rfl
    obtain ⟨_,_,q,loop⟩ := repeatLoop l ha p le_rfl
    obtain ⟨_,r,test⟩ := checkLoop l ha le_rfl q
    simp only [ite_eq_right (not_not.mpr rfl)] at r
    obtain ⟨_,_,tail⟩ := close0 l ha r
    exact ⟨_,_,(pre.finish ((((hd.join loop).join (test.empty a 2 le_rfl)).finish tail))).relax (by omega)⟩
  · rw [ite_eq_right cap] at b
    simp only [ite_eq_right cap]
    obtain ⟨_,_,tail⟩ := close1 he ha b (.inr ⟨valid,cap,rfl⟩)
    exact ⟨_,_,(pre.finish tail).relax (by omega)⟩

end Lantern.X86_64.ComputeCommittee
