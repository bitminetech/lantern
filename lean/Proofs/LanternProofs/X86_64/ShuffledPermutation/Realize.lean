import LanternProofs.X86_64.ShuffledPermutation.Done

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


variable {f : Cpu} {l : Log}


def guard1 (e : Env) (a : Args) :=
  ((localTrace (prefixLog e) (prefixAcc e a)).cat (localTrace (countLog e) [wr (low e+8) 8])).cat
    (localTrace (checkWorkLog e) [rd a.work 8])
def guard2 (e : Env) (a : Args) :=
  (guard1 e a).cat (localTrace (checkOutLog e) [rd a.out 8])
def startTrace (e : Env) (a : Args) := (guard2 e a).cat (localTrace (headLog e) (headAcc a))
def expected (e : Env) (a : Args) (seed : Seed) (n : Nat) : Trace :=
  if n ≤ 2^40 then
    if 8+32*buckets n ≤ a.workBytes then
      if 24+8*n ≤ a.outBytes then
        if n ≠ 0 then
          ((((((startTrace e a).cat (localTrace (prepLog e) [])).cat
            (localTrace (identityLog e n) (identityAcc a n))).cat (localTrace (seedLog e) (seedAcc e a))).cat
              (history e a seed n (rounds a.preset))).cat (localTrace (testLog e a) [])).cat (exitOk e)
        else (startTrace e a).cat (exitOk e)
      else (guard2 e a).cat (exitShort e)
    else (guard1 e a).cat (exitShort e)
  else (localTrace (prefixLog e) (prefixAcc e a)).cat (exitBad e)

theorem short (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 428 n)
    (lim : total m a ≤ 2^40) (bad : ¬Enough a (total m a)) :
    ∃ f l, Done e m a s f l (exitShort e) 9 :=
  doneShort ha h.toReady h.saved (failure he (fun q hw => h.original q fun hs =>
    (ha.2.1.stackApart q (inStack ha hs)).2.2 hw) (.inr ⟨rfl,lim,bad⟩))

theorem execute (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Done e m a e.cpu f l
      (expected e a (seedAt m a.seed) (total m a)) (stepBound m a) := by
  obtain ⟨s,hs,path⟩ := before he ha
  have pre := path.flow a (prefixSafe ha he) 15 le_rfl
  unfold expected
  change ∃ f l, Done _ _ _ _ f l _ (110 + 8*total m a + iterationBound (total m a)*rounds a.preset)
  by_cases lim : total m a ≤ 2^40
  case neg =>
    rw [ite_eq_right lim] at hs ⊢
    obtain ⟨_,_,tail⟩ := doneBad ha hs.toReady hs.saved (failure he (fun q hw =>
      hs.original q fun sk => (ha.2.1.stackApart q (inStack ha sk)).2.2 hw) (.inl ⟨rfl,lim⟩))
    exact ⟨_,_,(pre.finish tail).relax (by omega)⟩
  rw [ite_eq_left lim] at hs ⊢
  obtain ⟨_,h1,p1,bc,reg⟩ := countBuckets ha hs lim
  obtain ⟨_,h2,p2,m2⟩ := checkWork he ha h1 lim reg
  have a1 := p1.flow a (by
    intro z hz;obtain rfl := List.mem_singleton.mp hz;exact sk ha true 8 (by decide)) 3 le_rfl
  have a2 := p2.flow a (by
    intro z hz;obtain rfl := List.mem_singleton.mp hz
    exact readPerm (by have := he.workFit;have := he.workHeader;unfold Fits at *;omega)
      (fun _ h => .inr (.inr (.inl h)))) 4 le_rfl
  have first := (pre.join a1).join a2
  by_cases work : 8+32*buckets (total m a) ≤ a.workBytes
  case neg =>
    rw [ite_eq_right work] at h2 ⊢
    obtain ⟨_,_,tail⟩ := short he ha h2 lim (fun z => work z.1)
    exact ⟨_,_,(first.finish tail).relax (by omega)⟩
  rw [ite_eq_left work] at h2 ⊢
  obtain ⟨_,h3,p3,m3⟩ := checkOut he ha h2 lim
  have a3 := p3.flow a (by
    intro z hz;obtain rfl := List.mem_singleton.mp hz
    exact readPerm (by have := he.outFit;have := he.outHeader;unfold Fits at *;omega)
      (fun _ h => .inr (.inr (.inr h)))) 3 le_rfl
  have second := first.join a3
  by_cases size : 24+8*total m a ≤ a.outBytes
  case neg =>
    rw [ite_eq_right size] at h3 ⊢
    obtain ⟨_,_,tail⟩ := short he ha h3 lim (fun z => size z.2)
    exact ⟨_,_,(second.finish tail).relax (by omega)⟩
  rw [ite_eq_left size] at h3 ⊢
  have layout : Layout m a (total m a) := ⟨he,rfl,lim,work,size⟩
  obtain ⟨_,h4,p4,out,ptr⟩ := writeHeaders layout ha h3 (by rw [m3,m2,bc])
  have beginPath := second.join (p4.flow a (headSafe layout) 4 le_rfl)
  by_cases pos : total m a ≠ 0
  case neg =>
    rw [ite_eq_right pos] at h4 ⊢
    obtain ⟨_,_,tail⟩ := doneOk ha h4 out.saved (success layout out.heads (by intro i hi;omega))
    exact ⟨_,_,(beginPath.finish tail).relax (by omega)⟩
  rw [ite_eq_left pos] at h4 ⊢
  obtain ⟨_,h5,p5,base,ix⟩ := prepare ha h4 out ptr
  obtain ⟨_,h6,p6,prepared,_,data⟩ := initLoop layout ha h5 base (by omega) ix (Nat.le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl _)] at h6
  obtain ⟨_,h7,p7,arr⟩ := beginRounds layout ha h6 prepared data
  obtain ⟨_,_,h8,p8,final⟩ := repeatRounds layout ha (by omega) h7 arr (Nat.le_refl _)
  obtain ⟨_,h9,m9,p9⟩ := testRounds ha h8 (Nat.le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl _)] at h9
  obtain ⟨_,_,tail⟩ := doneOk ha h9.toReady h9.saved (success layout h9.heads (by rw [m9];exact final))
  have init := (beginPath.join (p5.empty a 2 le_rfl)).join (p6.flow a (initSafe layout) _ (initLength _ _))
  have flow := ((init.join (p7.flow a (seedSafe ha he) 10 le_rfl)).join p8).join (p9.empty a 2 le_rfl)
  exact ⟨_,_,(flow.finish tail).relax (by omega)⟩

theorem pack (ha : admitted e m a) (res : result m a (f.regs.get .rax).toNat f.mem.read)
    (frame : Frame e a f)
    (acc : ∀ w q, q ∈ dataBytes e w (obs e.cpu l) → allowed a w q)
    (names : ∀ c ∈ calls e (obs e.cpu l), c ∈ spec.callees)
    (peak : stackUse e (obs e.cpu l) ≤ 832)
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
    (stackUse_le_of_all e _ 832 d.good.low) d.size,d.returned⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨f,l,w,c,g,r⟩ := realize he ha
  refine ⟨⟨f,_,l,w,c,rfl⟩,?_⟩
  intro f' run ex
  obtain ⟨l',w',c',rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique w c w' c'
  exact ⟨g,r⟩


end Lantern.X86_64.ShuffledPermutation
