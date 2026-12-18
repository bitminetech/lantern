import LanternProofs.X86_64.ShuffledIndex.Call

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


variable {x j v : Nat}

theorem inBuffer (ha : admitted e m a) {q : Val} (hq : Within (buf e) 80 q) :
    localArea e q := localByte ha (i := 40) (n := 80) (by decide) hq

theorem inDigest (ha : admitted e m a) {q : Val} (hq : Within (buf e+40) 32 q) :
    localArea e q := inBuffer ha (by unfold Within at *;omega)

theorem Call.admissible (ha : admitted e m a) (h : Call e a s t n)
    (len : u64At t.mem.read (buf e+72) = n) (small : n ≤ 40) :
    Admissible (Sha256Short.argsList (hashArgs (buf e)))
      (Sha256Short.spec.readable t.mem.read (hashArgs (buf e)))
      (Sha256Short.spec.writable t.mem.read (hashArgs (buf e))) (tailEnv e t) t.mem.read := by
  have space := room ha
  have incl (q : Val) (hq : stack (tailEnv e t) q) :=
    inStack ha (childStack ha h.sp hq).1
  have rd (q) (r : Sha256Short.spec.readable t.mem.read (hashArgs (buf e)) q) : Within (buf e) 80 q := by
    exact hashRead len small r
  refine ⟨ha.2.1.valid,(h.frame.loaded ha).2,h.live,
    ?_,fun _ => rfl,show 3 ≤ 6 by decide,?_,?_,h.df,?_,?_,?_,?_,?_,ha.2.1.codePerm,?_,?_,?_⟩
  · exact h.pc.trans (BitVec.add_zero e.base).symm
  · intro v hv
    change v ∈ [buf e,buf e+72,buf e+40] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    unfold buf low at hv
    omega
  · intro i hi
    have ih : i < 3 := hi
    match i with
    | 0 => exact h.first
    | 1 => exact h.count
    | 2 => exact h.out
    | _+3 => omega
  · change (t.regs.get .rsp).toNat % 16 = 8
    have := ha.2.1.aligned
    rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold low;omega : low e < 2^64)]
    unfold low;omega
  · simp only [tailEnv,h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold low;omega : low e < 2^64)]
    unfold low;omega
  · change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
    rw [h.ret]
    exact bytesLoaded_canonical_at (initial ha).1 (back n) (by rw [bodySize];unfold back site;split <;> decide)
  · intro q hq
    have apart := (childStack ha h.sp hq).2
    have sep : ¬Within (buf e) 80 q := by unfold buf Within at *;omega
    exact ⟨(ha.2.1.stackApart q (incl q hq)).1,fun hr => sep (rd q hr),
      fun hw => sep (by have := hashWrite (m := t.mem.read) (d := buf e) hw;unfold Within at *;omega)⟩
  · exact fun q hw => (ha.2.1.stackApart q (inStack ha (inDigest ha hw))).1
  · exact fun q hq => ha.2.1.stackPerm q (incl q hq)
  · exact fun q hr => (ha.2.1.stackPerm q (inStack ha (inBuffer ha (rd q hr)))).1
  · exact fun q hw => ha.2.1.stackPerm q (inStack ha (inDigest ha hw))


structure HashRun (e : Env) (a : Args) (s t b : Cpu) (n : Nat) (l : Log) : Prop where
  call : Call e a s t n
  size : u64At t.mem.read (buf e+72) = n
  small : n ≤ 40
  entry : Sha256Short.entry t.mem.read (hashArgs (buf e))
  path : Run (tailFetch e) t l b
  close : closes 0 l = true
  result : Sha256Short.spec.Guarantees .x86_64 lantern_sha256_short.stepBound
    (stack (tailEnv e t)) t.mem.read (hashArgs (buf e)) (project (tailEnv e t) b l)
  pcs : l.map Prod.fst = Lantern.Proofs.X86_64.lantern_sha256_short.shortPCs e.base (shaAddress e)
    (addr (low e)) (hashArgs (buf e)) n
  access : accessList (obs t l) = Lantern.Proofs.X86_64.lantern_sha256_short.shortAccess
    (shaAddress e) (addr (low e)) (hashArgs (buf e)) n
  names : calls e (obs t l) = ["crypto_sha256"]
  steps : l.length = n + 17 + Crypto.X86_64.callSteps n

theorem hashStep (ha : admitted e m a) (prep : Prepared e m a s x j n v) :
    ∃ t b l, HashRun e a s t b n l ∧ Round e m a b (back n) x j ∧
      Keep s b ∧ seedAt t.mem.read (buf e) = seedAt m a.seed ∧
      u64At t.mem.read (buf e+32) = v := by
  obtain ⟨t,h⟩ := callStep ha prep
  have fit := lowFit ha (i := 40) (n := 80) (by decide)
  change Fits (buf e) 80 at fit
  have len : u64At t.mem.read (buf e+72) = n :=
    (wordEq (by unfold Fits at *;omega) (fun q hq => h.mem q (by unfold Within buf at *;omega))).trans prep.size
  have small : n ≤ 40 := by rcases prep.valid with rfl|rfl <;> decide
  have entry := hashEntry fit (by have := ha.2.1.aligned;unfold buf low;omega) len small
  obtain ⟨l,b,w,c,g,⟨pc,sp',held,df⟩,live,fp,pcs,acc,_,_,names,_,steps⟩ :=
    Lantern.Proofs.X86_64.lantern_sha256_short.runPreserved (shaAddress e)
      (tailEnv e t) t.mem.read (hashArgs (buf e)) entry ha.1.tail (h.admissible ha len small) rfl
  have size : (hashArgs (buf e)).byteCount t.mem.read = n := len
  simp only [size,tailEnv,h.sp] at pcs acc steps
  have same (q) (ns : ¬localArea e q) : b.mem.read q = m q :=
    (g.unchanged q (fun hw => ns (inDigest ha hw))
      (fun no => no.elim) (fun hs => ns (childStack ha h.sp hs).1)).trans
      ((h.mem q (fun z => ns (localByte ha (i := 0) (n := 8) (by decide) z))).trans (prep.original q ns))
  have stable (q) (loc : Within (low e+128) 48 q ∨ Within (buf e) 32 q) :
      b.mem.read q = s.mem.read q := by
    refine Eq.trans (g.unchanged q ?_ (fun no => no.elim) ?_) (h.mem q ?_)
    · intro hw
      change Within (buf e+40) 32 q at hw
      unfold Within buf at *;omega
    · intro hs
      apply (childStack ha h.sp hs).2
      unfold Within buf at *;omega
    · unfold Within buf at *;omega
  have slot : b.regs.get .rsp = sp e (back n) := by
    refine sp'.trans ?_
    change t.regs.get .rsp + 8 = _
    rw [h.sp]
    rcases prep.valid with rfl|rfl <;> exact (BitVec.ofNat_add _ 8).symm
  have keep : Keep s b := fun g hg => (held g hg).trans (h.regs g hg)
  have ready : Ready e a b (back n) :=
    ⟨pc.trans h.ret,live,slot,fp.trans h.fp,df,fun q _ ns => (same q ns).trans (ha.2.1.memory q).symm⟩
  have fits : Fits (buf e) 32 := by unfold Fits at *;omega
  refine ⟨t,b,l,⟨h,len,small,entry,w,c,g,pcs,acc,names,steps⟩,
    ⟨⟨ready,prep.saved.keep ha (fun q hq => stable q (.inl hq)),same,
      (keep .rbx (by simp [sysvCalleeSaved])).trans prep.idx,(keep .rbp (by simp [sysvCalleeSaved])).trans prep.count,
      (keep .r14 (by simp [sysvCalleeSaved])).trans prep.out⟩,(keep .r12 (by simp [sysvCalleeSaved])).trans prep.number,
      (preserveSeed fits (fun q hq => stable q (.inr hq))).trans prep.seed⟩,keep,?_,?_⟩
  · exact (preserveSeed fits (fun q hq => h.mem q (by unfold Within buf at *;omega))).trans prep.seed
  · exact (wordEq (by unfold Fits at *;omega) (fun q hq => h.mem q (by unfold Within buf at *;omega))).trans prep.suffix

end Lantern.X86_64.ShuffledIndex
