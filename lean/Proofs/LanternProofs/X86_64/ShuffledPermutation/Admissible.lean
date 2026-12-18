import LanternProofs.X86_64.ShuffledPermutation.Call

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


variable {x j v : Nat}

theorem inBuffer (ha : admitted e m a) {q : Val} (hq : Within (buf e) 80 q) :
    localArea e q := localByte ha (i := 40) (n := 80) (by decide) hq

theorem inDigest (ha : admitted e m a) {q : Val} (hq : Within (buf e+40) 32 q) :
    localArea e q := inBuffer ha (by unfold Within at *;omega)

theorem Call.admissible (ha : admitted e m a) (dest : Destination e a p) (h : Call e a s t n p)
    (len : u64At t.mem.read (buf e+72) = n) (small : n ≤ 40) :
    Admissible (Sha256Short.argsList (hashArgs (buf e) p))
      (Sha256Short.spec.readable t.mem.read (hashArgs (buf e) p))
      (Sha256Short.spec.writable t.mem.read (hashArgs (buf e) p)) (tailEnv e t) t.mem.read := by
  have space := room ha
  have incl (q : Val) (hq : stack (tailEnv e t) q) :=
    inStack ha (childStack ha h.sp hq).1
  have rd (q) (r : Sha256Short.spec.readable t.mem.read (hashArgs (buf e) p) q) : Within (buf e) 80 q := by
    exact hashRead len small r
  refine ⟨ha.2.1.valid,(h.frame.loaded ha).2,h.live,
    ?_,fun _ => rfl,show 3 ≤ 6 by decide,?_,?_,h.df,?_,?_,?_,?_,?_,ha.2.1.codePerm,?_,?_,?_⟩
  · exact h.pc.trans (BitVec.add_zero e.base).symm
  · intro v hv
    change v ∈ [buf e,buf e+72,p] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    have := dest.fit
    unfold Fits at this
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
      fun hw => (dest.kind q hw).elim (fun z => sep (by unfold Within at *;omega))
        (fun z => (ha.2.1.stackApart q (incl q hq)).2.2 (.inl z.1))⟩
  · exact fun q hw => (dest.kind q hw).elim
      (fun z => (ha.2.1.stackApart q (inStack ha (inDigest ha z))).1) (fun z => ha.2.1.dataApart q (.inl z.1))
  · exact fun q hq => ha.2.1.stackPerm q (incl q hq)
  · exact fun q hr => (ha.2.1.stackPerm q (inStack ha (inBuffer ha (rd q hr)))).1
  · exact fun q hw => (dest.kind q hw).elim
      (fun z => ha.2.1.stackPerm q (inStack ha (inDigest ha z))) (fun z => ha.2.1.writePerm q (.inl z.1))


structure HashRun (e : Env) (a : Args) (s t b : Cpu) (n p : Nat) (l : Log) : Prop where
  call : Call e a s t n p
  size : u64At t.mem.read (buf e+72) = n
  small : n ≤ 40
  entry : Sha256Short.entry t.mem.read (hashArgs (buf e) p)
  path : Run (tailFetch e) t l b
  close : closes 0 l = true
  result : Sha256Short.spec.Guarantees .x86_64 lantern_sha256_short.stepBound
    (stack (tailEnv e t)) t.mem.read (hashArgs (buf e) p) (project (tailEnv e t) b l)
  pcs : l.map Prod.fst = Lantern.Proofs.X86_64.lantern_sha256_short.shortPCs e.base (shaAddress e)
    (addr (low e)) (hashArgs (buf e) p) n
  access : accessList (obs t l) = Lantern.Proofs.X86_64.lantern_sha256_short.shortAccess
    (shaAddress e) (addr (low e)) (hashArgs (buf e) p) n
  names : calls e (obs t l) = ["crypto_sha256"]
  steps : l.length = n + 17 + Crypto.X86_64.callSteps n


end Lantern.X86_64.ShuffledPermutation
