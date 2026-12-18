import LanternProofs.X86_64.MerkleBranch.Call

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem inBuffer (ha : admitted e m a) {q : Val} (hq : Within (buf e) 128 q) :
    localArea e q := localByte ha (i := 40) (n := 128) (by decide) hq

theorem Call.admissible (ha : admitted e m a) (h : Call e a s t) :
    lantern_sr_hash.machine.admissible (tailEnv e t) t.mem.read (pair (buf e)) := by
  have space := room ha
  have incl (q : Val) (hq : stack (tailEnv e t) q) :=
    inStack ha (childStack ha h.sp hq).1
  have rd (q) (r : SrHash.spec.readable t.mem.read (pair (buf e)) q) : Within (buf e) 128 q := by
    have := pairRead (b := t.mem.read) r;unfold Within at *;omega
  refine ⟨lantern_sr_hash.bodyChecked,ha.1.tail,⟨ha.2.1.valid,(h.frame.loaded ha).2,h.live,
    ?_,fun _ => rfl,show 4 ≤ 6 by decide,?_,?_,h.df,?_,?_,?_,?_,?_,ha.2.1.codePerm,?_,?_,?_⟩,rfl⟩
  · exact h.pc.trans (BitVec.add_zero e.base).symm
  · intro v hv
    change v ∈ [buf e+24,buf e+88,buf e,buf e+96] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    unfold buf low at hv
    omega
  · intro i hi
    have ih : i < 4 := hi
    match i with
    | 0 => exact h.first
    | 1 => exact h.count
    | 2 => exact h.header
    | 3 => exact h.out
    | _+4 => omega
  · change (t.regs.get .rsp).toNat % 16 = 8
    have := ha.2.1.aligned
    rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold low;omega : low e < 2^64)]
    unfold low;omega
  · simp only [tailEnv,h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold low;omega : low e < 2^64)]
    unfold low;omega
  · change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
    rw [h.ret]
    exact bytesLoaded_canonical_at (initial ha).1 172 (by rw [bodySize];decide)
  · intro q hq
    have apart := (childStack ha h.sp hq).2
    have sep : ¬Within (buf e) 128 q := by unfold buf Within at *;omega
    exact ⟨(ha.2.1.stackApart q (incl q hq)).1,fun hr => sep (rd q hr),
      fun hw => sep (pairWrite (b := t.mem.read) hw)⟩
  · exact fun q hw => (ha.2.1.stackApart q (inStack ha (inBuffer ha (pairWrite (b := t.mem.read) hw)))).1
  · exact fun q hq => ha.2.1.stackPerm q (incl q hq)
  · exact fun q hr => (ha.2.1.stackPerm q (inStack ha (inBuffer ha (rd q hr)))).1
  · exact fun q hw => ha.2.1.stackPerm q (inStack ha (inBuffer ha (pairWrite (b := t.mem.read) hw)))

theorem Call.pairReady {v w : Reference.MerkleBranch.Root} (ha : admitted e m a) (h : Call e a s t)
    (pr : PairReady s.mem.read (buf e) v w) : PairReady t.mem.read (buf e) v w := by
  have fit := lowFit ha (i := 40) (n := 128) (by decide)
  change Fits (buf e) 128 at fit
  have stable (j : Nat) (hj : j+32 ≤ 128) :
      rootAt t.mem.read (buf e+j) = rootAt s.mem.read (buf e+j) := by
    apply rootExt
    intro k hk
    have ft : Fits (buf e+j) 32 := by unfold Fits at *;omega
    have z := Reference.MerkleBranch.inside ft hk
    exact congrArg UInt8.ofBitVec (h.mem _ (by unfold buf Within at *;omega))
  refine ⟨⟨pr.length.1,?_⟩,(stable 24 (by decide)).trans pr.first,(stable 56 (by decide)).trans pr.second⟩
  exact (wordEq (lowFit ha (i := 128) (by decide)) (fun q hq => h.mem q (by unfold Within at *;omega))).trans pr.length.2

structure HashRun (e : Env) (a : Args) (s t b : Cpu) (l : Log) : Prop where
  call : Call e a s t
  entry : SrHash.entry t.mem.read (pair (buf e))
  path : Run (tailFetch e) t l b
  close : closes 0 l = true
  result : SrHash.spec.Guarantees .x86_64 lantern_sr_hash.stepBound
    (stack (tailEnv e t)) t.mem.read (pair (buf e)) (project (tailEnv e t) b l)
  ret : lantern_sr_hash.machine.returned (tailEnv e t) b

end Lantern.X86_64.MerkleBranch
