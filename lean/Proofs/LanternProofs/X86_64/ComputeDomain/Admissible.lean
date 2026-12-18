import LanternProofs.X86_64.ComputeDomain.Call

namespace Lantern.X86_64.ComputeDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem Call.prepared (ha : admitted e m a) (h : Call e a t) :
    Prepared a m t.mem.read (dst e) := by
  have := room ha
  refine ⟨lowFit ha (i := 24) (by decide),?_,?_,?_⟩
  · have := ha.2.1.aligned;unfold dst low;omega
  · exact fun q hq => (ha.2.1.stackApart q (inDst ha hq)).2.1
  · exact fun q hr => (h.mem q (fun sk => (ha.2.1.stackApart q sk).2.1 hr)).trans (ha.2.1.memory q)

theorem Call.admissible (ha : admitted e m a) (h : Call e a t) :
    ForkDataRoot.admitted (sub e t) t.mem.read (fork a (dst e)) := by
  have space := room ha
  have incl (q : Val) (hq : stack (sub e t) q) :=
    inStack ha (childStack ha h.sp hq).1
  have fx : ForkDataRoot.Image (sub e t) := by
    have im := ha.1.tail
    exact ⟨rfl,im.space,im.tail,rfl,rfl⟩
  refine ⟨fx,⟨ha.2.1.valid,(h.frame.loaded ha).2,h.live,h.pc,fun _ => rfl,
    show 4 ≤ 6 by decide,?_,?_,h.df,?_,?_,?_,?_,?_,ha.2.1.codePerm,?_,?_,?_⟩,rfl⟩
  · intro v hv
    change v ∈ [a.version,a.genesis,a.work,dst e] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    all_goals first | (unfold dst low;omega) | exact ha.2.1.argFit _ (by simp [argsList])
  · intro i hi
    have ih : i < 4 := hi
    match i with
    | 0 => exact h.version
    | 1 => exact h.genesis
    | 2 => exact h.work
    | 3 => exact h.out
    | _+4 => omega
  · change (t.regs.get .rsp).toNat % 16 = 8
    have := ha.2.1.aligned
    rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold low;omega : low e < 2^64)]
    unfold low;omega
  · simp only [sub,h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold low;omega : low e < 2^64)]
    unfold low;omega
  · change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
    rw [h.ret]
    exact bytesLoaded_canonical_at (initial ha).1 32 (by rw [bodySize];decide)
  · intro q hq
    obtain ⟨im,rd,wr⟩ := ha.2.1.stackApart q (incl q hq)
    refine ⟨im,fun hr => rd (readFork _ _ hr),fun hw => (writeFork _ _ hw).elim wr (fun z => ?_)⟩
    apply (childStack ha h.sp hq).2
    unfold dst Within at *
    omega
  · intro q hw
    exact (writeFork _ _ hw).elim (ha.2.1.dataApart q) (fun hd => (ha.2.1.stackApart q (inDst ha hd)).1)
  · exact fun q hq => ha.2.1.stackPerm q (incl q hq)
  · exact fun q hr => ha.2.1.readPerm q (readFork _ _ hr)
  · exact fun q hw => (writeFork _ _ hw).elim (ha.2.1.writePerm q) (fun hd => ha.2.1.stackPerm q (inDst ha hd))

theorem Call.samePublic {e' : Env} (h : Call e a s) (h' : Call e' a t) (pub : SamePublic e e') :
    SamePublic (sub e s) (sub e' t) := by
  obtain ⟨base,text,_,_,_,sp,_,regs⟩ := pub
  have eq : low e = low e' := by rw [low,low,sp]
  refine ⟨base,text,rfl,rfl,?_,?_,h.df.trans h'.df.symm,?_⟩
  · change s.rip = t.rip
    rw [h.pc,h'.pc,ForkDataRoot.origin,ForkDataRoot.origin,base]
  · change s.regs.get .rsp = t.regs.get .rsp
    rw [h.sp,h'.sp,eq]
  intro j hj
  change s.regs.get j = t.regs.get j
  have reg := regs j hj
  simp [sysvArgRegs] at hj
  rcases hj with rfl|rfl|rfl|rfl|other
  · exact h.version.trans h'.version.symm
  · exact h.genesis.trans h'.genesis.symm
  · exact h.work.trans h'.work.symm
  · exact h.out.trans ((congrArg (fun k => addr (k+24)) eq).trans h'.out.symm)
  · exact (h.other _ other).trans (reg.trans (h'.other _ other).symm)

end Lantern.X86_64.ComputeDomain
