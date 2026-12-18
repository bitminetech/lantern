import LanternProofs.ARM64.ComputeDomain.Pre

namespace Lantern.ARM64.ComputeDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

theorem inDst (ha : admitted e m a) {q : Reference.Address} (hq : Within (dst e) 32 q) :
    stack e q := localByte ha (i := 32) (n := 32) (by decide) hq

theorem Call.prepared (ha : admitted e m a) (h : Call e m a t) :
    Prepared a m t.mem.read8 (dst e) := by
  refine ⟨localFit ha (i := 32) (by decide),?_,?_,?_⟩
  · have := lowAligned ha;unfold dst;omega
  · exact fun q hq => (ha.2.stackApart q (inDst ha hq)).2.1
  · exact fun q hr => h.mem q (fun hs => (ha.2.stackApart q hs).2.1 hr)

theorem Call.admissible (he : Entry m a) (ha : admitted e m a) (h : Call e m a t) :
    ForkDataRoot.admitted (sub e t) t.mem.read8 (fork a (dst e)) := by
  have room := ha.1.space
  have fit := ha.2.placed
  have text : shaOffset e + 896 = e.textBytes := by unfold shaOffset at *;omega
  have loc : (shaAddress e).toNat = e.base.toNat + shaOffset e := by
    rw [shaAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : shaOffset e < 2^64),Nat.mod_eq_of_lt (by omega)]
  have live : (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded t.mem := by
    apply h.stable.keep (prog := Crypto.ARM64.Imported.program (shaAddress e)) ha.1.nested.tail.2.2.2.2.2.1
    · change e.base.toNat ≤ (shaAddress e).toNat
      omega
    · rw [Crypto.ARM64.Imported.program_code_length]
      change (shaAddress e).toNat + 896 ≤ _
      omega
  have imageLoaded : e.prog.CodeLoaded t.mem := by
    apply h.stable.keep ha.2.loaded
    · rw [ha.1.prog]; exact Nat.le_refl _
    · rw [ha.1.prog]
      change e.base.toNat + (Program.ofWords e.base (linkedWords e)).code.length ≤ _
      rw [ofWords_code_length,linkedWords_length]
      omega
  have fx : fixEnv (ForkDataRoot.tailEnv (sub e t) t) := by
    obtain ⟨x,_,y,z,d,_,j⟩ := ha.1.nested.tail
    exact ⟨x,rfl,y,z,d,live,j⟩

  have hl : Fits (low e) 64 := lowFit ha
  unfold Fits at hl
  have lc : t.sp.toNat = low e := by rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have child : ForkDataRoot.Image (sub e t) := by
    refine ⟨rfl,?_,?_,fx⟩
    · change 176 ≤ shaOffset e
      omega
    · have len : (ForkDataRoot.program e).code.length = 96 := by
        rw [ForkDataRoot.program,ofWords_code_length];rfl
      have base : (ForkDataRoot.program e).base.toNat = e.base.toNat + 80 := by
        change (e.base + 80#64).toNat = _
        rw [BitVec.toNat_add,show (80#64).toNat = 80 by rfl,Nat.mod_eq_of_lt (by omega)]
      exact h.stable.keep (prog := ForkDataRoot.program e) ha.1.nested.loaded (by omega) (by omega)
  have incl (q : Reference.Address) (hq : stack (sub e t) q) := childStack ha h.sp hq
  have sep (q : Reference.Address) (hq : stack (sub e t) q) := ha.2.stackApart q (incl q hq).1
  refine ⟨child,imageLoaded,ha.2.placed,h.running,h.pc,fun _ => rfl,
    show 4 ≤ 8 by decide,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have ih : i < 4 := hi
    match i with
    | 0 => exact h.version
    | 1 => exact h.genesis
    | 2 => exact h.work
    | 3 => exact h.root
    | _+4 => omega
  · intro v hv
    have v1 := he.versionFit
    have v2 := he.genesisFit
    have v3 := he.workFit
    have v4 := he.header
    unfold Fits at *
    change v ∈ [a.version,a.genesis,a.work,low e+32] at hv
    simp at hv
    omega
  · change t.sp.toNat % 16 = 0
    rw [lc];exact lowAligned ha
  · change 432 ≤ t.sp.toNat
    rw [lc]
    have := ha.2.stackRoom
    unfold low;omega
  · intro q hq
    have hh := sep q hq
    refine ⟨hh.1,fun r => hh.2.1 (readFork _ _ r),fun w => ?_⟩
    rcases writeFork a (dst e) w with hw|hd
    · exact hh.2.2 hw
    · exact (incl q hq).2 (by unfold dst Within at *;omega)
  · intro q hw
    rcases writeFork a (dst e) hw with data|temp
    · exact ha.2.dataApart q data
    · exact (ha.2.stackApart q (inDst ha temp)).1
  · intro q hq
    have pr := ha.2.stackPerm q (incl q hq).1
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩
  · exact fun q hr => h.stable.read (ha.2.readPerm q (readFork _ _ hr))
  · intro q hw
    have pr : e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true :=
      (writeFork a (dst e) hw).elim (ha.2.writePerm q) (fun hd => ha.2.stackPerm q (inDst ha hd))
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩

theorem Call.samePublic {e' : Env} {b : Reference.Memory} (h : Call e m a s) (h' : Call e' b a t)
    (pub : SamePublic e e') : SamePublic (sub e s) (sub e' t) := by
  obtain ⟨base,text,_,_,_,sp,regs⟩ := pub
  have lo : low e = low e' := by rw [low,low,sp]
  refine ⟨base,text,rfl,rfl,?_,?_,?_⟩
  · change s.pc = t.pc
    rw [h.pc,h'.pc,ForkDataRoot.startPC,ForkDataRoot.startPC,base]
  · exact h.sp.trans ((congrArg addr lo).trans h'.sp.symm)
  intro j hj
  change get s j = get t j
  rcases hj with small|rfl
  · match j with
    | 0 => exact h.version.trans h'.version.symm
    | 1 => exact h.genesis.trans h'.genesis.symm
    | 2 => exact h.work.trans h'.work.symm
    | 3 => rw [h.root,h'.root,dst,dst,lo]
    | j+4 => exact (h.extra _ (by omega) small).trans ((regs _ (Or.inl small)).trans (h'.extra _ (by omega) small).symm)
  · rw [h.link,h'.link,atPC,atPC,startPC,startPC,base]

end Lantern.ARM64.ComputeDomain
