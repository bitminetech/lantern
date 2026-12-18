import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Output

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)



def buf (e : Env) := low e+96
def child (e : Env) (a : Args) := args a (buf e)
def callEvent (e : Env) (i : Nat) : Event := ⟨atPC e i,addr (low e),[],some (ShuffledIndex.startPC e)⟩

structure Call (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  running : s.status = .Running
  sp : s.sp = addr (low e)
  fp : platform s = platform e.state
  stable : Stable e s.mem
  pc : s.pc = (ShuffledIndex.startPC e)
  link : get s 30 = atPC e (i+1)
  ix : get s 0 = addr (low e+104)
  count : get s 1 = addr (low e+96)
  seed : get s 2 = addr a.seed
  work : get s 3 = addr a.work
  out : get s 4 = addr (low e+112)

def ToChild (e : Env) (s t : State) (es : List Event) :=
  ∀ ⦃f log⦄, DWalk e.prog e.mkEvent 1 t f log → DWalk e.prog e.mkEvent 0 s f (es ++ log)

theorem invoke (ha : admitted e m a) (h : Ready e i s) (hi : i < 68)
    (off : BitVec 64) (code : (ops a.preset)[i]! = .bl off) (back : atPC e i + off = (ShuffledIndex.startPC e))
    (x : get s 0 = addr (low e+104)) (y : get s 1 = addr (low e+96)) (z : get s 2 = addr a.seed)
    (work : get s 3 = addr a.work) (out : get s 4 = addr (low e+112)) :
    ∃ t, Call e a i t ∧ ToChild e s t [callEvent e i] ∧ t.mem = s.mem ∧
      ∀ j, 18 ≤ j → j ≤ 28 → get t j = get s j := by
  let t := (put s 30 (atPC e (i+1))).setPC (ShuffledIndex.startPC e)
  have pc : s.pc + off = (ShuffledIndex.startPC e) := h.pc.symm ▸ back
  have cpu : e.prog.evalInst (.bl off) s = t := by
    change (s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+off) = _
    rw [pc,show s.pc+4#64 = atPC e (i+1) from forward h.pc]
    rfl
  have other (j : Nat) (hj : j < 30) : get t j = get s j := by
    change get (put s 30 (atPC e (i+1))) j = _
    apply getPutOther
    intro hyp
    have := congrArg BitVec.toNat hyp
    simp only [BitVec.toNat_ofNat] at this
    omega
  refine ⟨t,⟨h.running,h.sp,h.fp,h.stable,rfl,rfl,(other 0 (by decide)).trans x,
    (other 1 (by decide)).trans y,(other 2 (by decide)).trans z,
    (other 3 (by decide)).trans work,(other 4 (by decide)).trans out⟩,?_,rfl,fun j _ hj => other j (by omega)⟩
  intro f log w
  have hf := (fetch ha.1 (h.loaded ha) ⟨i,hi⟩ h.pc).trans (congrArg some code)
  have obs : e.mkEvent (.bl off) s = callEvent e i := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,congrArg some pc⟩
  rw [List.singleton_append,← obs]
  exact .step h.running hf (by simp [isReturn]) (cpu.symm ▸ w)


theorem callRead {q : Reference.Address} (r : ShuffledIndex.Readable (child e a) q) :
    Within (low e) 128 q ∨ Readable a q := by
  rcases childRead r with st | source
  · left;unfold buf Within at st;unfold Within;omega
  · exact .inr source.read

theorem callWrite {q : Reference.Address} (w : ShuffledIndex.Writable (child e a) q) :
    Within (low e) 128 q ∧ ¬Within (low e) 112 q := by
  change Within (low e+112) 8 q at w
  unfold Within at *
  omega

theorem Call.admissible (he : Entry m a) (ha : admitted e m a) (h : Call e a i t) :
    ShuffledIndex.admitted (sub e t) t.mem.read8 (child e a) := by
  have room := ha.1.space
  have fit := ha.2.placed
  have text : shaOffset e + 896 = e.textBytes := by unfold shaOffset at *;omega
  have loc : (shaAddress e).toNat = e.base.toNat + shaOffset e := by
    rw [shaAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : shaOffset e < 2^64),Nat.mod_eq_of_lt (by omega)]
  have live : (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded t.mem := by
    apply h.stable.keep (prog := Crypto.ARM64.Imported.program (shaAddress e)) ha.1.nested.nested.2.2.2.2.2.1
    · change e.base.toNat ≤ (shaAddress e).toNat
      omega
    · rw [Crypto.ARM64.Imported.program_code_length]
      change (shaAddress e).toNat + 896 ≤ _
      omega
  have imageLoaded : e.prog.CodeLoaded t.mem := by
    apply h.stable.keep ha.2.loaded
    · rw [ha.1.prog]; exact Nat.le_refl _
    · rw [ha.1.prog]
      change e.base.toNat + (Program.ofWords e.base (linkedWords (shaOffset e))).code.length ≤ _
      rw [ofWords_code_length,linkedWords_length]
      omega
  have fx : ShuffledIndex.Image (sub e t) a.preset := by
    have childCode : (ShuffledIndex.program e a.preset).CodeLoaded t.mem := by
      have sz : (ShuffledIndex.program e a.preset).code.length = 300 := by
        rw [ShuffledIndex.program,ofWords_code_length];cases a.preset <;> rfl
      have base : (ShuffledIndex.program e a.preset).base.toNat = e.base.toNat + 96 := by
        change (e.base + 96#64).toNat = _
        rw [BitVec.toNat_add,show (96#64).toNat = 96 by rfl,Nat.mod_eq_of_lt (by omega)]
      apply h.stable.keep (prog := ShuffledIndex.program e a.preset) ha.1.nested.loaded <;> omega
    obtain ⟨x,_,y,z,d,_,j⟩ := ha.1.nested.nested
    exact ⟨rfl,ha.1.nested.space,childCode,⟨x,rfl,y,z,d,live,j⟩,ha.1.nested.call⟩
  have hl : Fits (low e) 128 := lowFit ha
  unfold Fits at hl
  have lc : t.sp.toNat = low e := by rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have incl (q : Reference.Address) (hq : stack (sub e t) q) := childStack ha h.sp hq
  refine ⟨fx,imageLoaded,ha.2.placed,h.running,h.pc,fun _ => rfl,
    show 5 ≤ 8 by decide,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have ih : i < 5 := hi
    match i with
    | 0 => exact h.ix
    | 1 => exact h.count
    | 2 => exact h.seed
    | 3 => exact h.work
    | 4 => exact h.out
    | _+5 => omega
  · intro v hv
    change v ∈ [low e+104,low e+96,a.seed,a.work,low e+112] at hv
    have := he.seedFit
    have := he.workFit
    have := he.workHeader
    unfold Fits at *
    simp at hv
    omega
  · change t.sp.toNat % 16 = 0
    rw [lc];exact lowAligned ha
  · change 736 ≤ t.sp.toNat
    rw [lc]
    have := ha.2.stackRoom
    unfold low;omega
  · intro q hq
    have z := incl q hq
    exact ⟨(ha.2.stackApart q z.1).1,fun r => (callRead r).elim z.2 (ha.2.stackApart q z.1).2.1,
      fun w => z.2 (callWrite w).1⟩
  · exact fun q hw => (ha.2.stackApart q (localStack ha (callWrite hw).1)).1
  · intro q hq
    have pr := ha.2.stackPerm q (incl q hq).1
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩
  · intro q hr
    apply h.stable.read
    rcases callRead hr with sk | rd
    · exact (ha.2.stackPerm q (localStack ha sk)).1
    · exact ha.2.readPerm q rd
  · intro q hw
    have pr := ha.2.stackPerm q (localStack ha (callWrite hw).1)
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩

end Lantern.ARM64.ComputeCommittee
