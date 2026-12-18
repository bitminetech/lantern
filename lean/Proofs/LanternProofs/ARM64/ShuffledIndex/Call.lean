import LanternProofs.ARM64.ShuffledIndex.Init

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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


def callEvent (e : Env) (i : Nat) : Event := ⟨atPC e i,addr (low e),[],some e.base⟩

structure Call (e : Env) (i : Nat) (s : State) : Prop where
  running : s.status = .Running
  sp : s.sp = addr (low e)
  fp : platform s = platform e.state
  stable : Stable e s.mem
  pc : s.pc = e.base
  link : get s 30 = atPC e (i+1)
  first : get s 0 = addr (buf e)
  len : get s 1 = addr (buf e+72)
  out : get s 2 = addr (buf e+40)

def ToChild (e : Env) (s t : State) (es : List Event) :=
  ∀ ⦃f log⦄, DWalk e.prog e.mkEvent 1 t f log → DWalk e.prog e.mkEvent 0 s f (es ++ log)

theorem invoke (ha : admitted e m a) (h : Ready e i s) (hi : i < 75)
    (off : BitVec 64) (code : (ops a.preset)[i]! = .bl off) (back : atPC e i + off = e.base)
    (x : get s 0 = addr (buf e)) (y : get s 1 = addr (buf e+72)) (z : get s 2 = addr (buf e+40)) :
    ∃ t, Call e i t ∧ ToChild e s t [callEvent e i] ∧ t.mem = s.mem ∧
      ∀ j, 18 ≤ j → j ≤ 28 → get t j = get s j := by
  let t := (put s 30 (atPC e (i+1))).setPC e.base
  have pc : s.pc + off = e.base := h.pc.symm ▸ back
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
    (other 1 (by decide)).trans y,(other 2 (by decide)).trans z⟩,?_,rfl,fun j _ hj => other j (by omega)⟩
  intro f log w
  have hf := (fetch ha.1 (h.loaded ha) ⟨i,hi⟩ h.pc).trans (congrArg some code)
  have obs : e.mkEvent (.bl off) s = callEvent e i := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,congrArg some pc⟩
  rw [List.singleton_append,← obs]
  exact .step h.running hf (by simp [isReturn]) (cpu.symm ▸ w)

theorem callRead {b : Reference.Memory} {q : Reference.Address}
    (len : u64At b (buf e+72) = n) (small : n ≤ 40)
    (r : Sha256Short.spec.readable b (hashArgs (buf e)) q) : Within (low e) 176 q := by
  have := hashRead len small r
  unfold buf Within at *
  omega

theorem callWrite {b : Reference.Memory} {q : Reference.Address}
    (w : Sha256Short.spec.writable b (hashArgs (buf e)) q) :
    Within (low e) 176 q ∧ ¬Within (low e) 136 q := by
  have := hashWrite (m := b) (d := buf e) w
  unfold buf Within at *
  omega

theorem Call.admissible (ha : admitted e m a) (h : Call e i t)
    (len : u64At t.mem.read8 (buf e+72) = n) (small : n ≤ 40) :
    Lantern.Proofs.ARM64.lantern_sha256_short.machine.admissible (sub e t) t.mem.read8 (hashArgs (buf e)) := by
  have room := ha.1.space
  have fit := ha.2.placed
  have text : shaOffset e + 896 = e.textBytes := by unfold shaOffset at *;omega
  have loc : (shaAddress e).toNat = e.base.toNat + shaOffset e := by
    rw [shaAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : shaOffset e < 2^64),Nat.mod_eq_of_lt (by omega)]
  have live : (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded t.mem := by
    apply h.stable.keep (prog := Crypto.ARM64.Imported.program (shaAddress e)) ha.1.nested.2.2.2.2.2.1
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
  have fx : fixEnv (sub e t) := by
    obtain ⟨x,_,y,z,d,_,j⟩ := ha.1.nested
    exact ⟨x,rfl,y,z,d,live,j⟩

  have hl : Fits (low e) 176 := lowFit ha
  unfold Fits at hl
  have lc : t.sp.toNat = low e := by rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

  have incl (q : Reference.Address) (hq : stack (sub e t) q) := childStack ha h.sp hq
  refine ⟨fx,imageLoaded,ha.2.placed,h.running,?_,fun _ => rfl,
    show 3 ≤ 8 by decide,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · change t.pc = e.base+0#64
    rw [h.pc,BitVec.add_zero]
  · intro i hi
    have ih : i < 3 := hi
    match i with
    | 0 => exact h.first
    | 1 => exact h.len
    | 2 => exact h.out
    | _+3 => omega
  · intro v hv
    change v ∈ [low e+96,low e+168,low e+136] at hv
    simp at hv
    omega
  · change t.sp.toNat % 16 = 0
    rw [lc];exact lowAligned ha
  · change 560 ≤ t.sp.toNat
    rw [lc]
    have := ha.2.stackRoom
    unfold low;omega
  · intro q hq
    have z := incl q hq
    exact ⟨(ha.2.stackApart q z.1).1,fun r => z.2 (callRead len small r),fun w => z.2 (callWrite (b := t.mem.read8) w).1⟩
  · exact fun q hw => (ha.2.stackApart q (localStack ha (callWrite (b := t.mem.read8) hw).1)).1
  · intro q hq
    have pr := ha.2.stackPerm q (incl q hq).1
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩
  · exact fun q hr => h.stable.read (ha.2.stackPerm q (localStack ha (callRead len small hr))).1
  · intro q hw
    have pr := ha.2.stackPerm q (localStack ha (callWrite (b := t.mem.read8) hw).1)
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩

end Lantern.ARM64.ShuffledIndex
