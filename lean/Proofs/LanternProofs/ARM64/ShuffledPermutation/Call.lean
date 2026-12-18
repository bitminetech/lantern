import LanternProofs.ARM64.ShuffledPermutation.SeedPair

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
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



def buf (e : Env) := low e + 96

structure Destination (e : Env) (a : Args) (p : Nat) : Prop where
  fit : Fits p 32
  align : p % 8 = 0
  sep : Apart (buf e) 40 p 32 ∧ Apart (buf e+72) 8 p 32
  kind : ∀ q, Within p 32 q → (Within (low e) 176 q ∧ ¬Within (low e) 136 q) ∨
    (Within a.work a.workBytes q ∧ ¬Within a.work 8 q)

theorem pivotDest (ha : admitted e m a) : Destination e a (buf e+40) := by
  have := lowAligned ha
  have := lowFit ha
  unfold Fits at *
  constructor
  · unfold buf Fits;omega
  · unfold buf;omega
  · unfold buf Apart;omega
  · intro q hq;left;unfold buf Within at *;omega

theorem digestDest (ha : admitted e m a) (l : Layout m a n) (hk : k < buckets n) :
    Destination e a (digest a k) := by
  have range (q) (z : Within (digest a k) 32 q) := l.digestRange hk z
  have fit := l.digestFit hk
  have lw := lowFit ha
  have sep : Apart (low e) 176 (digest a k) 32 := by
    by_contra no
    let j := max (low e) (digest a k)
    have lim : j < 2^64 := by unfold j;unfold Fits at *;omega
    have pos : (addr j).toNat = j := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt lim)
    have both : Within (low e) 176 (addr j) ∧ Within (digest a k) 32 (addr j) := by
      unfold Within;rw [pos];unfold j;unfold Apart at no;omega
    exact (ha.2.stackApart _ (localStack ha both.1)).2.2 (.inl (range _ both.2))
  refine ⟨fit,?_,?_,fun q z => .inr ⟨range _ z,?_⟩⟩
  · have := l.entry.workAlign;unfold digest;omega
  · unfold Apart at *;unfold buf;omega
  · unfold digest Within at *;omega

def callEvent (e : Env) (i : Nat) : Event := ⟨atPC e i,addr (low e),[],some e.base⟩

structure Call (e : Env) (i p : Nat) (s : State) : Prop where
  running : s.status = .Running
  sp : s.sp = addr (low e)
  fp : platform s = platform e.state
  stable : Stable e s.mem
  pc : s.pc = e.base
  link : get s 30 = atPC e (i+1)
  first : get s 0 = addr (buf e)
  len : get s 1 = addr (buf e+72)
  out : get s 2 = addr p

def ToChild (e : Env) (s t : State) (es : List Event) :=
  ∀ ⦃f log⦄, DWalk e.prog e.mkEvent 1 t f log → DWalk e.prog e.mkEvent 0 s f (es ++ log)

theorem invoke (ha : admitted e m a) (h : Ready e i s) (hi : i < 114)
    (off : BitVec 64) (code : (ops a.preset)[i]! = .bl off) (back : atPC e i + off = e.base)
    (x : get s 0 = addr (buf e)) (y : get s 1 = addr (buf e+72)) (z : get s 2 = addr p) :
    ∃ t, Call e i p t ∧ ToChild e s t [callEvent e i] ∧ t.mem = s.mem ∧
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
    (r : Sha256Short.spec.readable b (hashArgs (buf e) p) q) : Within (low e) 176 q := by
  have := hashRead len small r
  unfold buf Within at *
  omega

theorem Call.admissible (ha : admitted e m a) (dest : Destination e a p) (h : Call e i p t)
    (len : u64At t.mem.read8 (buf e+72) = n) (small : n ≤ 40) :
    Lantern.Proofs.ARM64.lantern_sha256_short.machine.admissible (sub e t) t.mem.read8 (hashArgs (buf e) p) := by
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
    change v ∈ [low e+96,low e+168,p] at hv
    have fit := dest.fit
    unfold Fits at fit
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
    exact ⟨(ha.2.stackApart q z.1).1,fun r => z.2 (callRead len small r),fun w => (dest.kind q w).elim (fun r => z.2 r.1) (fun r => (ha.2.stackApart q z.1).2.2 (.inl r.1))⟩
  · intro q hw
    rcases dest.kind q hw with z|z
    · exact (ha.2.stackApart q (localStack ha z.1)).1
    · exact ha.2.dataApart q (.inl z.1)
  · intro q hq
    have pr := ha.2.stackPerm q (incl q hq).1
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩
  · exact fun q hr => h.stable.read (ha.2.stackPerm q (localStack ha (callRead len small hr))).1
  · intro q hw
    have pr := (dest.kind q hw).elim (fun v => ha.2.stackPerm q (localStack ha v.1))
      (fun v => ha.2.writePerm q (.inl v.1))
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩

end Lantern.ARM64.ShuffledPermutation
