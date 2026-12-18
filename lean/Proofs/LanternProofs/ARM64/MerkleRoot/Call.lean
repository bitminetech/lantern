import LanternProofs.ARM64.MerkleRoot.Copy

namespace Lantern.ARM64.MerkleRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleRoot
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

variable {idx : Nat} {v : Reference.MerkleRoot.Root}

def setupEvents (e : Env) := [ev e 42,ev e 43,ev e 44,ev e 45,callEvent e]

structure Call (e : Env) (s : State) : Prop where
  running : s.status = .Running
  sp : s.sp = addr (low e)
  fp : platform s = platform e.state
  stable : Stable e s.mem
  pc : s.pc = e.base
  link : get s 30 = atPC e 47
  first : get s 0 = addr (low e+120)
  len : get s 1 = addr (low e+184)
  header : get s 2 = addr (low e+96)
  out : get s 3 = addr (low e+192)

def ToChild (e : Env) (s t : State) (es : List Event) :=
  ∀ ⦃f log⦄, DWalk e.prog e.mkEvent 1 t f log → DWalk e.prog e.mkEvent 0 s f (es ++ log)

theorem callStep (ha : admitted e m a) (h42 : Ready e 42 s) :
    ∃ t, Call e t ∧ ToChild e s t (setupEvents e) ∧ t.mem = s.mem ∧
      ∀ j, 18 ≤ j → j ≤ 28 → get t j = get s j := by
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := register ha h42 (by decide)
    (op := spReg 0 120) rfl rfl rfl 0 (by decide) (addr (low e+120)) (by
      rw [spReg,addSP,h42.sp]
      exact congrArg (fun x => (put s 0 x).advancePC) (BitVec.ofNat_add (low e) 120).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h42.pc,h42.sp,rfl,rfl⟩)
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := register ha h43 (by decide)
    (op := spReg 1 184) rfl rfl rfl 1 (by decide) (addr (low e+184)) (by
      rw [spReg,addSP,h43.sp]
      exact congrArg (fun x => (put s43 1 x).advancePC) (BitVec.ofNat_add (low e) 184).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h43.pc,h43.sp,rfl,rfl⟩)
  obtain ⟨s45,h45,p44,x44,r44,m44⟩ := register ha h44 (by decide)
    (op := spReg 2 96) rfl rfl rfl 2 (by decide) (addr (low e+96)) (by
      rw [spReg,addSP,h44.sp]
      exact congrArg (fun x => (put s44 2 x).advancePC) (BitVec.ofNat_add (low e) 96).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := register ha h45 (by decide)
    (op := spReg 3 192) rfl rfl rfl 3 (by decide) (addr (low e+192)) (by
      rw [spReg,addSP,h45.sp]
      exact congrArg (fun x => (put s45 3 x).advancePC) (BitVec.ofNat_add (low e) 192).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h45.pc,h45.sp,rfl,rfl⟩)

  let t := (put s46 30 (atPC e 47)).setPC e.base
  have pc : s46.pc + (-808#64) = e.base := by
    rw [h46.pc,atPC,startPC,BitVec.add_assoc,BitVec.add_assoc]
    exact BitVec.add_zero _
  have cpu : e.prog.evalInst invoke s46 = t := by
    change (s46.writeReg64 .lr (s46.pc+4#64)).setPC (s46.pc+(-808#64)) = _
    rw [pc,show s46.pc+4#64 = atPC e 47 from forward h46.pc]
    rfl
  have other (j : Nat) (hj : j < 30) : get t j = get s46 j := by
    change get (put s46 30 (atPC e 47)) j = _
    apply getPutOther
    intro z
    have := congrArg BitVec.toNat z
    simp only [BitVec.toNat_ofNat] at this
    omega
  refine ⟨t,⟨h46.running,h46.sp,h46.fp,h46.stable,rfl,rfl,?_,?_,?_,?_⟩,?_,
    m45.trans (m44.trans (m43.trans m42)),?_⟩
  · rw [other 0 (by decide),r45 _ (by decide) (by decide),r44 _ (by decide) (by decide),
      r43 _ (by decide) (by decide),x42]
  · rw [other 1 (by decide),r45 _ (by decide) (by decide),r44 _ (by decide) (by decide),x43]
  · rw [other 2 (by decide),r45 _ (by decide) (by decide),x44]
  · rw [other 3 (by decide),x45]
  · intro f log w
    have hf : e.prog.fetchMem s46.mem s46.pc = some invoke :=
      fetch ha.1 (h46.loaded ha) ⟨46,by decide⟩ h46.pc
    have call : DWalk e.prog e.mkEvent 0 s46 f (callEvent e :: log) := by
      have obs : e.mkEvent invoke s46 = callEvent e := by
        rw [ha.1.mkEvent]
        exact Event.mk.injEq .. |>.mpr ⟨h46.pc,h46.sp,rfl,congrArg some pc⟩
      rw [← obs]
      exact .step h46.running hf (by decide) (cpu.symm ▸ w)
    exact (((p42.join p43).join p44).join p45) call
  · intro j lo hi
    rw [other _ (by omega),r45 _ (by omega) (by omega),r44 _ (by omega) (by omega),
      r43 _ (by omega) (by omega),r42 _ (by omega) (by omega)]

theorem callRead {b : Reference.Memory} {q : Reference.Address}
    (h : SrHash.spec.readable b (pair (buf e)) q) : Within (low e) 256 q := by
  have := pairRead h
  unfold Within buf at *
  omega

theorem callWrite {b : Reference.Memory} {q : Reference.Address}
    (h : SrHash.spec.writable b (pair (buf e)) q) : Within (low e) 256 q ∧ ¬Within (low e) 96 q := by
  have := pairWrite h
  unfold Within buf at *
  omega

theorem Call.admissible (ha : admitted e m a) (h : Call e t) :
    Lantern.ARM64.lantern_sr_hash.machine.admissible (sub e t) t.mem.read8 (pair (buf e)) := by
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
      change e.base.toNat + (Program.ofWords e.base (linkedWords e)).code.length ≤ _
      rw [ofWords_code_length,linkedWords_length]
      omega
  have fx : fixEnv (sub e t) := by
    obtain ⟨x,_,y,z,d,_,j⟩ := ha.1.nested
    exact ⟨x,rfl,y,z,d,live,j⟩

  have hl : Fits (low e) 256 := lowFit ha
  unfold Fits at hl
  have lc : t.sp.toNat = low e := by rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

  have incl (q : Reference.Address) (hq : stack (sub e t) q) := childStack ha h.sp hq
  refine ⟨Lantern.ARM64.lantern_sr_hash.bodyChecked,fx,imageLoaded,ha.2.placed,h.running,?_,fun _ => rfl,
    show 4 ≤ 8 by decide,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · change t.pc = e.base+0#64
    rw [h.pc,BitVec.add_zero]
  · intro i hi
    have ih : i < 4 := hi
    match i with
    | 0 => exact h.first
    | 1 => exact h.len
    | 2 => exact h.header
    | 3 => exact h.out
    | _+4 => omega
  · intro v hv
    change v ∈ [low e+120,low e+184,low e+96,low e+192] at hv
    simp at hv
    omega
  · change t.sp.toNat % 16 = 0
    rw [lc];exact lowAligned ha
  · change 432 ≤ t.sp.toNat
    rw [lc]
    have := ha.2.stackRoom
    unfold low;omega
  · intro q hq
    have z := incl q hq
    exact ⟨(ha.2.stackApart q z.1).1,fun r => z.2 (callRead (b := t.mem.read8) r),fun w => z.2 (callWrite (b := t.mem.read8) w).1⟩
  · exact fun q hw => (ha.2.stackApart q (localStack ha (callWrite (b := t.mem.read8) hw).1)).1
  · intro q hq
    have pr := ha.2.stackPerm q (incl q hq).1
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩
  · exact fun q hr => h.stable.read (ha.2.stackPerm q (localStack ha (callRead (b := t.mem.read8) hr))).1
  · intro q hw
    have pr := ha.2.stackPerm q (localStack ha (callWrite (b := t.mem.read8) hw).1)
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩

end Lantern.ARM64.MerkleRoot
