import LanternProofs.ARM64.ForkDataRoot.Prepare

namespace Lantern.ARM64.ForkDataRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

theorem Transfer.admissible (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity)
    (h : Transfer e m a t) :
    Lantern.ARM64.lantern_sr_hash.machine.admissible (tailEnv e t) t.mem.read8 (pair a) := by
  have room := ha.1.space
  have fit := ha.2.placed
  have text : shaOffset e + 896 = e.textBytes := by unfold shaOffset at *;omega
  have loc : (shaAddress e).toNat = e.base.toNat + shaOffset e := by
    rw [shaAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : shaOffset e < 2^64),Nat.mod_eq_of_lt (by omega)]
  have live : (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded t.mem := by
    apply h.stable.keep (prog := Crypto.ARM64.Imported.program (shaAddress e)) ha.1.tail.2.2.2.2.2.1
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
  have fx : fixEnv (tailEnv e t) := by
    obtain ⟨x,_,y,z,d,_,j⟩ := ha.1.tail
    exact ⟨x,rfl,y,z,d,live,j⟩
  have same (q : Reference.Address) : stack (tailEnv e t) q ↔ stack e q := by
    simp only [stack,tailEnv,h.sp]
  have sep (q : Reference.Address) (hq : stack (tailEnv e t) q) := ha.2.stackApart q ((same q).mp hq)
  refine ⟨Lantern.ARM64.lantern_sr_hash.bodyChecked,fx,imageLoaded,ha.2.placed,h.running,
    ?_,fun _ => rfl,show 4 ≤ 8 by decide,?_,?_,?_,ha.2.stackBytes,?_,?_,?_,?_,?_,?_⟩
  · change t.pc = e.base + 0#64
    rw [h.pc,BitVec.add_zero]
  · intro i hi
    have ih : i < 4 := hi
    have four : get t 3 = addr a.out := (h.saved 3 (by decide) (by decide) (by decide)).trans
      (ha.2.argRegs 3 (by simp [argsList]))
    match i with
    | 0 => exact h.first
    | 1 => exact h.count
    | 2 => exact h.header
    | 3 => exact four
    | _+4 => omega
  · intro v hv
    have w := he.workFit
    have o := he.outFit
    unfold Fits at *
    unfold required at space
    change v ∈ [a.work+32,a.work+96,a.work+8,a.out] at hv
    simp at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  · change t.sp.toNat % 16 = 0
    rw [h.sp];exact ha.2.spAligned
  · change 432 ≤ t.sp.toNat
    rw [h.sp];exact ha.2.stackRoom
  · intro q hq
    have hh := sep q hq
    exact ⟨hh.1,fun r => hh.2.1 (tailRead (b := t.mem.read8) space q r),fun w => hh.2.2 (tailWrite (b := t.mem.read8) space q w)⟩
  · exact fun q hw => ha.2.dataApart q (tailWrite (b := t.mem.read8) space q hw)
  · intro q hq
    have pr := ha.2.stackPerm q ((same q).mp hq)
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩
  · exact fun q hr => h.stable.read (ha.2.readPerm q (tailRead (b := t.mem.read8) space q hr))
  · intro q hw
    have pr := ha.2.writePerm q (tailWrite (b := t.mem.read8) space q hw)
    exact ⟨h.stable.read pr.1,h.stable.write pr.2⟩

abbrev Walk (e : Env) (f : State) (l : List Event) :=
  DWalk e.prog e.mkEvent 0 e.state f l

theorem Transfer.tail (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity)
    (h : Transfer e m a t) :
    ∃ f l, Walk (tailEnv e t) f l ∧
      SrHash.spec.Guarantees .arm64 Lantern.ARM64.lantern_sr_hash.stepBound
        (stack (tailEnv e t)) t.mem.read8 (pair a) (project (tailEnv e t) f l) ∧
      Returned e f ∧ platform f = platform e.state := by
  obtain ⟨⟨f,run,l,w,rfl⟩,all⟩ := Lantern.ARM64.lantern_sr_hash.equal (tailEnv e t)
    t.mem.read8 (pair a) (tailEntry he space h.payload) (h.admissible he ha space)
  obtain ⟨g,⟨⟨pc,sp,saved,x18⟩,fp⟩⟩ := all f _ ⟨l,w,rfl⟩
  exact ⟨f,l,w,g,⟨pc.trans (h.saved 30 (by decide) (by decide) (by decide)),sp.trans h.sp,
    fun k lo hi => (saved k lo hi).trans (h.saved k (by omega) (by omega) (by omega)),
    x18.trans (h.saved 18 (by decide) (by decide) (by decide))⟩,
    Eq.trans (show platform f = platform t from fp) h.fp⟩

theorem Transfer.samePublic {e' : Env} {n : Reference.Memory} {t' : State}
    (h : Transfer e m a t) (h' : Transfer e' n a t') (pub : SamePublic e e') :
    SamePublic (tailEnv e t) (tailEnv e' t') := by
  obtain ⟨base,text,_,bound,_,sp,regs⟩ := pub
  refine ⟨base,text,rfl,bound,h.pc.trans (base.trans h'.pc.symm),h.sp.trans (sp.trans h'.sp.symm),?_⟩
  intro j hj
  change get t j = get t' j
  match j with
  | 0 => exact h.first.trans h'.first.symm
  | 1 => exact h.count.trans h'.count.symm
  | 2 => exact h.header.trans h'.header.symm
  | k+3 =>
    exact (h.saved _ (by omega) (by omega) (by omega)).trans
      ((regs _ hj).trans (h'.saved _ (by omega) (by omega) (by omega)).symm)

end Lantern.ARM64.ForkDataRoot
