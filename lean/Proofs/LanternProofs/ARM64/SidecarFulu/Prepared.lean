import LanternProofs.ARM64.SidecarFulu.Buffer

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false


variable {e : Env} {a : Args} {m : Lantern.Reference.Memory}
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (get r put getPutSame getPutOther getNext getPc regOp cmpStep subC subZ movZ movZStep)
open Lantern.ARM64.SidecarGloas (field loadField getPS apartReg)

private theorem disjointApart {a b n k : Nat} (ha : Fits a n) (hb : Fits b k)
    (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p, Within a n p → Within b k p → False) : Apart a n b k := by
  unfold Apart
  by_cases hle : a ≤ b
  · left
    by_cases hr : a + n ≤ b
    · exact hr
    · exact (h (addr b) (by
        unfold Within
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hb; omega)]
        omega) (by simpa using within_addr hb (j := 0) hk)).elim
  · right
    by_cases hr : b + k ≤ a
    · exact hr
    · exact (h (addr a) (by simpa using within_addr ha (j := 0) hn) (by
        unfold Within
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ha; omega)]
        omega)).elim


abbrev tmp (e : Env) := frameBase e + 96
abbrev inputs (e : Env) (a : Args) := params a (tmp e)

structure Prepared (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) : Prop where
  sp : s.sp = addr (frameBase e)
  running : s.status = .Running
  mem : Buffer e m a 0 s.mem
  arg0 : get s 0 = addr (tmp e)
  arg1 : get s 1 = addr a.source
  arg2 : get s 2 = addr (tmp e+8)
  ep : u64At s.mem.read8 (tmp e) = epoch m a

variable {s : State} {c : BitVec 64}

theorem slotArea (ha : Admit e m a) {p} (hp : Within (tmp e) 24 p) : stack e p := by
  unfold stack
  rw [ha.entry.stackBytes]
  unfold Within tmp frameBase at hp
  have := ha.entry.stackRoom
  omega

theorem configRead (hf : a.era = .fulu) {q} (h : Within a.source GetBlobParameters.configSize q) :
    readable m a q := .inr (by rw [sourceSize hf];exact h)

theorem Prepared.scheduleEq (b : Prepared e m a s) (ha : Admit e m a)
    (he : Entry m a) (hf : a.era = .fulu) : SameSchedule m s.mem.read8 a.source := by
  apply schedule he hf
  intro q h
  have rd : readable m a q := configRead (m := m) hf h
  apply Eq.symm
  apply b.mem.same _ (fun hs => (ha.entry.stackApart q hs).2.1 rd)
  have apart := he.sourceApart
  rw [sourceSize hf] at apart
  unfold Apart at apart
  unfold Within at *
  omega

theorem Prepared.enter (b : Prepared e m a s) (ha : Admit e m a)
    (he : Entry m a) (hf : a.era = .fulu) :
    GetBlobParameters.entry s.mem.read8 (inputs e a) := by
  have source := he.sourceFit
  rw [sourceSize hf] at source
  have fit : Fits (tmp e) 24 := by
    have := slotFits ha (k := 112) (by decide)
    unfold Fits tmp at *
    omega
  have aligned : tmp e % 8 = 0 := by have := (frameAlign ha).1;unfold tmp;omega
  apply VerifyDataColumnSidecar.enter he hf (b.scheduleEq ha he hf) aligned fit
  apply disjointApart fit source (by decide) (by decide)
  exact fun q h hq => (ha.entry.stackApart q (slotArea ha h)).2.1 (configRead (m := m) hf hq)

theorem Prepared.admissible (b : Prepared e m a s) (ha : Admit e m a) (l : Layout e a c)
    (he : Entry m a) (hf : a.era = .fulu) (pc : s.pc = c) :
    Admissible (GetBlobParameters.argsList (inputs e a)) 0
      (GetBlobParameters.readable s.mem.read8 (inputs e a))
      (GetBlobParameters.writable s.mem.read8 (inputs e a)) (leaf e c s) s.mem.read8 := by
  have h := b.mem.frame
  have wr : ∀ q, Within (tmp e+8) 16 q → stack e q := by
    intro q hq;apply slotArea ha;unfold Within at *;omega
  have no : ∀ q, ¬stack (leaf e c s) q := by
    intro q;unfold stack leaf;simp
  have fe := b.enter ha he hf
  obtain ⟨_,ft,_,fs,_,fo,_⟩ := fe
  change Fits (tmp e) 8 at ft
  change Fits a.source GetBlobParameters.configSize at fs
  change Fits (tmp e+8) 16 at fo
  refine { loaded := ?_, placed := l.fits, running := b.running, pc := ?_, memory := fun _ => rfl,
           argCount := by simp [GetBlobParameters.argsList], argRegs := ?_, argFit := ?_,
           spAligned := ?_, stackBytes := rfl, stackRoom := Nat.zero_le _,
           stackApart := fun p hp => (no p hp).elim, dataApart := ?_,
           stackPerm := fun p hp => (no p hp).elim, readPerm := ?_, writePerm := ?_ }
  · apply BaseReward.codeLoaded_of_mem_eq (prog := (leaf e c e.state).prog) l.loaded _ h.perm h.lazy
    intro i hi
    change i < (Program.ofWords c leafWords.toList).code.length at hi
    rw [ofWords_code_length, Array.length_toList] at hi
    have inside := within_addr l.fits hi
    unfold addr at inside
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat] at inside
    have safe := l.apart _ inside
    exact (b.mem.same _ safe.1 safe.2.1).trans (ha.entry.memory _).symm
  · change s.pc = c + 0#64;rw [pc,BitVec.add_zero]
  · intro i hi;change i < 3 at hi
    have hh : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hh with rfl|rfl|rfl
    · exact b.arg0
    · exact b.arg1
    · exact b.arg2
  · intro x hx
    simp only [GetBlobParameters.argsList,inputs,params,List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold Fits GetBlobParameters.configSize at *
    omega
  · change s.sp.toNat % 16 = 0
    have fit := slotFits ha (k := 0) (by decide)
    unfold Fits at fit
    rw [b.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : frameBase e < 2^64)]
    exact (frameAlign ha).1
  · exact fun q hq hq' => (l.apart _ hq').1 (wr _ hq)
  · intro q hq
    apply h.readPerm
    rcases hq with hq|hq
    · exact (ha.entry.stackPerm q (slotInside ha (k := 96) (by decide) q hq)).1
    · exact ha.entry.readPerm q (configRead (m := m) hf hq)
  · intro q hq
    have perm := ha.entry.stackPerm q (wr q hq)
    exact ⟨h.readPerm _ perm.1,h.writePerm _ perm.2⟩

end Lantern.Proofs.ARM64.SidecarFulu
