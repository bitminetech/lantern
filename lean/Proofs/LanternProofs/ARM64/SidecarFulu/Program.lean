import LanternReference.SidecarCall
import LanternModels.ARM64.lantern_verify_data_column_sidecarImage
import LanternProofs.ARM64.lantern_get_blob_parameters.Equal
import LanternProofs.ARM64.BaseReward.Program
import LanternProofs.ARM64.SidecarGloas.Witness

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 12000
abbrev contract := fuluSpec
abbrev floatingState := Lantern.ARM64.SidecarGloas.floatingState
abbrev mkEvent := lantern_get_total_active_balance.mkEvent

def words : Preset → Array (BitVec 32)
  | .mainnet => lantern_verify_data_column_sidecar.words0
  | .minimal => lantern_verify_data_column_sidecar.words2

def linked (p : Preset) (base target : BitVec 64) :=
  (words p).set! 22 (blWord (callImm (base + 88#64) target))

abbrev leafWords := lantern_get_blob_parameters.words0

def leaf (e : Env) (c : BitVec 64) (s : State) : Env :=
  { e with
    state := s, base := c, entryOffset := 0, stackBytes := 0,
    textBytes := 4 * leafWords.size, prog := .ofWords c leafWords.toList,
    mkEvent := lantern_get_blob_parameters.mkEv }

structure Match (p : Preset) (e : Env) : Prop where
  offset : e.entryOffset = 0
  mkEvent : e.mkEvent = SidecarFulu.mkEvent
  words : ∃ c, e.prog = .ofWords e.base (linked p e.base c).toList

structure Admit (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  matching : Match a.preset e
  codeSize : e.textBytes = e.prog.code.length
  entry : Admissible (argsList a) 128 (contract.readable m a) (contract.writable m a) e m

structure Layout (e : Env) (a : Args) (c : BitVec 64) : Prop where
  code : e.prog = .ofWords e.base (linked a.preset e.base c).toList
  reach : CallReach (e.base + 88#64) c
  name : e.calleeName c = "lantern_get_blob_parameters"
  loaded : (leaf e c e.state).prog.CodeLoaded e.state.mem
  fits : Fits c.toNat (4*leafWords.size)
  apart : ∀ p, Within c.toNat (4*leafWords.size) p → ¬stack e p ∧ ¬Within a.out 8 p ∧ ¬image e p

def frameBase (e : Env) : Nat := e.state.sp.toNat - 128

def lenSlot (e : Env) : Nat := frameBase e + 104

def flagSlot (e : Env) : Nat := frameBase e + 112
def wrapperPC (e : Env) (off : Nat) : Lantern.Reference.Address := e.base + addr off

def row (e : Env) (off : Nat) (ac : List DataAccess := []) (target : Option (BitVec 64) := none) : Event :=
  ⟨wrapperPC e off, addr (frameBase e), ac, target⟩

theorem slotFits {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : Admit e m a) {k : Nat}
    (hk : k + 8 ≤ 128) : Fits (frameBase e + k) 8 := by
  have hr := ha.entry.stackRoom
  have hv := e.state.sp.isLt
  unfold Fits frameBase at *
  omega

theorem slotInside {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : Admit e m a) {k : Nat}
    (hk : k + 8 ≤ 128) (p : Lantern.Reference.Address) (h : Within (frameBase e + k) 8 p) :
    stack e p := by
  have hr := ha.entry.stackRoom
  unfold stack
  rw [ha.entry.stackBytes]
  unfold Within frameBase at h
  omega

theorem frameAlign {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : Admit e m a) :
    (frameBase e) % 16 = 0 ∧ lenSlot e % 8 = 0 ∧ flagSlot e % 8 = 0 := by
  have hroom := ha.entry.stackRoom
  have hal := ha.entry.spAligned
  unfold lenSlot flagSlot frameBase at *
  omega

theorem within_addr {b n j : Nat} (hfit : Fits b n) (hj : j < n) :
    Within b n (addr (b + j)) := by
  have he : b + j < 2 ^ 64 := by unfold Fits at hfit; omega
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he]
  omega

theorem stateSpAligned {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  unfold State.spAligned
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, h]
  rfl

theorem writePerm64 (mem : Arm64.Memory) (a v : Lantern.Reference.Address) (p : Lantern.Reference.Address) :
    (mem.write64 a v).canWrite p 1 = mem.canWrite p 1 := by
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64]

theorem readPerm64 (mem : Arm64.Memory) (a v : Lantern.Reference.Address) (p : Lantern.Reference.Address)
    (h : mem.canRead p 1 = true) : (mem.write64 a v).canRead p 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, perm_write64,
    Bool.and_true, Bool.and_eq_true] at h ⊢
  have hfree : mem.isLazyFree p = false := by
    cases hs : mem.isLazyFree p
    · rfl
    · rw [hs] at h
      cases h.2
  rw [isLazyFree_write64_false _ _ _ _ hfree]
  exact ⟨h.1, rfl⟩

theorem slotByte (e : Env) {m : Lantern.Reference.Memory} {a : Args} (ha : Admit e m a)
    {k j : Nat} (hk : k + 8 ≤ 128) (hj : j < 8) :
    stack e (addr (frameBase e + k) + addr j) := by
  have hf := slotFits ha hk
  have he : addr (frameBase e + k) + addr j = addr (frameBase e + k + j) := by
    exact (BitVec.ofNat_add _ _).symm
  rw [he]
  exact slotInside ha hk _ (within_addr hf hj)

theorem storeKeepsCode {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (ha : Admit e m a) (hc : e.prog.CodeLoaded s.mem)
    {k : Nat} (hk : k + 8 ≤ 128) (value : Lantern.Reference.Address) :
    e.prog.CodeLoaded (s.mem.write64 (addr (frameBase e + k)) value) := by
  obtain ⟨gap, hg⟩ := ha.matching.words
  have hbase : e.prog.base = e.base := by rw [hg]; rfl
  rw [Arm64.Program.CodeLoaded] at hc ⊢
  refine ⟨hc.1, hc.2.1, fun i hi => ?_⟩
  have h := hc.2.2 i hi
  have hp : image e (e.prog.base + addr i) := by
    rw [hbase]
    have hf := ha.entry.placed
    unfold image Within
    have hsum : e.base.toNat + i < 2^64 := by rw [ha.codeSize] at hf; omega
    have hu : (e.base + addr i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt hsum]
    rw [hu, ha.codeSize]
    omega
  have ho : ¬Within (frameBase e + k) 8 (e.prog.base + addr i) :=
    fun hs => (ha.entry.stackApart _ (slotInside ha hk _ hs)).1 hp
  exact ⟨(read8_write64_outside _ _ (slotFits ha hk) _ _ ho).trans h.1,
    (perm_write64 ..).trans h.2.1, isLazyFree_write64_false _ _ _ _ h.2.2⟩

theorem advancePc (e : Env) (n : Nat) :
    wrapperPC e n + 4#64 = wrapperPC e (n + 4) := by
  unfold wrapperPC addr
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem evalAdd (prog : Program) (s : State) (rd rn : Reg) (v : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .ADD rd rn v false) s =
      (s.writeReg64 rd (s.readReg64 rn + v.setWidth 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
    Bool.false_eq_true, ite_false, BitVec.zeroExtend, addWithCarry64_false_res,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg]

theorem wrapperFetch {e : Env} {p : Preset} (hm : Match p e) {s : State} {off : Nat}
    (hc : e.prog.CodeLoaded s.mem) (hoff : off % 4 = 0) (hind : off / 4 < (words p).size ∧ off ≠ 88)
    (hs : s.pc = wrapperPC e off) :
    e.prog.fetchMem s.mem s.pc = Arm64.decode (words p)[off / 4]! := by
  obtain ⟨c, hg⟩ := hm.words
  have hlt : off / 4 < (linked p e.base c).size := by
    simp only [linked,Array.set!,Array.size_setIfInBounds];exact hind.1
  have hi := hind.2
  have ne : 22 ≠ off / 4 := by omega
  have hw : (linked p e.base c)[off/4] = (words p)[off/4]! := by
    rw [getElem!_pos (words p) (off/4) hind.1]
    simp only [linked,Array.set!]
    rw [Array.getElem_setIfInBounds_ne];exact ne
  have hpc : s.pc = e.base + addr (4*(off/4)) := by
    rw [show 4*(off/4) = off by omega];exact hs
  rw [hg] at hc ⊢
  rw [hpc,fetch_word_at _ _ _ hc ⟨off/4,hlt⟩,hw]

abbrev Prefix (e : Env) (s f : State) (ev : List Event) : Prop :=
  ∀ final tail, DWalk e.prog e.mkEvent 0 f final tail →
    DWalk e.prog e.mkEvent 0 s final (ev ++ tail)

theorem Prefix.append {e : Env} {s t f : State} {pre post : List Event}
    (hp : Prefix e s t pre) (hq : Prefix e t f post) : Prefix e s f (pre ++ post) := by
  intro final tail h
  rw [List.append_assoc]
  exact hp final _ (hq final tail h)

theorem flatOne {e : Env} {p : Preset} {s f : State} {off : Nat} {i : Instr}
    (hm : Match p e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hpc : s.pc = wrapperPC e off) (hal : off % 4 = 0) (hsz : off / 4 < (words p).size ∧ off ≠ 88)
    (hd : Arm64.decode (words p)[off / 4]! = some i)
    (hnr : isReturn i = false) (hdp : isCall i = false) (hv : e.prog.evalInst i s = f) :
    Prefix e s f [e.mkEvent i s] := by
  intro final tail h
  have hfetch : e.prog.fetchMem s.mem s.pc = some i :=
    (wrapperFetch hm hc hal hsz hpc).trans hd
  exact dwalk_flat_step hr hfetch hnr hdp (hv.symm ▸ h)

end Lantern.Proofs.ARM64.SidecarFulu
