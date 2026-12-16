import LanternProofs.ARM64.ValidatorReward.Decode

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

abbrev mkEvent := lantern_get_total_active_balance.mkEvent
abbrev floatingState (s : State) := (s.vregs,s.fpsr)

def own (a : Args) := if early a then 64 else 48
def bound (a : Args) := if early a then 128 else 160

structure Match (a : Args) (e : Env) : Prop where
  offset : e.entryOffset = 0
  mkEvent : e.mkEvent = ValidatorReward.mkEvent
  words : ∃ c r, e.prog = .ofWords e.base (linkedWords (early a) a.preset e.base c r)

structure Admit (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  matching : Match a e
  codeSize : e.textBytes = e.prog.code.length
  entry : Admissible (argsList a) (bound a) (readable m a) (Within a.out 8) e m

def frameBase (e : Env) (a : Args) := e.state.sp.toNat - own a
def tmp (e : Env) (a : Args) := frameBase e a + 40
def wrapperPC (e : Env) (off : Nat) := e.base + addr off

def row (e : Env) (a : Args) (off : Nat) (ac : List DataAccess := []) (target : Option (BitVec 64) := none) : Event :=
  ⟨wrapperPC e off, addr (frameBase e a), ac, target⟩

theorem room {e m a} (h : Admit e m a) :
    frameBase e a + own a = e.state.sp.toNat ∧ 48 ≤ own a ∧ own a ≤ bound a := by
  have enough := h.entry.stackRoom
  unfold frameBase own bound at *
  split <;> split at enough <;> omega

theorem slotFits {e m a} (ha : Admit e m a) {k : Nat} (hk : k + 8 ≤ 48) :
    Fits (frameBase e a + k) 8 := by
  have := room ha
  have := e.state.sp.isLt
  unfold Fits
  omega

theorem slotInside {e m a} (ha : Admit e m a) {k : Nat} (hk : k + 8 ≤ 48)
    (p : Lantern.Reference.Address) (h : Within (frameBase e a + k) 8 p) : stack e p := by
  have := room ha
  unfold stack
  rw [ha.entry.stackBytes]
  unfold Within at h
  omega

theorem frameAlign {e m a} (ha : Admit e m a) :
    frameBase e a % 16 = 0 ∧ tmp e a % 8 = 0 := by
  have := room ha
  have := ha.entry.spAligned
  unfold tmp
  unfold own at *
  cases eq : early a <;> simp only [eq,Bool.false_eq_true,ite_true,ite_false] at * <;> omega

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
    {k j : Nat} (hk : k + 8 ≤ 48) (hj : j < 8) :
    stack e (addr (frameBase e a + k) + addr j) := by
  have hf := slotFits ha hk
  have he : addr (frameBase e a + k) + addr j = addr (frameBase e a + k + j) := by
    exact (BitVec.ofNat_add _ _).symm
  rw [he]
  exact slotInside ha hk _ (within_addr hf hj)

theorem storeKeepsCode {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (ha : Admit e m a) (hc : e.prog.CodeLoaded s.mem)
    {k : Nat} (hk : k + 8 ≤ 48) (value : Lantern.Reference.Address) :
    e.prog.CodeLoaded (s.mem.write64 (addr (frameBase e a + k)) value) := by
  obtain ⟨c,r,hg⟩ := ha.matching.words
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
  have ho : ¬Within (frameBase e a + k) 8 (e.prog.base + addr i) :=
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

abbrev Prefix (e : Env) (s f : State) (ev : List Event) : Prop :=
  ∀ final tail, DWalk e.prog e.mkEvent 0 f final tail →
    DWalk e.prog e.mkEvent 0 s final (ev ++ tail)

theorem Prefix.append {e : Env} {s t f : State} {pre post : List Event}
    (hp : Prefix e s t pre) (hq : Prefix e t f post) : Prefix e s f (pre ++ post) := by
  intro final tail h
  rw [List.append_assoc]
  exact hp final _ (hq final tail h)


theorem fetch {e : Env} {a : Args} {s : State} {off : Nat} {i : Instr}
    (hm : Match a e) (hc : e.prog.CodeLoaded s.mem) (hpc : s.pc = wrapperPC e off)
    (hal : off % 4 = 0) (sz : off / 4 < count (early a) a.preset)
    (hd : ∀ b c r, decode ((linkedArr (early a) a.preset b c r)[off/4]'(by
      rw [callerLinkedArr_size];exact sz)) = some i) :
    e.prog.fetchMem s.mem s.pc = some i := by
  obtain ⟨c,r,code⟩ := hm.words
  rw [hpc,wrapperPC,show off = 4*(off/4) by omega]
  exact caller_fetchAt code ⟨_,sz⟩ s.mem (code ▸ hc) i (hd _ _ _)

theorem flatOne {e : Env} {a : Args} {s f : State} {off : Nat} {i : Instr}
    (hm : Match a e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hpc : s.pc = wrapperPC e off) (hal : off % 4 = 0) (sz : off / 4 < count (early a) a.preset)
    (hd : ∀ b c r, decode ((linkedArr (early a) a.preset b c r)[off/4]'(by
      rw [callerLinkedArr_size];exact sz)) = some i)
    (hnr : isReturn i = false) (hdp : isCall i = false) (hv : e.prog.evalInst i s = f) :
    Prefix e s f [e.mkEvent i s] := by
  intro final tail h
  exact dwalk_flat_step hr (fetch hm hc hpc hal sz hd) hnr hdp (hv.symm ▸ h)

end Lantern.Proofs.ARM64.ValidatorReward
