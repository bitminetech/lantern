import LanternProofs.ARM64.lantern_zero_deltas.Execution
import LanternProofs.ARM64.lantern_seen_size.Execution

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_zero_deltas
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev spec := Lantern.Reference.ZeroDeltas.spec
abbrev frame (e : Env) := e.state.sp - 32#64
abbrev r (n : Nat) := argReg n
abbrev reg (s : State) (n : Nat) := s.readReg64 (r n)
abbrev put (s : State) (n : Nat) (v : BitVec 64) := s.writeReg64 (r n) v
abbrev pc (e : Env) (i : Nat) := e.base + addr (4 * i)
abbrev inst (e : Env) (c : BitVec 64) (i : Nat) := (insts (callImm e.base c))[i]!
abbrev Admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) 32 (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args :=
  { Contract.machine spec argsList (fun e => ∃ c, Match e c) with
    returned := fun e f => Returned e f ∧ (f.vregs, f.fpsr) = (e.state.vregs, e.state.fpsr)
    samePublic := fun e e' => SamePublic e e' ∧
      ∀ c c', Match e c → Match e' c' → c = c' }

theorem fetch (e : Env) {c : BitVec 64} (hm : Match e c) {s : State}
    (hl : e.prog.CodeLoaded s.mem) (i : Fin 23) (hp : s.pc = pc e i) :
    e.prog.fetchMem s.mem s.pc = some (inst e c i) := by
  rw [hm.image] at hl ⊢
  rw [hp, fetch_word_at _ _ _ hl ⟨i.val, i.isLt⟩]
  have h := decoded (callImm e.base c) i.val i.isLt
  rw [getElem!_pos (linkedWords (callImm e.base c)) i.val (show i.val < (linkedWords (callImm e.base c)).size from i.isLt)] at h
  exact h

theorem codeFetchIndependent (b b' : BitVec 64) (xs ys : List (BitVec 32)) (m : Arm64.Memory) (p : BitVec 64) :
    (Arm64.Program.ofWords b xs).fetchMem m p = (Arm64.Program.ofWords b' ys).fetchMem m p := by
  rfl

theorem leafWalkLift (e : Env) {c : BitVec 64} (hm : Match e c)
    {s t : State} {events : List Event} {d : Nat}
    (walk : DWalk (Arm64.Program.ofWords c calleeWords.toList) mkEvent d s t events)
    {u : State} {suffix : List Event} (next : DWalk e.prog e.mkEvent 0 t u suffix) :
    DWalk e.prog e.mkEvent (d + 1) s u (events ++ suffix) := by
  rw [hm.image, hm.event] at next ⊢
  induction walk generalizing u suffix with
  | @last s i hs hf hret _ =>
    apply DWalk.step hs (by rwa [codeFetchIndependent]) (by intro h; omega)
    rw [depthAfter_ret _ hret]
    exact next
  | @step d s t i events hs hf hinner _ ih =>
    apply DWalk.step hs (by rwa [codeFetchIndependent]) (by intro h; omega)
    rw [depthAfter_shift _ _ _ hinner]
    exact ih next

theorem frameNat (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) : (frame e).toNat = e.state.sp.toNat - 32 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr ha.stackRoom)

theorem frameByte (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) (n : Nat) (hn : n < 32) :
    stack e (frame e + addr n) := by
  have hs := frameNat e m a ha
  have hl := e.state.sp.isLt
  have hr := ha.stackRoom
  unfold stack
  rw [ha.stackBytes, BitVec.toNat_add, hs]
  have hnat : (addr n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [hnat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem frameCanWrite (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) (n : Nat) (hn : n + 8 ≤ 32) :
    e.state.mem.canWrite (frame e + addr n) 8 = true := by
  apply canWrite8_of_canWrite1
  intro i hi
  change e.state.mem.canWrite (frame e + BitVec.ofNat 64 n + BitVec.ofNat 64 i) 1 = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (ha.stackPerm _ (frameByte e m a ha (n+i) (by omega))).2

theorem spAligned (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) : e.state.spAligned = true := by
  unfold State.spAligned
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  change (e.state.sp.toNat &&& 15) = 0
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact ha.spAligned

def frameMem (e : Env) : Arm64.Memory :=
  (e.state.mem.write64 (frame e) (reg e.state 29)).write64 (frame e + 8) (reg e.state 30)

def savedFrame (e : Env) : State :=
  ((e.state.setMem (frameMem e)).writeReg64 .sp (frame e)).advancePC

theorem saveFrameStep (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) (c : BitVec 64) :
    e.prog.evalInst (inst e c 0) e.state = savedFrame e := by
  have h0 := frameCanWrite e m a ha 0 (by decide)
  have h8 := frameCanWrite e m a ha 8 (by decide)
  have h0' : e.state.mem.canWrite (e.state.sp + 0xffffffffffffffe0#64) 8 = true := by
    simpa [frame, BitVec.sub_eq_add_neg, addr] using h0
  have h8' : e.state.mem.canWrite (e.state.sp + 0xffffffffffffffe0#64 + 8#64) 8 = true := by
    simpa [frame, BitVec.sub_eq_add_neg, addr] using h8
  have hsp := spAligned e m a ha
  change e.prog.evalInst (.stp .W64 (r 29) (r 30) (.PreIndex .sp (-32))) e.state = _
  simp [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, MemWidth.bytes, savedFrame, frameMem,
    frame, BitVec.sub_eq_add_neg, hsp, show (-32 : BitVec 64) = 0xffffffffffffffe0#64 from rfl,
    h0', h8', r, argReg, reg, State.readReg, State.writeReg, Arm64.Memory.writeSized]

end Lantern.Proofs.ARM64.lantern_zero_deltas
