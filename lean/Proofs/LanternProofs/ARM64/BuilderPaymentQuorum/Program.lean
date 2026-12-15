import LanternReference.QuorumCall
import LanternModels.ARM64.lantern_get_builder_payment_quorum_thresholdImage
import LanternProofs.ARM64.lantern_get_total_active_balance.Control

namespace Lantern.Proofs.ARM64.BuilderPaymentQuorum

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BuilderPaymentQuorum Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  36 + lantern_get_total_active_balance.stepBound m a

abbrev mkEvent := lantern_get_total_active_balance.mkEvent

def words : Preset → Array (BitVec 32)
  | .mainnet => Lantern.Models.ARM64.lantern_get_builder_payment_quorum_threshold.words0
  | .minimal => Lantern.Models.ARM64.lantern_get_builder_payment_quorum_threshold.words1

def linkedWords (k : Preset) (base cBase : BitVec 64) :=
  ((words k).set! 9 (blWord (callImm (base + 36#64) cBase))).toList

structure Site where
  callee : BitVec 64
  epoch : BitVec 64
  slot : BitVec 64
  preset : Preset

def Site.extent (site : Site) := 4 * (lantern_get_total_active_balance.presetWords site.preset).size

def child (e : Contract.Env) (l : Site) (s : Arm64.State) : Contract.Env :=
  { e with
    state := s
    base := l.callee
    textBytes := l.extent
    prog := Arm64.Program.ofWords l.callee (lantern_get_total_active_balance.linkedWords l.preset l.callee l.epoch)
    entryOffset := 0
    stackBytes := 64
    mkEvent := mkEvent }

structure Layout (k : Preset) (e : Contract.Env) (a : Args) (l : Site) : Prop where
  chosen : k = a.preset
  preset : l.preset = a.preset
  text : e.textBytes = 144
  entry : e.entryOffset = 0
  events : e.mkEvent = mkEvent
  code : e.prog = Arm64.Program.ofWords e.base (linkedWords k e.base l.callee)
  reach : CallReach (e.base + 36#64) l.callee
  name : e.calleeName l.callee = "lantern_get_total_active_balance"
  loaded : (child e l e.state).prog.CodeLoaded e.state.mem
  fits : Fits l.callee.toNat l.extent
  current : CallReach (l.callee + 20#64) l.epoch
  atSlot : CallReach (l.epoch + 12#64) l.slot
  n1 : e.calleeName l.epoch = "lantern_get_current_epoch"
  n3 : e.calleeName l.slot = "lantern_compute_epoch_at_slot"
  l1 : (Arm64.Program.ofWords l.epoch (lantern_get_total_active_balance.c1LinkedArr l.epoch l.slot).toList).CodeLoaded e.state.mem
  l3 : (Arm64.Program.ofWords l.slot (lantern_get_total_active_balance.c3Words l.preset).toList).CodeLoaded e.state.mem
  fit1 : Fits l.epoch.toNat 24
  fit3 : Fits l.slot.toNat 20
  sep1 : Apart l.callee.toNat l.extent l.epoch.toNat 24
  sep3 : Apart l.callee.toNat l.extent l.slot.toNat 20
  sep13 : Apart l.epoch.toNat 24 l.slot.toNat 20
  images : ∀ p, Within l.callee.toNat l.extent p ∨ Within l.epoch.toNat 24 p ∨
      Within l.slot.toNat 20 p → ¬stack e p ∧ ¬Within a.out 8 p ∧ ¬image e p
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : ∀ p, Within a.state a.stateBytes p → e.state.mem.canRead p 1 = true
  scratch : ∀ p, Within a.scratch a.scratchBytes p →
    e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true

abbrev Valid (_k : Preset) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) 176 (readable m a) (Within a.out 8) e m

abbrev i0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-112#64))
abbrev i1  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
abbrev i2 : Instr := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)
abbrev i3 : Instr := .stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)
abbrev i4 : Instr := .stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)
abbrev i5 : Instr := .stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)
abbrev i6 : Instr := .stp .W64 (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)

abbrev i7 : Instr := .logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 2#5) .LSL 0
abbrev i8 : Instr := .addSubImm .W64 .ADD (.gpr 2#5) .sp 96#12 false
abbrev i10 : Instr := .cbz .W64 true (.gpr 0#5) 44
abbrev i11 : Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 96#64)
abbrev i12 (p : Preset) : Instr :=
  .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) (if p = .mainnet then 5 else 3) 63
abbrev i13 : Instr := .moveWide .W64 .MOVZ (.gpr 10#5) 6 0
abbrev i14 : Instr := .dataProc3 .W64 .UMULH (.gpr 11#5) (.gpr 9#5) (.gpr 10#5) .xzr
abbrev i15 : Instr := .cbz .W64 true (.gpr 11#5) 52
abbrev i16 : Instr := .dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .xzr
abbrev i17 : Instr := .moveWide .W64 .MOVZ (.gpr 10#5) 10 0
abbrev i18 : Instr := .dataProc2 .W64 .UDIV (.gpr 9#5) (.gpr 9#5) (.gpr 10#5)
abbrev i19 : Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 19#5) 0#64)
abbrev i20 : Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
abbrev i21 : Instr := .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)
abbrev i22 : Instr := .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)
abbrev i23 : Instr := .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)
abbrev i24 : Instr := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)
abbrev i25 : Instr := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)
abbrev i26 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 112#64)
abbrev i27 : Arm64.Instr := .ret (.gpr 30#5)

abbrev i28 : Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0

theorem bv64_sub112_toNat (sp : BitVec 64) (h : 112 ≤ sp.toNat) :
    (sp - 112#64).toNat = sp.toNat - 112 := by bv_omega
theorem bv64_sub16_toNat (sp : BitVec 64) (h : 112 ≤ sp.toNat) :
    (sp - 16#64).toNat = sp.toNat - 16 := by bv_omega
theorem bv64_sub_toNat (sp : BitVec 64) (n : Nat) (hn : n ≤ 112) (h : 112 ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by bv_omega

theorem bv64_sub_add_j (x : BitVec 64) (a b c j : Nat) (h : b + c = a) :
    x - BitVec.ofNat 64 b + BitVec.ofNat 64 j = x - BitVec.ofNat 64 a + BitVec.ofNat 64 (c + j) := by
  have h1 : BitVec.ofNat 64 (c + j) = BitVec.ofNat 64 c + BitVec.ofNat 64 j := by bv_omega
  have h2 : x - BitVec.ofNat 64 a + BitVec.ofNat 64 c = x - BitVec.ofNat 64 b := by
    subst h; simp [BitVec.ofNat_add]; bv_omega
  rw [h1, ← BitVec.add_assoc, h2]

theorem bv64_sub112_add_j_toNat (sp : BitVec 64) (h : 112 ≤ sp.toNat) (j : Nat) (hj : j < 112) :
    (sp - 112#64 + BitVec.ofNat 64 j).toNat = sp.toNat - 112 + j := by bv_omega

theorem bv64_sub112_sub_self (sp : BitVec 64) : (sp - (sp - 112#64)).toNat = 112 := by bv_omega
theorem bv64_sub_self (sp : BitVec 64) : (sp - sp).toNat = 0 := by bv_omega

theorem bv64_add_add (base a b c : BitVec 64) (h : a + b = c) :
    base + a + b = base + c := by
  rw [BitVec.add_assoc, h]

theorem bv64_sub112_aligned (sp : BitVec 64) (h112 : 112 ≤ sp.toNat) (hal : sp.toNat % 16 = 0) :
    ((sp - 112#64) &&& 15#64 == 0#64) = true := by
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, bv64_sub112_toNat sp h112]
  change (sp.toNat - 112) % 16 = 0
  omega

theorem bv64_sub16_aligned8 (sp : BitVec 64) (h112 : 112 ≤ sp.toNat) (hal : sp.toNat % 16 = 0) :
    (sp - 16#64).toNat % 8 = 0 := by
  rw [bv64_sub16_toNat sp h112]; omega

theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

theorem pc_step (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (4 * i) + 4#64 = base + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc]
  apply congrArg (base + ·)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem pc_jump (base : BitVec 64) (lb j : Nat) :
    base + BitVec.ofNat 64 (4 * lb) + BitVec.ofNat 64 (4 * j) =
      base + BitVec.ofNat 64 (4 * (lb + j)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem pc_loop_back (base : BitVec 64) (lb : Nat) (_hlb : lb ≤ 10) :
    base + BitVec.ofNat 64 (4 * (lb + 8)) + 0xffffffffffffffe0#64 =
      base + BitVec.ofNat 64 (4 * lb) := by
  have h1 : BitVec.ofNat 64 (4 * (lb + 8)) = BitVec.ofNat 64 (4 * lb) + 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h2 : (32#64 : BitVec 64) + 0xffffffffffffffe0#64 = 0#64 := by decide
  rw [BitVec.add_assoc, h1, BitVec.add_assoc, h2, BitVec.add_zero]

theorem blWord_top (imm : BitVec 26) :
    blWord imm &&& 0xfc000000#32 = 0x94000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [blWord, BitVec.getLsbD_and, BitVec.getLsbD_append]
  have hsplit : k < 26 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hsplit with hlt | rfl | rfl | rfl | rfl | rfl | rfl
  · have hf : (0xfc000000#32 : BitVec 32).getLsbD k = false := by
      revert hlt; revert k; decide
    have hf2 : (0x94000000#32 : BitVec 32).getLsbD k = false := by
      revert hlt; revert k; decide
    rw [hf, hf2, Bool.and_false]
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide

theorem blWord_mask_ne (imm : BitVec 26) (mask val : BitVec 32)
    (h : ((0x94000000#32 &&& (mask &&& 0xfc000000#32)) == (val &&& (mask &&& 0xfc000000#32))) = false) :
    (blWord imm &&& mask == val) = false := by
  apply Bool.eq_false_iff.mpr
  intro heq
  have h1 := congrArg (· &&& (mask &&& 0xfc000000#32)) (beq_iff_eq.mp heq)
  have h2 : (blWord imm &&& mask) &&& (mask &&& 0xfc000000#32) =
      (blWord imm &&& 0xfc000000#32) &&& (mask &&& 0xfc000000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro k _
    simp [BitVec.getLsbD_and, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  rw [h2, blWord_top] at h1
  exact Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr h1))

theorem decode_blWord (imm : BitVec 26) :
    decode (blWord imm) = some (.bl ((imm.signExtend 64) <<< 2)) := by
  have hget31 : (blWord imm).getLsbD 31 = true := by
    simp only [blWord, BitVec.getLsbD_append]
    rw [ite_eq_right (fun h => absurd h (by omega))]
    decide
  have hextr : (blWord imm).extractLsb' 0 26 = imm := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [blWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hk]
  have htop : (blWord imm &&& 0x7c000000#32 == 0x14000000#32) = true := by
    apply beq_iff_eq.mpr
    have h1 := congrArg (· &&& 0x7c000000#32) (blWord_top imm)
    have h2 : (blWord imm &&& 0xfc000000#32) &&& 0x7c000000#32 = blWord imm &&& 0x7c000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and]
      have hmask : ∀ j : Nat, j < 32 →
          ((0xfc000000#32 : BitVec 32).getLsbD j && (0x7c000000#32 : BitVec 32).getLsbD j) =
            (0x7c000000#32 : BitVec 32).getLsbD j := by decide
      rw [Bool.and_assoc, hmask k hk]
    rw [h2] at h1
    exact h1.trans (by decide)
  have h6 := blWord_mask_ne imm 0xffffffff#32 0xd503201f#32 (by decide)
  have h11 := blWord_mask_ne imm 0xffe0001f#32 0xd4000001#32 (by decide)
  have h12 := blWord_mask_ne imm 0xffe0001f#32 0xd4200000#32 (by decide)
  have h13 := blWord_mask_ne imm 0xfffff01f#32 0xd503201f#32 (by decide)
  have h14 : (blWord imm &&& 0xffff0000#32 == 0#32 && blWord imm != 0#32) = false := by
    rw [blWord_mask_ne imm 0xffff0000#32 0#32 (by decide), Bool.false_and]
  have h15 := blWord_mask_ne imm 0xffffffe0#32 0xd50b7420#32 (by decide)
  have h16 := blWord_mask_ne imm 0x1f000000#32 0x10000000#32 (by decide)
  have h17 := blWord_mask_ne imm 0x1f800000#32 0x11000000#32 (by decide)
  have h18 := blWord_mask_ne imm 0x1f800000#32 0x12000000#32 (by decide)
  have h19 := blWord_mask_ne imm 0x1f800000#32 0x12800000#32 (by decide)
  have h20 := blWord_mask_ne imm 0x1f800000#32 0x13000000#32 (by decide)
  have h21 := blWord_mask_ne imm 0x7f800000#32 0x13800000#32 (by decide)
  have h00 : (blWord imm == 0xd503201f#32) = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have h0' := congrArg (· &&& 0xffffffff#32) (beq_iff_eq.mp heq)
    have : (blWord imm &&& 0xffffffff#32 == 0xd503201f#32) = true := beq_iff_eq.mpr (by simpa using h0')
    rw [h6] at this; exact Bool.false_ne_true this
  unfold decode
  simp only [htop, h00, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, Bool.false_eq_true, ↓reduceIte, hget31, hextr]

theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

theorem dwalk_compose_call {base1 base2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event} {f_final : Arm64.State} {evs_after : List Event} :
    ∀ {d : Nat} {s t : Arm64.State} {evs : List Event} {k : Nat},
      1 ≤ k →
      DWalk (Arm64.Program.ofWords base1 w1) mkEv d s t evs →
      DWalk (Arm64.Program.ofWords base2 w2) mkEv (k - 1) t f_final evs_after →
      DWalk (Arm64.Program.ofWords base2 w2) mkEv (d + k) s f_final (evs ++ evs_after)
  | _, s, _, _, k, hk, .last hrun hfetch hisret _, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    dsimp only [List.singleton_append]
    refine .step hrun hfetch2 (fun h => by omega) ?_
    rw [depthAfter_ret (0 + k) hisret, heval]
    simpa [Nat.zero_add] using hafter
  | d, s, t, _, k, hk, .step hrun hfetch hinner hrest, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    dsimp only [List.cons_append]
    refine .step hrun hfetch2 (fun h => by omega) ?_
    rw [depthAfter_shift _ d k hinner, heval]
    exact dwalk_compose_call hk hrest hafter

theorem dwalk_flat_step_state {P : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s t f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : P.fetchMem s.mem s.pc = some i)
    (hnr : isReturn i = false) (hnc : isCall i = false)
    (ht : t = P.evalInst i s) (hrest : DWalk P mkEv 0 t f evs) :
    DWalk P mkEv 0 s f (mkEv i s :: evs) :=
  dwalk_flat_step hrun hfetch hnr hnc (ht ▸ hrest)

theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (a : BitVec 64) (n : Nat) :
    m1.canRead a n = true → m2.canRead a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  have hallL : ∀ (base : BitVec 64) (k : Nat),
      m1.allNoLazyFree base k = true → m2.allNoLazyFree base k = true := by
    intro base k h1
    induction k generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
      exact ⟨hl base h1.1, ih (base + 1#64) h1.2⟩
  intro h1
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h1 ⊢
  exact ⟨(hall _ _ _).trans h1.1, hallL a n h1.2⟩

theorem canWrite_of_perm_eq {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p) (a : BitVec 64) (n : Nat) :
    m2.canWrite a n = m1.canWrite a n := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  simp [Arm64.Memory.canWrite, hall]

theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (hcl : prog.CodeLoaded m1)
    (hread : ∀ i < prog.code.length, m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hperm : ∀ p, m2.perm p = m1.perm p)
    (hlazy : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  unfold Arm64.Program.CodeLoaded at hcl ⊢
  rcases hcl with ⟨hb, hn, hbytes⟩
  refine ⟨hb, hn, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨(hread i hi).trans hr, (hperm _).trans hp, hlazy _ hl⟩

theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (hne : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p := by
  rw [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hne 7 (by omega)),
      read8_write8_ne _ _ (hne 6 (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega)),
      read8_write8_ne _ _ (hne 4 (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega)),
      read8_write8_ne _ _ (hne 2 (by omega)),
      read8_write8_ne _ _ (hne 1 (by omega)),
      read8_write8_ne _ _ (hne 0 (by omega))]

theorem pack_extractLsb8 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.sub_sub]
  have hk_split : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases hk_split with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show k - 16 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show k - 24 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show k - 32 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show ¬(k - 32 < 8) by omega, show k - 40 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show ¬(k - 32 < 8) by omega, show ¬(k - 40 < 8) by omega,
      show k - 48 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show ¬(k - 32 < 8) by omega, show ¬(k - 40 < 8) by omega,
      show ¬(k - 48 < 8) by omega, show k - 56 < 8 by omega]; congr 1; omega

theorem u64At_eq_of_agree {m1 m2 : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  simp only [u64At, readLE, byteAt]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem read8_write64_byte_bv (m : Arm64.Memory) (a v : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hne : ∀ k < 8, k ≠ j → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
    intro k hk hkj heq; apply hkj; bv_omega
  simp only [Arm64.Memory.write64]
  have h07 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h07 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega) (by omega)), read8_write8_ne _ _ (hne 2 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 1 (by omega) (by omega))]
    simpa [BitVec.add_zero] using read8_write8_eq (m) a (v.extractLsb' 0 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega) (by omega)), read8_write8_ne _ _ (hne 2 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 1#64) (v.extractLsb' 8 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 2#64) (v.extractLsb' 16 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 3#64) (v.extractLsb' 24 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 4#64) (v.extractLsb' 32 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 5#64) (v.extractLsb' 40 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 6#64) (v.extractLsb' 48 8)
  · exact read8_write8_eq _ (a + 7#64) (v.extractLsb' 56 8)

theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64
  dsimp only
  have hb (j : Nat) (hj : j < 8) := read8_write64_byte_bv m a v j hj
  have h0 : (m.write64 a v).read8 (a + 0#64) = v.extractLsb' 0 8 := by
    simpa [BitVec.add_zero] using hb 0 (by omega)
  have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega); have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact pack_extractLsb8 v

theorem read64_of_holdsU64 (m : Arm64.Memory) (a v : Nat)
    (_hfit : Fits a 8) (hv : v < 2 ^ 64) (hu : HoldsU64 m.read8 a v) :
    m.read64 (addr a) = BitVec.ofNat 64 v := by
  have hadd (j : Nat) (_hj : j < 8) : addr a + BitVec.ofNat 64 j = addr (a + j) :=
    (BitVec.ofNat_add _ _).symm
  have huv := hu.2
  simp only [u64At, readLE, byteAt, UInt8.toNat, Nat.add_assoc] at huv
  rw [show a + (1 + 1) = a + 2 from by omega,
    show a + (1 + (1 + 1)) = a + 3 from by omega,
    show a + (1 + (1 + (1 + 1))) = a + 4 from by omega,
    show a + (1 + (1 + (1 + (1 + 1)))) = a + 5 from by omega,
    show a + (1 + (1 + (1 + (1 + (1 + 1))))) = a + 6 from by omega,
    show a + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) = a + 7 from by omega] at huv
  have hb (k : Nat) : (m.read8 (addr (a + k))).toNat < 256 := (m.read8 _).isLt
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6; have hb7 := hb 7
  have hbyte (k : Nat) (hk : (m.read8 (addr (a + k))).toNat = (v / 2 ^ (8 * k)) % 256) :
      m.read8 (addr (a + k)) = (BitVec.ofNat 64 v).extractLsb' (8 * k) 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [hk, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
      Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 from rfl]
  have h0' : (m.read8 (addr a)).toNat = (m.read8 (addr (a + 0))).toNat := by simp
  have h0 : m.read8 (addr a + 0#64) = (BitVec.ofNat 64 v).extractLsb' 0 8 := by
    rw [hadd 0 (by omega)]; exact hbyte 0 (by rw [← h0'] at hb0; simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]; omega)
  have h1 : m.read8 (addr a + 1#64) = (BitVec.ofNat 64 v).extractLsb' 8 8 := by
    rw [hadd 1 (by omega)]; exact hbyte 1 (by simp only [show 2 ^ (8 * 1) = 256 from rfl]; omega)
  have h2 : m.read8 (addr a + 2#64) = (BitVec.ofNat 64 v).extractLsb' 16 8 := by
    rw [hadd 2 (by omega)]; exact hbyte 2 (by simp only [show 2 ^ (8 * 2) = 65536 from rfl]; omega)
  have h3 : m.read8 (addr a + 3#64) = (BitVec.ofNat 64 v).extractLsb' 24 8 := by
    rw [hadd 3 (by omega)]; exact hbyte 3 (by simp only [show 2 ^ (8 * 3) = 16777216 from rfl]; omega)
  have h4 : m.read8 (addr a + 4#64) = (BitVec.ofNat 64 v).extractLsb' 32 8 := by
    rw [hadd 4 (by omega)]; exact hbyte 4 (by simp only [show 2 ^ (8 * 4) = 4294967296 from rfl]; omega)
  have h5 : m.read8 (addr a + 5#64) = (BitVec.ofNat 64 v).extractLsb' 40 8 := by
    rw [hadd 5 (by omega)]; exact hbyte 5 (by simp only [show 2 ^ (8 * 5) = 1099511627776 from rfl]; omega)
  have h6 : m.read8 (addr a + 6#64) = (BitVec.ofNat 64 v).extractLsb' 48 8 := by
    rw [hadd 6 (by omega)]; exact hbyte 6 (by simp only [show 2 ^ (8 * 6) = 281474976710656 from rfl]; omega)
  have h7 : m.read8 (addr a + 7#64) = (BitVec.ofNat 64 v).extractLsb' 56 8 := by
    rw [hadd 7 (by omega)]; exact hbyte 7 (by simp only [show 2 ^ (8 * 7) = 72057594037927936 from rfl]; omega)
  unfold Arm64.Memory.read64
  dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact pack_extractLsb8 (BitVec.ofNat 64 v)

theorem holdsU64_write64 (m : Arm64.Memory) (a v : Nat) (hfit : Fits a 8) (hv : v < 2 ^ 64) :
    HoldsU64 (m.write64 (addr a) (BitVec.ofNat 64 v)).read8 a v := by
  refine ⟨hv, ?_⟩
  rw [readLE_write64 m a (BitVec.ofNat 64 v) hfit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem bv64_sub_off_add_j_toNat (sp : BitVec 64) (h112 : 112 ≤ sp.toNat)
    (off : Nat) (ho8 : 8 ≤ off) (hoff : off ≤ 112) (j : Nat) (hj : j < 8) :
    (sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = sp.toNat - off + j := by
  bv_omega

theorem bv64_sub_slot_disj (sp : BitVec 64) (h112 : 112 ≤ sp.toNat)
    (off1 off2 : Nat) (ho1_8 : 8 ≤ off1) (ho1 : off1 ≤ 112) (ho2_8 : 8 ≤ off2) (ho2 : off2 ≤ 112)
    (hapart : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    ∀ j < 8, ∀ k < 8,
      sp - BitVec.ofNat 64 off1 + BitVec.ofNat 64 j ≠ sp - BitVec.ofNat 64 off2 + BitVec.ofNat 64 k := by
  intro j hj k hk heq
  have ht := congrArg BitVec.toNat heq
  rw [bv64_sub_off_add_j_toNat sp h112 off1 ho1_8 ho1 j hj,
    bv64_sub_off_add_j_toNat sp h112 off2 ho2_8 ho2 k hk] at ht
  omega

theorem within_of_add {a : Nat} (hfit : Fits a 8) {k : Nat} (hk : k < 8) :
    Within a 8 (addr a + BitVec.ofNat 64 k) := by
  unfold Fits at hfit
  rw [addr_add_nat a k (by omega)]
  unfold Within
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a + k < 2 ^ 64)]
  omega

theorem read64_write64_disjoint (m : Arm64.Memory) (a b v : BitVec 64)
    (hdisj : ∀ j < 8, ∀ k < 8, a + BitVec.ofNat 64 j ≠ b + BitVec.ofNat 64 k) :
    (m.write64 b v).read64 a = m.read64 a := by
  unfold Arm64.Memory.read64; dsimp only
  have h0 : (m.write64 b v).read8 (a + 0#64) = m.read8 (a + 0#64) :=
    read8_write64_ne_of_forall m b v (a + 0#64) (fun k hk => hdisj 0 (by omega) k hk)
  rw [h0,
    read8_write64_ne_of_forall m b v (a + 1#64) (fun k hk => hdisj 1 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 2#64) (fun k hk => hdisj 2 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 3#64) (fun k hk => hdisj 3 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 4#64) (fun k hk => hdisj 4 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 5#64) (fun k hk => hdisj 5 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 6#64) (fun k hk => hdisj 6 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 7#64) (fun k hk => hdisj 7 (by omega) k hk)]

theorem apart_of_not_both_within {a n b k : Nat}
    (ha : Fits a n) (hb : Fits b k) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p, Within a n p → ¬Within b k p) : Apart a n b k := by
  by_cases hap : a + n ≤ b ∨ b + k ≤ a
  · exact hap
  · exfalso
    have hlt1 : b < a + n := by omega
    have hlt2 : a < b + k := by omega
    have hlt_a : a < 2 ^ 64 := by unfold Fits at ha; omega
    have hlt_b : b < 2 ^ 64 := by unfold Fits at hb; omega
    by_cases hle : a ≤ b
    · apply h (addr b)
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_b]; omega
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_b]; omega
    · apply h (addr a)
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]; omega
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]; omega

def linkedArr (k : Preset) (base cBase : BitVec 64) := (linkedWords k base cBase).toArray

theorem callerLinkedArr_size (k : Preset) (base cBase : BitVec 64) :
    (linkedArr k base cBase).size = 36 := by cases k <;> rfl

theorem caller_fetchAt {kind : Preset} {e : Contract.Env} {cBase : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords kind e.base cBase))
    (k : Fin 36) (mem : Arm64.Memory)
    (hloadM : (Arm64.Program.ofWords e.base (linkedWords kind e.base cBase)).CodeLoaded mem)
    (inst : Arm64.Instr)
    (hdec : Arm64.decode ((linkedArr kind e.base cBase)[k.val]'(by rw [callerLinkedArr_size]; exact k.isLt)) = some inst) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k.val)) = some inst := by
  have hwords : linkedWords kind e.base cBase = (linkedArr kind e.base cBase).toList := rfl
  have hlt : k.val < (linkedArr kind e.base cBase).size := by
    rw [callerLinkedArr_size]; exact k.isLt
  rw [hProg, ← hdec]
  exact fetch_word_at e.base (linkedArr kind e.base cBase) mem (hwords ▸ hloadM) ⟨k.val, hlt⟩

theorem dec0 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[0]'(by rw [callerLinkedArr_size]; decide)) =
      some i0 := by
  cases k
  · exact (show decode (words .mainnet)[0] = some i0 from by decide)
  · exact (show decode (words .minimal)[0] = some i0 from by decide)

theorem dec1 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[1]'(by rw [callerLinkedArr_size]; decide)) =
      some i1 := by
  cases k
  · exact (show decode (words .mainnet)[1] = some i1 from by decide)
  · exact (show decode (words .minimal)[1] = some i1 from by decide)

theorem dec2 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[2]'(by rw [callerLinkedArr_size]; decide)) =
      some i2 := by
  cases k
  · exact (show decode (words .mainnet)[2] = some i2 from by decide)
  · exact (show decode (words .minimal)[2] = some i2 from by decide)

theorem dec3 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[3]'(by rw [callerLinkedArr_size]; decide)) =
      some i3 := by
  cases k
  · exact (show decode (words .mainnet)[3] = some i3 from by decide)
  · exact (show decode (words .minimal)[3] = some i3 from by decide)

theorem dec4 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[4]'(by rw [callerLinkedArr_size]; decide)) =
      some i4 := by
  cases k
  · exact (show decode (words .mainnet)[4] = some i4 from by decide)
  · exact (show decode (words .minimal)[4] = some i4 from by decide)

theorem dec5 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[5]'(by rw [callerLinkedArr_size]; decide)) =
      some i5 := by
  cases k
  · exact (show decode (words .mainnet)[5] = some i5 from by decide)
  · exact (show decode (words .minimal)[5] = some i5 from by decide)

theorem dec6 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[6]'(by rw [callerLinkedArr_size]; decide)) =
      some i6 := by
  cases k
  · exact (show decode (words .mainnet)[6] = some i6 from by decide)
  · exact (show decode (words .minimal)[6] = some i6 from by decide)

theorem dec7 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[7]'(by rw [callerLinkedArr_size]; decide)) =
      some i7 := by
  cases k
  · exact (show decode (words .mainnet)[7] = some i7 from by decide)
  · exact (show decode (words .minimal)[7] = some i7 from by decide)

theorem dec8 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[8]'(by rw [callerLinkedArr_size]; decide)) =
      some i8 := by
  cases k
  · exact (show decode (words .mainnet)[8] = some i8 from by decide)
  · exact (show decode (words .minimal)[8] = some i8 from by decide)

theorem dec9 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[9]'(by rw [callerLinkedArr_size]; decide)) =
      some (.bl ((callImm (b + 36#64) c).signExtend 64 <<< 2)) := by
  cases k <;> exact decode_blWord (callImm (b + 36#64) c)

theorem dec10 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[10]'(by rw [callerLinkedArr_size]; decide)) =
      some i10 := by
  cases k
  · exact (show decode (words .mainnet)[10] = some i10 from by decide)
  · exact (show decode (words .minimal)[10] = some i10 from by decide)

theorem dec11 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[11]'(by rw [callerLinkedArr_size]; decide)) =
      some i11 := by
  cases k
  · exact (show decode (words .mainnet)[11] = some i11 from by decide)
  · exact (show decode (words .minimal)[11] = some i11 from by decide)

theorem dec12 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[12]'(by rw [callerLinkedArr_size]; decide)) =
      some (i12 k) := by
  cases k
  · exact (show decode (words .mainnet)[12] = some (i12 .mainnet) from by decide)
  · exact (show decode (words .minimal)[12] = some (i12 .minimal) from by decide)

theorem dec13 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[13]'(by rw [callerLinkedArr_size]; decide)) =
      some i13 := by
  cases k
  · exact (show decode (words .mainnet)[13] = some i13 from by decide)
  · exact (show decode (words .minimal)[13] = some i13 from by decide)

theorem dec14 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[14]'(by rw [callerLinkedArr_size]; decide)) =
      some i14 := by
  cases k
  · exact (show decode (words .mainnet)[14] = some i14 from by decide)
  · exact (show decode (words .minimal)[14] = some i14 from by decide)

theorem dec15 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[15]'(by rw [callerLinkedArr_size]; decide)) =
      some i15 := by
  cases k
  · exact (show decode (words .mainnet)[15] = some i15 from by decide)
  · exact (show decode (words .minimal)[15] = some i15 from by decide)

theorem dec16 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[16]'(by rw [callerLinkedArr_size]; decide)) =
      some i16 := by
  cases k
  · exact (show decode (words .mainnet)[16] = some i16 from by decide)
  · exact (show decode (words .minimal)[16] = some i16 from by decide)

theorem dec17 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[17]'(by rw [callerLinkedArr_size]; decide)) =
      some i17 := by
  cases k
  · exact (show decode (words .mainnet)[17] = some i17 from by decide)
  · exact (show decode (words .minimal)[17] = some i17 from by decide)

theorem dec18 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[18]'(by rw [callerLinkedArr_size]; decide)) =
      some i18 := by
  cases k
  · exact (show decode (words .mainnet)[18] = some i18 from by decide)
  · exact (show decode (words .minimal)[18] = some i18 from by decide)

theorem dec19 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[19]'(by rw [callerLinkedArr_size]; decide)) =
      some i19 := by
  cases k
  · exact (show decode (words .mainnet)[19] = some i19 from by decide)
  · exact (show decode (words .minimal)[19] = some i19 from by decide)

theorem dec20 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[20]'(by rw [callerLinkedArr_size]; decide)) =
      some i20 := by
  cases k
  · exact (show decode (words .mainnet)[20] = some i20 from by decide)
  · exact (show decode (words .minimal)[20] = some i20 from by decide)

theorem dec21 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[21]'(by rw [callerLinkedArr_size]; decide)) =
      some i21 := by
  cases k
  · exact (show decode (words .mainnet)[21] = some i21 from by decide)
  · exact (show decode (words .minimal)[21] = some i21 from by decide)

theorem dec22 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[22]'(by rw [callerLinkedArr_size]; decide)) =
      some i22 := by
  cases k
  · exact (show decode (words .mainnet)[22] = some i22 from by decide)
  · exact (show decode (words .minimal)[22] = some i22 from by decide)

theorem dec23 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[23]'(by rw [callerLinkedArr_size]; decide)) =
      some i23 := by
  cases k
  · exact (show decode (words .mainnet)[23] = some i23 from by decide)
  · exact (show decode (words .minimal)[23] = some i23 from by decide)

theorem dec24 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[24]'(by rw [callerLinkedArr_size]; decide)) =
      some i24 := by
  cases k
  · exact (show decode (words .mainnet)[24] = some i24 from by decide)
  · exact (show decode (words .minimal)[24] = some i24 from by decide)

theorem dec25 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[25]'(by rw [callerLinkedArr_size]; decide)) =
      some i25 := by
  cases k
  · exact (show decode (words .mainnet)[25] = some i25 from by decide)
  · exact (show decode (words .minimal)[25] = some i25 from by decide)

theorem dec26 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[26]'(by rw [callerLinkedArr_size]; decide)) =
      some i26 := by
  cases k
  · exact (show decode (words .mainnet)[26] = some i26 from by decide)
  · exact (show decode (words .minimal)[26] = some i26 from by decide)

theorem dec27 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[27]'(by rw [callerLinkedArr_size]; decide)) =
      some i27 := by
  cases k
  · exact (show decode (words .mainnet)[27] = some i27 from by decide)
  · exact (show decode (words .minimal)[27] = some i27 from by decide)

theorem dec28 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[28]'(by rw [callerLinkedArr_size]; decide)) =
      some i28 := by
  cases k
  · exact (show decode (words .mainnet)[28] = some i28 from by decide)
  · exact (show decode (words .minimal)[28] = some i28 from by decide)

theorem dec29 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[29]'(by rw [callerLinkedArr_size]; decide)) =
      some i21 := by
  cases k
  · exact (show decode (words .mainnet)[29] = some i21 from by decide)
  · exact (show decode (words .minimal)[29] = some i21 from by decide)

theorem dec30 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[30]'(by rw [callerLinkedArr_size]; decide)) =
      some i22 := by
  cases k
  · exact (show decode (words .mainnet)[30] = some i22 from by decide)
  · exact (show decode (words .minimal)[30] = some i22 from by decide)

theorem dec31 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[31]'(by rw [callerLinkedArr_size]; decide)) =
      some i23 := by
  cases k
  · exact (show decode (words .mainnet)[31] = some i23 from by decide)
  · exact (show decode (words .minimal)[31] = some i23 from by decide)

theorem dec32 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[32]'(by rw [callerLinkedArr_size]; decide)) =
      some i24 := by
  cases k
  · exact (show decode (words .mainnet)[32] = some i24 from by decide)
  · exact (show decode (words .minimal)[32] = some i24 from by decide)

theorem dec33 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[33]'(by rw [callerLinkedArr_size]; decide)) =
      some i25 := by
  cases k
  · exact (show decode (words .mainnet)[33] = some i25 from by decide)
  · exact (show decode (words .minimal)[33] = some i25 from by decide)

theorem dec34 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[34]'(by rw [callerLinkedArr_size]; decide)) =
      some i26 := by
  cases k
  · exact (show decode (words .mainnet)[34] = some i26 from by decide)
  · exact (show decode (words .minimal)[34] = some i26 from by decide)

theorem dec35 (k : Preset) (b c : BitVec 64) :
    decode ((linkedArr k b c)[35]'(by rw [callerLinkedArr_size]; decide)) =
      some i27 := by
  cases k
  · exact (show decode (words .mainnet)[35] = some i27 from by decide)
  · exact (show decode (words .minimal)[35] = some i27 from by decide)

end Lantern.Proofs.ARM64.BuilderPaymentQuorum
