import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Output
import LanternProofs.RISCV64.ComputeCommittee.Decode5

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

private theorem and_not_one_eq_self (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

theorem jumpRetire (h : Ready e pr 188 u s) (al : (s.reg 1 + (-1160#12).signExtend 64).toNat % 2 = 0) :
    Retired u s invoke := by
  have eq : effect s invoke = cpuPut {s with pc := s.reg 1 + (-1160#12).signExtend 64} 1 (cpuAdvance s 4).pc := by
    change cpuPut {s with pc := (s.reg 1 + (-1160#12).signExtend 64) &&& ~~~1#64} 1 _ = _
    rw [and_not_one_eq_self _ al]
  unfold Retired
  rw [eq]
  exact MerkleBranch.retire_jalr_system _ _ h.agree h.board (-1160) 1 1 al

theorem highRetire (h : Ready e pr 184 u s) : Retired u s high :=
  lantern_validator_room.retireGpr h.agree h.board 4 _ 1 _
    (run_UTYPE_AUIPC (setNextPC u (cpuAdvance s 4).pc) s (h.agree.regs.next _) 1 0)

open ShuffledIndex (Keep Same)
def linkEvent (e : Env) (i : Nat) : Event := ⟨start e + addr i,addr (low e),[],some (ShuffledIndex.start e)⟩
def child (e : Env) (a : Args) := args a (low e)
structure Call (e : Env) (a : Args) (v : SailMachine) (s : CPU) : Prop where
  pc : s.pc = ShuffledIndex.start e
  sp : s.reg 2 = addr (low e)
  live : Live e a.preset v s
  first : s.reg 10 = addr (low e+8)
  count : s.reg 11 = addr (low e)
  seed : s.reg 12 = addr a.seed
  work : s.reg 13 = addr a.work
  out : s.reg 14 = addr (low e+16)
  ra : s.reg 1 = start e + addr 192

theorem invokeStep (ha : admitted e m a) (h184 : Ready e a.preset 184 u s)
    (first : s.reg 10 = addr (low e+8)) (count : s.reg 11 = addr (low e)) (seed : s.reg 12 = addr a.seed)
    (work : s.reg 13 = addr a.work) (out : s.reg 14 = addr (low e+16)) :
    ∃ v t, Call e a v t ∧ Segment e u s v t [quiet e 184,linkEvent e 188] ∧ t.mem = s.mem ∧ Same s t := by
  let s184 := s
  obtain ⟨u188,s188,h188,w184,z184⟩ := writeReg h184 (by decide) (by decide) high (by cases a.preset <;> decide) (decode184 a.preset _ h184.board)
    (highRetire h184) rfl 1 (by decide) (s184.pc + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  have dest : s188.reg 1 + (-1160#12).signExtend 64 = ShuffledIndex.start e := by
    rw [z184.value,BitVec.add_zero,h184.pc,start,BitVec.add_assoc,BitVec.add_assoc];rfl
  have al : (s188.reg 1 + (-1160#12).signExtend 64).toNat % 2 = 0 := by
    rw [dest]
    rw [ShuffledIndex.start,BitVec.toNat_add,BitVec.toNat_ofNat]
    have := ha.1.base
    omega
  have target := (lantern_store_size.evenMask _ al).trans dest
  let t := cpuPut {s188 with pc := ShuffledIndex.start e} 1 (start e + addr 192)
  have eq : effect s188 invoke = t := by
    change cpuPut {s188 with pc := (s188.reg 1 + (-1160#12).signExtend 64) &&& ~~~1#64} 1 (cpuAdvance s188 4).pc = _
    rw [target,StateCopySize.advanceAt h188.pc 4]
  obtain ⟨v,live,w188⟩ := execute h188 (by decide) (by decide) _ (by cases a.preset <;> decide) (decode188 a.preset _ h188.board)
    (jumpRetire h188 al) rfl eq (by unfold t;rw [cpuPut_mem];exact h188.code) (linkEvent e 188)
    (Event.mk.injEq .. |>.mpr ⟨h188.pc,h188.sp,rfl,congrArg some target⟩)
  have same (d : Reg) (hd : d ≠ 1) : t.reg d = s188.reg d :=
    by
      unfold t
      rw [cpuPut_reg,ite_eq_right hd]
      by_cases hz : d = 0
      · subst d;rfl
      · rw [ite_eq_right hz];rfl
  have mm : t.mem = s.mem := by
    unfold t;rw [cpuPut_mem];exact z184.mem
  have keep : Same s s188 := (show Same s s from fun _ _ => rfl) |>.put z184 (by decide)
  refine ⟨_,_,⟨by unfold t;rw [cpuPut_pc],(same 2 (by decide)).trans h188.sp,live,?_,?_,?_,?_,?_,
    by unfold t;rw [cpuPut_reg,ite_eq_left rfl,ite_eq_right (by decide)]⟩,(w184.join w188),mm,
    fun d hd => (same _ (by intro eq;subst d;exact (by decide : ¬ShuffledIndex.Keep 1) hd)).trans (keep d hd)⟩
  · rw [same _ (by decide),z184.other _ (by decide),first]
  · rw [same _ (by decide),z184.other _ (by decide),count]
  · rw [same _ (by decide),z184.other _ (by decide),seed]
  · rw [same _ (by decide),z184.other _ (by decide),work]
  · rw [same _ (by decide),z184.other _ (by decide),out]
theorem sameCode (ha : admitted e m a) (orig : Frame e a m t.mem) :
    CodeLoaded e.base e.textBytes t.mem := by
  have hp := ha.1.placed.mp ha.2.placed
  have loaded := (ha.1.code.mp ha.2.imageRead).1.1
  have same (q : Addr) (im : image e q) : t.mem q = e.cpu.mem q :=
    (orig q (fun hw => ha.2.dataApart q hw im) (fun sk => (ha.2.stackApart q sk).1 im)).trans (ha.2.memory q).symm
  refine ⟨loaded.room, fun j hj => ?_, fun j hj => ?_⟩
  · have fits : j < e.textBytes := by
      have := loaded.room
      unfold Lantern.RISCV64.lantern_sha256_short.codeSize at hj
      omega
    rw [same _ (lantern_sha256_at.callerOffsetWithin e hp fits)]
    exact loaded.caller j hj
  · have fits : shaOffset e.textBytes + j < e.textBytes := by
      have := loaded.room
      unfold shaOffset Lantern.RISCV64.lantern_sha256_short.shaImageSize at this hj ⊢
      omega
    rw [same _ (lantern_sha256_at.callerOffsetWithin e hp fits)]
    exact loaded.sha j hj



theorem callRead {q : Addr} (r : ShuffledIndex.Readable (child e a) q) :
    Within (low e) 128 q ∨ Readable a q := by
  rcases childRead r with st | source
  · left;unfold Within at *;omega
  · exact .inr source.read

theorem callWrite {q : Addr} (w : ShuffledIndex.Writable (child e a) q) :
    Within (low e) 128 q ∧ ¬Within (low e) 16 q ∧ ¬Within (low e+32) 88 q := by
  change Within (low e+16) 8 q at w
  unfold Within at *
  omega

theorem inLocal (ha : admitted e m a) {q : Addr} (hq : Within (low e) 128 q) : stack e q :=
  localByte ha (i := 0) (n := 128) (by decide) hq

theorem Call.admissible (he : Entry m a) (ha : admitted e m a) (h : Call e a v t) (fr : Frame e a m t.mem) :
    ShuffledIndex.admitted (sub a.preset e v t) t.mem (child e a) := by
  have ld := sameCode (t := t) ha fr
  have saved := (ha.1.code.mp ha.2.imageRead).1.2
  have code : ShuffledIndex.Placed a.preset ramWindowPred (ShuffledIndex.start e) t.mem := by
    refine ⟨saved.window,saved.aligned,fun j hj => ?_,saved.mapped⟩
    have im : image e (ShuffledIndex.start e + addr j) := by
      rw [ShuffledIndex.start,BitVec.add_assoc,← BitVec.ofNat_add]
      apply lantern_sha256_at.callerOffsetWithin e (ha.1.placed.mp ha.2.placed)
      have := ha.1.space
      unfold shaOffset Lantern.RISCV64.lantern_sha256_short.shaImageSize at this
      omega
    rw [fr _ (fun hw => ha.2.dataApart _ hw im) (fun sk => (ha.2.stackApart _ sk).1 im),← ha.2.memory]
    exact saved.loaded j hj
  have fx : ShuffledIndex.fixed (sub a.preset e v t) a.preset :=
    ⟨rfl,by change 456 ≤ shaOffset e.textBytes;have := ha.1.space;omega,
      ha.1.aligned,ha.1.disp,ha.1.base,rfl,rfl,rfl,ha.1.placed,rfl,ha.1.read,ha.1.write,rfl⟩
  have incl (q : Addr) (hq : stack (sub a.preset e v t) q) := childStack ha h.sp hq
  have lowLt := lowFit ha
  unfold Fits at lowLt
  refine ⟨fx,h.live.board,h.live.agree,ha.2.placed,⟨ld,code⟩,
    fun _ => rfl,h.pc,show 5 ≤ 8 by decide,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have ih : i < 5 := hi
    match i with
    | 0 => exact h.first
    | 1 => exact h.count
    | 2 => exact h.seed
    | 3 => exact h.work
    | 4 => exact h.out
    | _+5 => omega
  · intro x hx
    change x ∈ [low e+8,low e,a.seed,a.work,low e+16] at hx
    have := he.seedFit
    have := he.workFit
    have := he.workHeader
    unfold Fits at *
    simp at hx;omega
  · change (t.reg 2).toNat % 16 = 0
    rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : low e < 2^64)]
    exact lowAligned ha
  · change 0x80000000 + 800 ≤ (t.reg 2).toNat ∧ (t.reg 2).toNat ≤ 0x100000000
    have := ha.2.stackRAM
    simp only [sub,h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : low e < 2^64)]
    unfold low
    omega
  · change (t.reg 1).toNat % 2 = 0

    rw [h.ra,pcNat h.live.code (by decide)]
    have := h.live.code.aligned
    omega
  · intro q hq
    obtain ⟨sk,sep⟩ := incl q hq
    exact ⟨(ha.2.stackApart q sk).1,fun hr => (callRead hr).elim sep (ha.2.stackApart q sk).2.1,
      fun hw => sep (callWrite hw).1⟩
  · exact fun q hw => (ha.2.stackApart q (inLocal ha (callWrite hw).1)).1
  · exact fun q hq => ha.2.stackPerm _ (incl q hq).1
  · intro q hr
    rcases callRead hr with sk | rd
    · exact (ha.2.stackPerm _ (inLocal ha sk)).1
    · exact ha.2.readPerm _ rd
  · exact fun q hw => ha.2.stackPerm _ (inLocal ha (callWrite hw).1)

end Lantern.Proofs.RISCV64.ComputeCommittee
