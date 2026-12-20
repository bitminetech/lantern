import LanternProofs.RISCV64.StorePrune.Initialize
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

open ForkDataRoot (Put)

theorem op98 (ha : Admitted e m a) (h : At e 98 s) :
    ∃ t : Final, At e 100 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 98] ∧
      Put s.cpu t.cpu 20 (s.cpu.reg 20 - 1) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width98 e.pr) (decode98 _ _ h.ready.board)
    (lantern_seen_size.retireCAddi s.sail s.cpu h.ready.agree h.ready.board 20 63) rfl 20 (by decide) (s.cpu.reg 20 - 1) (by rw [BitVec.sub_eq_add_neg];rfl)
    (y:=quiet e 98) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op100 (ha : Admitted e m a) (h : At e 100 s) (strideEq : s.cpu.reg 31 = addr (stride a.preset)) :
    ∃ t : Final, At e 104 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 100] ∧
      Put s.cpu t.cpu 5 (s.cpu.reg 20 * s.cpu.reg 31) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width100 e.pr) (decode100 _ _ h.ready.board)
    (lantern_seen_size.retireMultiply s.sail s.cpu h.ready.agree h.ready.board 5 20 31 lantern_store_size.mulOp) rfl 5 (by decide) (s.cpu.reg 20 * s.cpu.reg 31) (by
      change cpuPut (cpuAdvance s.cpu 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed (s.cpu.reg 20) (s.cpu.reg 31) .Low) = _
      rw [strideEq,show stride a.preset = StoreSize.nodeStride a.preset by cases a.preset <;> rfl,lantern_store_size.mul_stride]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod,Nat.mul_mod_mod])
    (y:=quiet e 100) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op104 (ha : Admitted e m a) (h : At e 104 s) :
    ∃ t : Final, At e 106 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 104] ∧
      Put s.cpu t.cpu 5 (s.cpu.reg 5 + s.cpu.reg 21) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width104 e.pr) (decode104 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 5 21) rfl 5 (by decide) (s.cpu.reg 5 + s.cpu.reg 21) rfl
    (y:=quiet e 104) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op106 (ha : Admitted e m a) (h : At e 106 s) (r : Read a p)
    (loc : s.cpu.reg 5 + 0 = addr p) :
    ∃ t : Final, At e 110 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 106 false p 8] ∧
      Put s.cpu t.cpu 6 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 6 (by decide) 5 0
    (width106 e.pr) (decode106 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op110 (ha : Admitted e m a) (h : At e 110 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 6 ≠ s.cpu.reg 12) ↔ flag) :
    ∃ t : Final, At e (if flag then 94 else 114) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 110] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 94 else 114)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 6 12 8176 .BNE) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_seen_size.retireBne _ _ r.agree r.board 6 12 8176
      (by decide) hp
    exact ⟨v,w,f,g,d⟩
  have act : cpuStep s.cpu (br 6 12 8176 .BNE) = c := by
    change (if decide (s.cpu.reg 6 ≠ s.cpu.reg 12) then {s.cpu with pc := s.cpu.pc + (8176#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width110 _) (decode110 _ _ r.board) rt rfl act r.code (quiet e 110)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op114 (ha : Admitted e m a) (h : At e 114 s) (r : Read a p)
    (loc : s.cpu.reg 5 + 8 = addr p) :
    ∃ t : Final, At e 118 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 114 false p 8] ∧
      Put s.cpu t.cpu 6 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 6 (by decide) 5 8
    (width114 e.pr) (decode114 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op118 (ha : Admitted e m a) (h : At e 118 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 6 ≠ s.cpu.reg 13) ↔ flag) :
    ∃ t : Final, At e (if flag then 94 else 122) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 118] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 94 else 122)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 6 13 8168 .BNE) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_seen_size.retireBne _ _ r.agree r.board 6 13 8168
      (by decide) hp
    exact ⟨v,w,f,g,d⟩
  have act : cpuStep s.cpu (br 6 13 8168 .BNE) = c := by
    change (if decide (s.cpu.reg 6 ≠ s.cpu.reg 13) then {s.cpu with pc := s.cpu.pc + (8168#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width118 _) (decode118 _ _ r.board) rt rfl act r.code (quiet e 118)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op122 (ha : Admitted e m a) (h : At e 122 s) (r : Read a p)
    (loc : s.cpu.reg 5 + 16 = addr p) :
    ∃ t : Final, At e 126 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 122 false p 8] ∧
      Put s.cpu t.cpu 6 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 6 (by decide) 5 16
    (width122 e.pr) (decode122 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op126 (ha : Admitted e m a) (h : At e 126 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 6 ≠ s.cpu.reg 14) ↔ flag) :
    ∃ t : Final, At e (if flag then 94 else 130) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 126] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 94 else 130)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 6 14 8160 .BNE) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_seen_size.retireBne _ _ r.agree r.board 6 14 8160
      (by decide) hp
    exact ⟨v,w,f,g,d⟩
  have act : cpuStep s.cpu (br 6 14 8160 .BNE) = c := by
    change (if decide (s.cpu.reg 6 ≠ s.cpu.reg 14) then {s.cpu with pc := s.cpu.pc + (8160#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width126 _) (decode126 _ _ r.board) rt rfl act r.code (quiet e 126)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op130 (ha : Admitted e m a) (h : At e 130 s) (r : Read a p)
    (loc : s.cpu.reg 5 + 24 = addr p) :
    ∃ t : Final, At e 134 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 130 false p 8] ∧
      Put s.cpu t.cpu 6 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 6 (by decide) 5 24
    (width130 e.pr) (decode130 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op134 (ha : Admitted e m a) (h : At e 134 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 6 ≠ s.cpu.reg 15) ↔ flag) :
    ∃ t : Final, At e (if flag then 94 else 138) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 134] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 94 else 138)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 6 15 8152 .BNE) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_seen_size.retireBne _ _ r.agree r.board 6 15 8152
      (by decide) hp
    exact ⟨v,w,f,g,d⟩
  have act : cpuStep s.cpu (br 6 15 8152 .BNE) = c := by
    change (if decide (s.cpu.reg 6 ≠ s.cpu.reg 15) then {s.cpu with pc := s.cpu.pc + (8152#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width134 _) (decode134 _ _ r.board) rt rfl act r.code (quiet e 134)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

end Lantern.Proofs.RISCV64.StorePrune
