import LanternProofs.RISCV64.StorePrune.Vote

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

theorem op146 (ha : Admitted e m a) (h : At e 146 s) :
    ∃ t : Final, At e 148 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 146] ∧
      Put s.cpu t.cpu 5 (addr missing) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width146 e.pr) (decode146 _ _ h.ready.board)
    (lantern_seen_size.retireCLi s.sail s.cpu h.ready.agree h.ready.board 5 63) rfl 5 (by decide) (addr missing) rfl
    (y:=quiet e 146) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op148 (ha : Admitted e m a) (h : At e 148 s)
    (flag : Prop) [Decidable flag] (test : ((s.cpu.reg 22).toNat < (s.cpu.reg 20).toNat) ↔ flag) :
    ∃ t : Final, At e (if flag then 196 else 152) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 148] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 196 else 152)}
  have r := h.ready
  have rt : Retired s.sail s.cpu 4 (br 22 20 48 .BLTU) :=
    lantern_seen_size.retireBltu _ _ r.agree r.board 22 20 48
      (branchEven r (by decide) (by decide) _ (by decide))
  have act : cpuStep s.cpu (br 22 20 48 .BLTU) = c := by
    change (if decide ((s.cpu.reg 22).toNat < (s.cpu.reg 20).toNat) then {s.cpu with pc := s.cpu.pc + (48#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width148 _) (decode148 _ _ r.board) rt rfl act r.code (quiet e 148)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op152 (ha : Admitted e m a) (h : At e 152 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 22 = s.cpu.reg 20) ↔ flag) :
    ∃ t : Final, At e (if flag then 192 else 156) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 152] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 192 else 156)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 22 20 40 .BEQ) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_validator_room.retireBeq _ _ r.agree r.board 22 20 40
      (by decide) hp
    refine ⟨v,w,f,?_,d⟩
    have eq : cpuStep s.cpu (br 22 20 40 .BEQ) =
        lantern_validator_room.cpuStep s.cpu (lantern_validator_room.branch 22 20 40 .BEQ) := by
      change (if decide (s.cpu.reg 22 = s.cpu.reg 20) then {s.cpu with pc := s.cpu.pc + (40#13).signExtend 64}
        else cpuAdvance s.cpu 4) = lantern_validator_room.branchCpu s.cpu (p:=s.cpu.reg 22 = s.cpu.reg 20) 40
      simp only [lantern_validator_room.branchCpu,decide_eq_true_eq];split <;> rfl
    rw [eq];exact g
  have act : cpuStep s.cpu (br 22 20 40 .BEQ) = c := by
    change (if decide (s.cpu.reg 22 = s.cpu.reg 20) then {s.cpu with pc := s.cpu.pc + (40#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width152 _) (decode152 _ _ r.board) rt rfl act r.code (quiet e 152)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op156 (ha : Admitted e m a) (h : At e 156 s) (strideEq : s.cpu.reg 31 = addr (stride a.preset)) :
    ∃ t : Final, At e 160 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 156] ∧
      Put s.cpu t.cpu 6 (s.cpu.reg 22 * s.cpu.reg 31) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width156 e.pr) (decode156 _ _ h.ready.board)
    (lantern_seen_size.retireMultiply s.sail s.cpu h.ready.agree h.ready.board 6 22 31 lantern_store_size.mulOp) rfl 6 (by decide) (s.cpu.reg 22 * s.cpu.reg 31) (by
      change cpuPut (cpuAdvance s.cpu 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s.cpu.reg 22) (s.cpu.reg 31) .Low) = _
      rw [strideEq,show stride a.preset = StoreSize.nodeStride a.preset by cases a.preset <;> rfl,lantern_store_size.mul_stride]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod,Nat.mul_mod_mod])
    (y:=quiet e 156) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op160 (ha : Admitted e m a) (h : At e 160 s) :
    ∃ t : Final, At e 162 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 160] ∧
      Put s.cpu t.cpu 6 (s.cpu.reg 6 + s.cpu.reg 21) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width160 e.pr) (decode160 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 6 21) rfl 6 (by decide) (s.cpu.reg 6 + s.cpu.reg 21) rfl
    (y:=quiet e 160) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op162 (ha : Admitted e m a) (h : At e 162 s) (r : Read a p)
    (loc : s.cpu.reg 6 + 80 = addr p) :
    ∃ t : Final, At e 166 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 162 false p 8] ∧
      Put s.cpu t.cpu 7 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 7 (by decide) 6 80
    (width162 e.pr) (decode162 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op166 (ha : Admitted e m a) (h : At e 166 s) :
    ∃ t : Final, At e 168 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 166] ∧
      Put s.cpu t.cpu 28 (addr missing) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width166 e.pr) (decode166 _ _ h.ready.board)
    (lantern_seen_size.retireCLi s.sail s.cpu h.ready.agree h.ready.board 28 63) rfl 28 (by decide) (addr missing) rfl
    (y:=quiet e 166) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op168 (ha : Admitted e m a) (h : At e 168 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 7 = s.cpu.reg 28) ↔ flag) :
    ∃ t : Final, At e (if flag then 196 else 172) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 168] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 196 else 172)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 7 28 28 .BEQ) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_validator_room.retireBeq _ _ r.agree r.board 7 28 28
      (by decide) hp
    refine ⟨v,w,f,?_,d⟩
    have eq : cpuStep s.cpu (br 7 28 28 .BEQ) =
        lantern_validator_room.cpuStep s.cpu (lantern_validator_room.branch 7 28 28 .BEQ) := by
      change (if decide (s.cpu.reg 7 = s.cpu.reg 28) then {s.cpu with pc := s.cpu.pc + (28#13).signExtend 64}
        else cpuAdvance s.cpu 4) = lantern_validator_room.branchCpu s.cpu (p:=s.cpu.reg 7 = s.cpu.reg 28) 28
      simp only [lantern_validator_room.branchCpu,decide_eq_true_eq];split <;> rfl
    rw [eq];exact g
  have act : cpuStep s.cpu (br 7 28 28 .BEQ) = c := by
    change (if decide (s.cpu.reg 7 = s.cpu.reg 28) then {s.cpu with pc := s.cpu.pc + (28#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width168 _) (decode168 _ _ r.board) rt rfl act r.code (quiet e 168)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op172 (ha : Admitted e m a) (h : At e 172 s)
    (flag : Prop) [Decidable flag] (test : ((s.cpu.reg 7).toNat < (s.cpu.reg 20).toNat) ↔ flag) :
    ∃ t : Final, At e (if flag then 196 else 176) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 172] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 196 else 176)}
  have r := h.ready
  have rt : Retired s.sail s.cpu 4 (br 7 20 24 .BLTU) :=
    lantern_seen_size.retireBltu _ _ r.agree r.board 7 20 24
      (branchEven r (by decide) (by decide) _ (by decide))
  have act : cpuStep s.cpu (br 7 20 24 .BLTU) = c := by
    change (if decide ((s.cpu.reg 7).toNat < (s.cpu.reg 20).toNat) then {s.cpu with pc := s.cpu.pc + (24#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width172 _) (decode172 _ _ r.board) rt rfl act r.code (quiet e 172)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op176 (ha : Admitted e m a) (h : At e 176 s) :
    ∃ t : Final, At e 180 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 176] ∧
      Put s.cpu t.cpu 28 (s.cpu.reg 7 <<< (3 : Nat)) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width176 e.pr) (decode176 _ _ h.ready.board)
    (lantern_seen_size.retireSll s.sail s.cpu h.ready.agree h.ready.board 28 7 3) rfl 28 (by decide) (s.cpu.reg 7 <<< (3 : Nat)) rfl
    (y:=quiet e 176) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op180 (ha : Admitted e m a) (h : At e 180 s) :
    ∃ t : Final, At e 182 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 180] ∧
      Put s.cpu t.cpu 28 (s.cpu.reg 28 + s.cpu.reg 18) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width180 e.pr) (decode180 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 28 18) rfl 28 (by decide) (s.cpu.reg 28 + s.cpu.reg 18) rfl
    (y:=quiet e 180) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op182 (ha : Admitted e m a) (h : At e 182 s) (r : Read a p)
    (loc : s.cpu.reg 28 + 0 = addr p) :
    ∃ t : Final, At e 186 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 182 false p 8] ∧
      Put s.cpu t.cpu 28 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 28 (by decide) 28 0
    (width182 e.pr) (decode182 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op186 (ha : Admitted e m a) (h : At e 186 s) :
    ∃ t : Final, At e 188 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 186] ∧
      Put s.cpu t.cpu 29 (addr missing) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width186 e.pr) (decode186 _ _ h.ready.board)
    (lantern_seen_size.retireCLi s.sail s.cpu h.ready.agree h.ready.board 29 63) rfl 29 (by decide) (addr missing) rfl
    (y:=quiet e 186) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op188 (ha : Admitted e m a) (h : At e 188 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 28 = s.cpu.reg 29) ↔ flag) :
    ∃ t : Final, At e (if flag then 196 else 192) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 188] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 196 else 192)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 28 29 8 .BEQ) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_validator_room.retireBeq _ _ r.agree r.board 28 29 8
      (by decide) hp
    refine ⟨v,w,f,?_,d⟩
    have eq : cpuStep s.cpu (br 28 29 8 .BEQ) =
        lantern_validator_room.cpuStep s.cpu (lantern_validator_room.branch 28 29 8 .BEQ) := by
      change (if decide (s.cpu.reg 28 = s.cpu.reg 29) then {s.cpu with pc := s.cpu.pc + (8#13).signExtend 64}
        else cpuAdvance s.cpu 4) = lantern_validator_room.branchCpu s.cpu (p:=s.cpu.reg 28 = s.cpu.reg 29) 8
      simp only [lantern_validator_room.branchCpu,decide_eq_true_eq];split <;> rfl
    rw [eq];exact g
  have act : cpuStep s.cpu (br 28 29 8 .BEQ) = c := by
    change (if decide (s.cpu.reg 28 = s.cpu.reg 29) then {s.cpu with pc := s.cpu.pc + (8#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width188 _) (decode188 _ _ r.board) rt rfl act r.code (quiet e 188)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op192 (ha : Admitted e m a) (h : At e 192 s) :
    ∃ t : Final, At e 194 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 192] ∧
      Put s.cpu t.cpu 5 (s.cpu.reg 23) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width192 e.pr) (decode192 _ _ h.ready.board)
    (lantern_seen_size.retireCMv s.sail s.cpu h.ready.agree h.ready.board 5 23) rfl 5 (by decide) (s.cpu.reg 23) rfl
    (y:=quiet e 192) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op194 (ha : Admitted e m a) (h : At e 194 s) :
    ∃ t : Final, At e 196 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 194] ∧
      Put s.cpu t.cpu 23 (s.cpu.reg 23 + 1) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width194 e.pr) (decode194 _ _ h.ready.board)
    (lantern_seen_size.retireCAddi s.sail s.cpu h.ready.agree h.ready.board 23 1) rfl 23 (by decide) (s.cpu.reg 23 + 1) rfl
    (y:=quiet e 194) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op196 (ha : Admitted e m a) (h : At e 196 s) :
    ∃ t : Final, At e 200 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 196] ∧
      Put s.cpu t.cpu 6 (s.cpu.reg 22 <<< (3 : Nat)) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width196 e.pr) (decode196 _ _ h.ready.board)
    (lantern_seen_size.retireSll s.sail s.cpu h.ready.agree h.ready.board 6 22 3) rfl 6 (by decide) (s.cpu.reg 22 <<< (3 : Nat)) rfl
    (y:=quiet e 196) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op200 (ha : Admitted e m a) (h : At e 200 s) :
    ∃ t : Final, At e 202 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 200] ∧
      Put s.cpu t.cpu 6 (s.cpu.reg 6 + s.cpu.reg 18) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width200 e.pr) (decode200 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 6 18) rfl 6 (by decide) (s.cpu.reg 6 + s.cpu.reg 18) rfl
    (y:=quiet e 200) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op206 (ha : Admitted e m a) (h : At e 206 s) :
    ∃ t : Final, At e 208 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 206] ∧
      Put s.cpu t.cpu 22 (s.cpu.reg 22 + 1) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width206 e.pr) (decode206 _ _ h.ready.board)
    (lantern_seen_size.retireCAddi s.sail s.cpu h.ready.agree h.ready.board 22 1) rfl 22 (by decide) (s.cpu.reg 22 + 1) rfl
    (y:=quiet e 206) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op216 (ha : Admitted e m a) (h : At e 216 s) :
    ∃ t : Final, At e 220 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 216] ∧
      Put s.cpu t.cpu 5 (s.cpu.reg 22 <<< (3 : Nat)) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width216 e.pr) (decode216 _ _ h.ready.board)
    (lantern_seen_size.retireSll s.sail s.cpu h.ready.agree h.ready.board 5 22 3) rfl 5 (by decide) (s.cpu.reg 22 <<< (3 : Nat)) rfl
    (y:=quiet e 216) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op220 (ha : Admitted e m a) (h : At e 220 s) :
    ∃ t : Final, At e 222 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 220] ∧
      Put s.cpu t.cpu 5 (s.cpu.reg 5 + s.cpu.reg 18) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width220 e.pr) (decode220 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 5 18) rfl 5 (by decide) (s.cpu.reg 5 + s.cpu.reg 18) rfl
    (y:=quiet e 220) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op222 (ha : Admitted e m a) (h : At e 222 s) (r : Read a p)
    (loc : s.cpu.reg 5 + 0 = addr p) :
    ∃ t : Final, At e 226 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 222 false p 8] ∧
      Put s.cpu t.cpu 5 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 5 (by decide) 5 0
    (width222 e.pr) (decode222 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op226 (ha : Admitted e m a) (h : At e 226 s) :
    ∃ t : Final, At e 228 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 226] ∧
      Put s.cpu t.cpu 6 (addr missing) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width226 e.pr) (decode226 _ _ h.ready.board)
    (lantern_seen_size.retireCLi s.sail s.cpu h.ready.agree h.ready.board 6 63) rfl 6 (by decide) (addr missing) rfl
    (y:=quiet e 226) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op228 (ha : Admitted e m a) (h : At e 228 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 5 = s.cpu.reg 6) ↔ flag) :
    ∃ t : Final, At e (if flag then 316 else 232) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 228] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 316 else 232)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 5 6 88 .BEQ) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_validator_room.retireBeq _ _ r.agree r.board 5 6 88
      (by decide) hp
    refine ⟨v,w,f,?_,d⟩
    have eq : cpuStep s.cpu (br 5 6 88 .BEQ) =
        lantern_validator_room.cpuStep s.cpu (lantern_validator_room.branch 5 6 88 .BEQ) := by
      change (if decide (s.cpu.reg 5 = s.cpu.reg 6) then {s.cpu with pc := s.cpu.pc + (88#13).signExtend 64}
        else cpuAdvance s.cpu 4) = lantern_validator_room.branchCpu s.cpu (p:=s.cpu.reg 5 = s.cpu.reg 6) 88
      simp only [lantern_validator_room.branchCpu,decide_eq_true_eq];split <;> rfl
    rw [eq];exact g
  have act : cpuStep s.cpu (br 5 6 88 .BEQ) = c := by
    change (if decide (s.cpu.reg 5 = s.cpu.reg 6) then {s.cpu with pc := s.cpu.pc + (88#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width228 _) (decode228 _ _ r.board) rt rfl act r.code (quiet e 228)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op316 (ha : Admitted e m a) (h : At e 316 s) :
    ∃ t : Final, At e 318 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 316] ∧
      Put s.cpu t.cpu 22 (s.cpu.reg 22 + 1) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width316 e.pr) (decode316 _ _ h.ready.board)
    (lantern_seen_size.retireCAddi s.sail s.cpu h.ready.agree h.ready.board 22 1) rfl 22 (by decide) (s.cpu.reg 22 + 1) rfl
    (y:=quiet e 316) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

end Lantern.Proofs.RISCV64.StorePrune
