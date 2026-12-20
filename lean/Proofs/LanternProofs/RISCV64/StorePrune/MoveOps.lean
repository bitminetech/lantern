import LanternProofs.RISCV64.StorePrune.Skip
import LanternProofs.RISCV64.StorePrune.Decode8
import LanternProofs.RISCV64.StorePrune.Decode9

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

theorem op232 (ha : Admitted e m a) (h : At e 232 s) (strideEq : s.cpu.reg 31 = addr (stride a.preset)) :
    ∃ t : Final, At e 236 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 232] ∧
      Put s.cpu t.cpu 6 (s.cpu.reg 22 * s.cpu.reg 31) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width232 e.pr) (decode232 _ _ h.ready.board)
    (lantern_seen_size.retireMultiply s.sail s.cpu h.ready.agree h.ready.board 6 22 31 lantern_store_size.mulOp) rfl 6 (by decide) (s.cpu.reg 22 * s.cpu.reg 31) (by
      change cpuPut (cpuAdvance s.cpu 4) 6 (mult_to_bits_half (l := 64) .Signed .Signed (s.cpu.reg 22) (s.cpu.reg 31) .Low) = _
      rw [strideEq,show stride a.preset = StoreSize.nodeStride a.preset by cases a.preset <;> rfl,lantern_store_size.mul_stride]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod,Nat.mul_mod_mod])
    (y:=quiet e 232) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op236 (ha : Admitted e m a) (h : At e 236 s) :
    ∃ t : Final, At e 238 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 236] ∧
      Put s.cpu t.cpu 6 (s.cpu.reg 6 + s.cpu.reg 21) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width236 e.pr) (decode236 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 6 21) rfl 6 (by decide) (s.cpu.reg 6 + s.cpu.reg 21) rfl
    (y:=quiet e 236) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op238 (ha : Admitted e m a) (h : At e 238 s) (strideEq : s.cpu.reg 31 = addr (stride a.preset)) :
    ∃ t : Final, At e 242 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 238] ∧
      Put s.cpu t.cpu 7 (s.cpu.reg 5 * s.cpu.reg 31) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width238 e.pr) (decode238 _ _ h.ready.board)
    (lantern_seen_size.retireMultiply s.sail s.cpu h.ready.agree h.ready.board 7 5 31 lantern_store_size.mulOp) rfl 7 (by decide) (s.cpu.reg 5 * s.cpu.reg 31) (by
      change cpuPut (cpuAdvance s.cpu 4) 7 (mult_to_bits_half (l := 64) .Signed .Signed (s.cpu.reg 5) (s.cpu.reg 31) .Low) = _
      rw [strideEq,show stride a.preset = StoreSize.nodeStride a.preset by cases a.preset <;> rfl,lantern_store_size.mul_stride]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod,Nat.mul_mod_mod])
    (y:=quiet e 238) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op242 (ha : Admitted e m a) (h : At e 242 s) :
    ∃ t : Final, At e 244 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 242] ∧
      Put s.cpu t.cpu 7 (s.cpu.reg 7 + s.cpu.reg 21) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width242 e.pr) (decode242 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 7 21) rfl 7 (by decide) (s.cpu.reg 7 + s.cpu.reg 21) rfl
    (y:=quiet e 242) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op244 (ha : Admitted e m a) (h : At e 244 s) :
    ∃ t : Final, At e 246 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 244] ∧
      Put s.cpu t.cpu 28 (addr missing) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width244 e.pr) (decode244 _ _ h.ready.board)
    (lantern_seen_size.retireCLi s.sail s.cpu h.ready.agree h.ready.board 28 63) rfl 28 (by decide) (addr missing) rfl
    (y:=quiet e 244) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op246 (ha : Admitted e m a) (h : At e 246 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 22 = s.cpu.reg 20) ↔ flag) :
    ∃ t : Final, At e (if flag then 262 else 250) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 246] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 262 else 250)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 22 20 16 .BEQ) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_validator_room.retireBeq _ _ r.agree r.board 22 20 16
      (by decide) hp
    refine ⟨v,w,f,?_,d⟩
    have eq : cpuStep s.cpu (br 22 20 16 .BEQ) =
        lantern_validator_room.cpuStep s.cpu (lantern_validator_room.branch 22 20 16 .BEQ) := by
      change (if decide (s.cpu.reg 22 = s.cpu.reg 20) then {s.cpu with pc := s.cpu.pc + (16#13).signExtend 64}
        else cpuAdvance s.cpu 4) = lantern_validator_room.branchCpu s.cpu (p:=s.cpu.reg 22 = s.cpu.reg 20) 16
      simp only [lantern_validator_room.branchCpu,decide_eq_true_eq];split <;> rfl
    rw [eq];exact g
  have act : cpuStep s.cpu (br 22 20 16 .BEQ) = c := by
    change (if decide (s.cpu.reg 22 = s.cpu.reg 20) then {s.cpu with pc := s.cpu.pc + (16#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width246 _) (decode246 _ _ r.board) rt rfl act r.code (quiet e 246)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op250 (ha : Admitted e m a) (h : At e 250 s) (r : Read a p)
    (loc : s.cpu.reg 6 + 80 = addr p) :
    ∃ t : Final, At e 254 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 250 false p 8] ∧
      Put s.cpu t.cpu 29 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 29 (by decide) 6 80
    (width250 e.pr) (decode250 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op254 (ha : Admitted e m a) (h : At e 254 s) :
    ∃ t : Final, At e 256 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 254] ∧
      Put s.cpu t.cpu 29 (s.cpu.reg 29 <<< (3 : Nat)) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width254 e.pr) (decode254 _ _ h.ready.board)
    (lantern_seen_size.retireCSll s.sail s.cpu h.ready.agree h.ready.board 29 3) rfl 29 (by decide) (s.cpu.reg 29 <<< (3 : Nat)) rfl
    (y:=quiet e 254) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op256 (ha : Admitted e m a) (h : At e 256 s) :
    ∃ t : Final, At e 258 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 256] ∧
      Put s.cpu t.cpu 29 (s.cpu.reg 29 + s.cpu.reg 18) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width256 e.pr) (decode256 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 29 18) rfl 29 (by decide) (s.cpu.reg 29 + s.cpu.reg 18) rfl
    (y:=quiet e 256) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op258 (ha : Admitted e m a) (h : At e 258 s) (r : Read a p)
    (loc : s.cpu.reg 29 + 0 = addr p) :
    ∃ t : Final, At e 262 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 258 false p 8] ∧
      Put s.cpu t.cpu 28 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 28 (by decide) 29 0
    (width258 e.pr) (decode258 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op262 (ha : Admitted e m a) (h : At e 262 s) (r : Read a p)
    (loc : s.cpu.reg 6 + 264 = addr p) :
    ∃ t : Final, At e 266 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 262 false p 8] ∧
      Put s.cpu t.cpu 12 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 12 (by decide) 6 264
    (width262 e.pr) (decode262 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op266 (ha : Admitted e m a) (h : At e 266 s) :
    ∃ t : Final, At e 268 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 266] ∧
      Put s.cpu t.cpu 29 (addr missing) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width266 e.pr) (decode266 _ _ h.ready.board)
    (lantern_seen_size.retireCLi s.sail s.cpu h.ready.agree h.ready.board 29 63) rfl 29 (by decide) (addr missing) rfl
    (y:=quiet e 266) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op268 (ha : Admitted e m a) (h : At e 268 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 12 = s.cpu.reg 29) ↔ flag) :
    ∃ t : Final, At e (if flag then 278 else 272) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 268] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 278 else 272)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 12 29 10 .BEQ) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_validator_room.retireBeq _ _ r.agree r.board 12 29 10
      (by decide) hp
    refine ⟨v,w,f,?_,d⟩
    have eq : cpuStep s.cpu (br 12 29 10 .BEQ) =
        lantern_validator_room.cpuStep s.cpu (lantern_validator_room.branch 12 29 10 .BEQ) := by
      change (if decide (s.cpu.reg 12 = s.cpu.reg 29) then {s.cpu with pc := s.cpu.pc + (10#13).signExtend 64}
        else cpuAdvance s.cpu 4) = lantern_validator_room.branchCpu s.cpu (p:=s.cpu.reg 12 = s.cpu.reg 29) 10
      simp only [lantern_validator_room.branchCpu,decide_eq_true_eq];split <;> rfl
    rw [eq];exact g
  have act : cpuStep s.cpu (br 12 29 10 .BEQ) = c := by
    change (if decide (s.cpu.reg 12 = s.cpu.reg 29) then {s.cpu with pc := s.cpu.pc + (10#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width268 _) (decode268 _ _ r.board) rt rfl act r.code (quiet e 268)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op272 (ha : Admitted e m a) (h : At e 272 s) :
    ∃ t : Final, At e 274 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 272] ∧
      Put s.cpu t.cpu 12 (s.cpu.reg 12 <<< (3 : Nat)) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width272 e.pr) (decode272 _ _ h.ready.board)
    (lantern_seen_size.retireCSll s.sail s.cpu h.ready.agree h.ready.board 12 3) rfl 12 (by decide) (s.cpu.reg 12 <<< (3 : Nat)) rfl
    (y:=quiet e 272) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op274 (ha : Admitted e m a) (h : At e 274 s) :
    ∃ t : Final, At e 276 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 274] ∧
      Put s.cpu t.cpu 12 (s.cpu.reg 12 + s.cpu.reg 18) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width274 e.pr) (decode274 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 12 18) rfl 12 (by decide) (s.cpu.reg 12 + s.cpu.reg 18) rfl
    (y:=quiet e 274) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op276 (ha : Admitted e m a) (h : At e 276 s) (r : Read a p)
    (loc : s.cpu.reg 12 + 0 = addr p) :
    ∃ t : Final, At e 278 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 276 false p 8] ∧
      Put s.cpu t.cpu 12 (addr (u64At s.cpu.mem p)) := by
  let op := instruction.Make_instruction_C (.C_LD (0,.Cregidx 4,.Cregidx 4))
  have addrEq : s.cpu.reg 12 + (0#12).signExtend 64 = addr p := loc
  obtain ⟨win,al,perm⟩ := span r.fit (fun _ hz => ha.entry.readPerm _ (r.inside _ hz))
    (by decide) r.aligned addrEq
  have rt : Retired s.sail s.cpu 2 op := by
    obtain ⟨u,w,f,g,d⟩ := retire_load_8_expanded s.sail s.cpu h.ready.agree h.ready.board
      2 op 12 12 0 win al perm (by rfl)
    exact ⟨u,w,f,g,d⟩
  have eq : cpuStep s.cpu op = cpuPut (cpuAdvance s.cpu 2) 12 (addr (u64At s.cpu.mem p)) := by
    change cpuPut (cpuAdvance s.cpu 2) 12 (read64Mem s.cpu.mem (s.cpu.reg 12 + 0)) = _
    rw [loc,read64Mem_eq_ofNat_u64At _ _ r.fit]
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) op
    (width276 e.pr) (decode276 _ _ h.ready.board) rt rfl 12 (by decide) _ eq (y:=rwEvent e 276 false p 8)
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) loc,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op278 (ha : Admitted e m a) (h : At e 278 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 6 = s.cpu.reg 7) ↔ flag) :
    ∃ t : Final, At e (if flag then 308 else 282) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 278] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 308 else 282)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 6 7 30 .BEQ) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_validator_room.retireBeq _ _ r.agree r.board 6 7 30
      (by decide) hp
    refine ⟨v,w,f,?_,d⟩
    have eq : cpuStep s.cpu (br 6 7 30 .BEQ) =
        lantern_validator_room.cpuStep s.cpu (lantern_validator_room.branch 6 7 30 .BEQ) := by
      change (if decide (s.cpu.reg 6 = s.cpu.reg 7) then {s.cpu with pc := s.cpu.pc + (30#13).signExtend 64}
        else cpuAdvance s.cpu 4) = lantern_validator_room.branchCpu s.cpu (p:=s.cpu.reg 6 = s.cpu.reg 7) 30
      simp only [lantern_validator_room.branchCpu,decide_eq_true_eq];split <;> rfl
    rw [eq];exact g
  have act : cpuStep s.cpu (br 6 7 30 .BEQ) = c := by
    change (if decide (s.cpu.reg 6 = s.cpu.reg 7) then {s.cpu with pc := s.cpu.pc + (30#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width278 _) (decode278 _ _ r.board) rt rfl act r.code (quiet e 278)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op282 (ha : Admitted e m a) (h : At e 282 s) :
    ∃ t : Final, At e 286 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 282] ∧
      Put s.cpu t.cpu 29 ((if e.pr = .mainnet then 72 else 41)) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width282 e.pr) (decode282 _ _ h.ready.board)
    (lantern_seen_size.retireAddi s.sail s.cpu h.ready.agree h.ready.board 29 0 (if e.pr = .mainnet then 72 else 41)) rfl 29 (by decide) ((if e.pr = .mainnet then 72 else 41)) (by cases e.pr <;> rfl)
    (y:=quiet e 282) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op286 (ha : Admitted e m a) (h : At e 286 s) :
    ∃ t : Final, At e 288 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 286] ∧
      Put s.cpu t.cpu 30 (s.cpu.reg 6) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width286 e.pr) (decode286 _ _ h.ready.board)
    (lantern_seen_size.retireCMv s.sail s.cpu h.ready.agree h.ready.board 30 6) rfl 30 (by decide) (s.cpu.reg 6) rfl
    (y:=quiet e 286) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op288 (ha : Admitted e m a) (h : At e 288 s) :
    ∃ t : Final, At e 290 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 288] ∧
      Put s.cpu t.cpu 16 (s.cpu.reg 7) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width288 e.pr) (decode288 _ _ h.ready.board)
    (lantern_seen_size.retireCMv s.sail s.cpu h.ready.agree h.ready.board 16 7) rfl 16 (by decide) (s.cpu.reg 7) rfl
    (y:=quiet e 288) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op308 (ha : Admitted e m a) (h : At e 308 s) (r : Write a p)
    (loc : s.cpu.reg 7 + 80 = addr p) (bound : k < 2^64) (val : s.cpu.reg 28 = addr k) :
    ∃ t : Final, At e 312 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 308 true p 8] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨u,t,rt,l,g,w⟩ := dataWrite ha h.ready h.sp (by decide) (by decide) 28 7 80
    (width308 e.pr) (decode308 _ _ h.ready.board) r.fit r.aligned
    (fun _ hz => (ha.entry.writePerm _ (r.valid _ hz)).1) (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) loc bound val
  exact ⟨⟨u,t⟩,⟨rt,(g 2).trans h.sp,fun _ hj => keepFrame ha h r w hj,
    (g 3).trans h.k3,(g 4).trans h.k4,(g 8).trans h.k8,(g 27).trans h.k27⟩,l,g,w⟩

theorem op312 (ha : Admitted e m a) (h : At e 312 s) (r : Write a p)
    (loc : s.cpu.reg 7 + 264 = addr p) (bound : k < 2^64) (val : s.cpu.reg 12 = addr k) :
    ∃ t : Final, At e 316 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 312 true p 8] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨u,t,rt,l,g,w⟩ := dataWrite ha h.ready h.sp (by decide) (by decide) 12 7 264
    (width312 e.pr) (decode312 _ _ h.ready.board) r.fit r.aligned
    (fun _ hz => (ha.entry.writePerm _ (r.valid _ hz)).1) (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) loc bound val
  exact ⟨⟨u,t⟩,⟨rt,(g 2).trans h.sp,fun _ hj => keepFrame ha h r w hj,
    (g 3).trans h.k3,(g 4).trans h.k4,(g 8).trans h.k8,(g 27).trans h.k27⟩,l,g,w⟩

end Lantern.Proofs.RISCV64.StorePrune
