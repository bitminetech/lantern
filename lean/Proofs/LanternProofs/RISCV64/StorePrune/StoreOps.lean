import LanternProofs.RISCV64.StorePrune.Write
import LanternProofs.RISCV64.StorePrune.Decode11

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

theorem op330 (ha : Admitted e m a) (h : At e 330 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 6 = s.cpu.reg 0) ↔ flag) :
    ∃ t : Final, At e (if flag then 362 else 334) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 330] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 362 else 334)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 6 0 32 .BEQ) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_validator_room.retireBeq _ _ r.agree r.board 6 0 32
      (by decide) hp
    refine ⟨v,w,f,?_,d⟩
    have eq : cpuStep s.cpu (br 6 0 32 .BEQ) =
        lantern_validator_room.cpuStep s.cpu (lantern_validator_room.branch 6 0 32 .BEQ) := by
      change (if decide (s.cpu.reg 6 = s.cpu.reg 0) then {s.cpu with pc := s.cpu.pc + (32#13).signExtend 64}
        else cpuAdvance s.cpu 4) = lantern_validator_room.branchCpu s.cpu (p:=s.cpu.reg 6 = s.cpu.reg 0) 32
      simp only [lantern_validator_room.branchCpu,decide_eq_true_eq];split <;> rfl
    rw [eq];exact g
  have act : cpuStep s.cpu (br 6 0 32 .BEQ) = c := by
    change (if decide (s.cpu.reg 6 = s.cpu.reg 0) then {s.cpu with pc := s.cpu.pc + (32#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width330 _) (decode330 _ _ r.board) rt rfl act r.code (quiet e 330)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op366 (ha : Admitted e m a) (h : At e 366 s) :
    ∃ t : Final, At e 368 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 366] ∧
      Put s.cpu t.cpu 10 (0) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width366 e.pr) (decode366 _ _ h.ready.board)
    (lantern_seen_size.retireCLi s.sail s.cpu h.ready.agree h.ready.board 10 0) rfl 10 (by decide) (0) rfl
    (y:=quiet e 366) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op202 (ha : Admitted e m a) (h : At e 202 s) (r : Write a p)
    (loc : s.cpu.reg 6 + 0 = addr p) (bound : k < 2^64) (val : s.cpu.reg 5 = addr k) :
    ∃ t : Final, At e 206 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 202 true p 8] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨u,t,rt,l,g,w⟩ := dataWrite ha h.ready h.sp (by decide) (by decide) 5 6 0
    (width202 e.pr) (decode202 _ _ h.ready.board) r.fit r.aligned
    (fun _ hz => (ha.entry.writePerm _ (r.valid _ hz)).1) (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) loc bound val
  exact ⟨⟨u,t⟩,⟨rt,(g 2).trans h.sp,fun _ hj => keepFrame ha h r w hj,
    (g 3).trans h.k3,(g 4).trans h.k4,(g 8).trans h.k8,(g 27).trans h.k27⟩,l,g,w⟩

theorem op350 (ha : Admitted e m a) (h : At e 350 s) (r : Write a p)
    (loc : s.cpu.reg 5 + 8 = addr p) (bound : k < 2^64) (val : s.cpu.reg 7 = addr k) :
    ∃ t : Final, At e 354 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 350 true p 8] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨u,t,rt,l,g,w⟩ := dataWrite ha h.ready h.sp (by decide) (by decide) 7 5 8
    (width350 e.pr) (decode350 _ _ h.ready.board) r.fit r.aligned
    (fun _ hz => (ha.entry.writePerm _ (r.valid _ hz)).1) (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) loc bound val
  exact ⟨⟨u,t⟩,⟨rt,(g 2).trans h.sp,fun _ hj => keepFrame ha h r w hj,
    (g 3).trans h.k3,(g 4).trans h.k4,(g 8).trans h.k8,(g 27).trans h.k27⟩,l,g,w⟩

theorem op362 (ha : Admitted e m a) (h : At e 362 s) (r : Write a p)
    (loc : s.cpu.reg 9 + 272 = addr p) (bound : k < 2^64) (val : s.cpu.reg 23 = addr k) :
    ∃ t : Final, At e 366 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 362 true p 8] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨u,t,rt,l,g,w⟩ := dataWrite ha h.ready h.sp (by decide) (by decide) 23 9 272
    (width362 e.pr) (decode362 _ _ h.ready.board) r.fit r.aligned
    (fun _ hz => (ha.entry.writePerm _ (r.valid _ hz)).1) (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) loc bound val
  exact ⟨⟨u,t⟩,⟨rt,(g 2).trans h.sp,fun _ hj => keepFrame ha h r w hj,
    (g 3).trans h.k3,(g 4).trans h.k4,(g 8).trans h.k8,(g 27).trans h.k27⟩,l,g,w⟩

end Lantern.Proofs.RISCV64.StorePrune
