import LanternProofs.RISCV64.StorePrune.Payload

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

theorem op290 (ha : Admitted e m a) (h : At e 290 s) (r : Read a p)
    (loc : s.cpu.reg 30 + 0 = addr p) :
    ∃ t : Final, At e 294 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 290 false p 8] ∧
      Put s.cpu t.cpu 17 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 17 (by decide) 30 0
    (width290 e.pr) (decode290 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op294 (ha : Admitted e m a) (h : At e 294 s) (r : Write a p)
    (loc : s.cpu.reg 16 + 0 = addr p) (bound : k < 2^64) (val : s.cpu.reg 17 = addr k) :
    ∃ t : Final, At e 298 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 294 true p 8] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨u,t,rt,l,g,w⟩ := dataWrite ha h.ready h.sp (by decide) (by decide) 17 16 0
    (width294 e.pr) (decode294 _ _ h.ready.board) r.fit r.aligned
    (fun _ hz => (ha.entry.writePerm _ (r.valid _ hz)).1) (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) loc bound val
  exact ⟨⟨u,t⟩,⟨rt,(g 2).trans h.sp,fun _ hj => keepFrame ha h r w hj,
    (g 3).trans h.k3,(g 4).trans h.k4,(g 8).trans h.k8,(g 27).trans h.k27⟩,l,g,w⟩

theorem op298 (ha : Admitted e m a) (h : At e 298 s) :
    ∃ t : Final, At e 300 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 298] ∧
      Put s.cpu t.cpu 30 (s.cpu.reg 30 + 8) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width298 e.pr) (decode298 _ _ h.ready.board)
    (lantern_seen_size.retireCAddi s.sail s.cpu h.ready.agree h.ready.board 30 8) rfl 30 (by decide) (s.cpu.reg 30 + 8) rfl
    (y:=quiet e 298) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op300 (ha : Admitted e m a) (h : At e 300 s) :
    ∃ t : Final, At e 302 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 300] ∧
      Put s.cpu t.cpu 16 (s.cpu.reg 16 + 8) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width300 e.pr) (decode300 _ _ h.ready.board)
    (lantern_seen_size.retireCAddi s.sail s.cpu h.ready.agree h.ready.board 16 8) rfl 16 (by decide) (s.cpu.reg 16 + 8) rfl
    (y:=quiet e 300) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op302 (ha : Admitted e m a) (h : At e 302 s) :
    ∃ t : Final, At e 304 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 302] ∧
      Put s.cpu t.cpu 29 (s.cpu.reg 29 - 1) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width302 e.pr) (decode302 _ _ h.ready.board)
    (lantern_seen_size.retireCAddi s.sail s.cpu h.ready.agree h.ready.board 29 63) rfl 29 (by decide) (s.cpu.reg 29 - 1) (by rw [BitVec.sub_eq_add_neg];rfl)
    (y:=quiet e 302) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op304 (ha : Admitted e m a) (h : At e 304 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 29 ≠ s.cpu.reg 0) ↔ flag) :
    ∃ t : Final, At e (if flag then 290 else 308) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 304] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 290 else 308)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 29 0 8178 .BNE) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_seen_size.retireBne _ _ r.agree r.board 29 0 8178
      (by decide) hp
    exact ⟨v,w,f,g,d⟩
  have act : cpuStep s.cpu (br 29 0 8178 .BNE) = c := by
    change (if decide (s.cpu.reg 29 ≠ s.cpu.reg 0) then {s.cpu with pc := s.cpu.pc + (8178#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width304 _) (decode304 _ _ r.board) rt rfl act r.code (quiet e 304)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

end Lantern.Proofs.RISCV64.StorePrune
