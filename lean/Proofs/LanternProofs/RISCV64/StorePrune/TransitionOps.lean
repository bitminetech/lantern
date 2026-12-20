import LanternProofs.RISCV64.StorePrune.Scan
import LanternProofs.RISCV64.StorePrune.Decode6
import LanternProofs.RISCV64.StorePrune.Decode7
import LanternProofs.RISCV64.StorePrune.Decode10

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

theorem op142 (ha : Admitted e m a) (h : At e 142 s)
    (flag : Prop) [Decidable flag] (test : ((s.cpu.reg 19).toNat ≤ (s.cpu.reg 22).toNat) ↔ flag) :
    ∃ t : Final, At e (if flag then 210 else 146) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 142] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 210 else 146)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 22 19 68 .BGEU) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_seen_size.retireBgeu _ _ r.agree r.board 22 19 68
      (by decide) hp
    exact ⟨v,w,f,g,d⟩
  have act : cpuStep s.cpu (br 22 19 68 .BGEU) = c := by
    change (if decide ((s.cpu.reg 19).toNat ≤ (s.cpu.reg 22).toNat) then {s.cpu with pc := s.cpu.pc + (68#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width142 _) (decode142 _ _ r.board) rt rfl act r.code (quiet e 142)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op212 (ha : Admitted e m a) (h : At e 212 s)
    (flag : Prop) [Decidable flag] (test : ((s.cpu.reg 19).toNat ≤ (s.cpu.reg 22).toNat) ↔ flag) :
    ∃ t : Final, At e (if flag then 320 else 216) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 212] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 320 else 216)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 22 19 108 .BGEU) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_seen_size.retireBgeu _ _ r.agree r.board 22 19 108
      (by decide) hp
    exact ⟨v,w,f,g,d⟩
  have act : cpuStep s.cpu (br 22 19 108 .BGEU) = c := by
    change (if decide ((s.cpu.reg 19).toNat ≤ (s.cpu.reg 22).toNat) then {s.cpu with pc := s.cpu.pc + (108#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width212 _) (decode212 _ _ r.board) rt rfl act r.code (quiet e 212)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op210 (ha : Admitted e m a) (h : At e 210 s) :
    ∃ t : Final, At e 212 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 210] ∧
      Put s.cpu t.cpu 22 (s.cpu.reg 20) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width210 e.pr) (decode210 _ _ h.ready.board)
    (lantern_seen_size.retireCMv s.sail s.cpu h.ready.agree h.ready.board 22 20) rfl 22 (by decide) (s.cpu.reg 20) rfl
    (y:=quiet e 210) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op320 (ha : Admitted e m a) (h : At e 320 s) (r : Read a p)
    (loc : s.cpu.reg 9 + 288 = addr p) :
    ∃ t : Final, At e 324 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 320 false p 8] ∧
      Put s.cpu t.cpu 6 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 6 (by decide) 9 288
    (width320 e.pr) (decode320 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op324 (ha : Admitted e m a) (h : At e 324 s) (r : Read a p)
    (loc : s.cpu.reg 9 + 280 = addr p) :
    ∃ t : Final, At e 328 t ∧ Segment e s.sail s.cpu t.sail t.cpu [rwEvent e 324 false p 8] ∧
      Put s.cpu t.cpu 5 (addr (u64At s.cpu.mem p)) := by
  obtain ⟨v,c,rc,w,g⟩ := load8 ha h.ready h.sp (by decide) (by decide) 5 (by decide) 9 280
    (width324 e.pr) (decode324 _ _ h.ready.board) p r.fit r.aligned
    (fun q hq => ha.entry.readPerm q (r.inside q hq)) loc
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op328 (ha : Admitted e m a) (h : At e 328 s) :
    ∃ t : Final, At e 330 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 328] ∧
      Put s.cpu t.cpu 5 (s.cpu.reg 5 + s.cpu.reg 9) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width328 e.pr) (decode328 _ _ h.ready.board)
    (lantern_seen_size.retireCAdd s.sail s.cpu h.ready.agree h.ready.board 5 9) rfl 5 (by decide) (s.cpu.reg 5 + s.cpu.reg 9) rfl
    (y:=quiet e 328) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

end Lantern.Proofs.RISCV64.StorePrune
