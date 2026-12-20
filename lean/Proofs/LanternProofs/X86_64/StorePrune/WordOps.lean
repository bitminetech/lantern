import LanternProofs.X86_64.StorePrune.Payload

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

private theorem step_i304_iter (s : Cpu) (live : s.ms = none)
    (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step i304 s =
      { s with
        regs := ((s.regs.set .rsi (s.regs.get .rsi + 8#64)).set .rdi (s.regs.get .rdi + 8#64)).set .rcx
          (s.regs.get .rcx - 1#64)
        mem := s.mem.writeSize .q (s.regs.get .rdi) (s.mem.readSize .q (s.regs.get .rsi)) } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have nz' : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne nz
  simp (config := {decide := true}) [X86.step, hstop, nz',
    stringIter, RepPrefix.terminates, df, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Value.writeView, Size.bytes]

private theorem step_i304_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step i304 s = { s with rip := s.rip + 3#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have z' : (s.regs.get .rcx == 0#64) = true := beq_iff_eq.mpr z
  simp (config := {decide := true}) [X86.step, hstop, z', Cpu.setRip]


theorem op304 (ha : Admitted e m a) (h : At e 304 s)
    (rp : Read a p) (wp : Write a j)
    (src : s.regs.get .rsi = addr p) (dst : s.regs.get .rdi = addr j)
    (nz : s.regs.get .rcx ≠ 0) :
    ∃ t, At e 304 t ∧ Segment e s t [entry e 304 i304] [rd p 8,wr j 8] ∧
      t.regs.get .rsi = s.regs.get .rsi + 8 ∧ t.regs.get .rdi = s.regs.get .rdi + 8 ∧
      t.regs.get .rcx = s.regs.get .rcx - 1 ∧
      (∀ g, g ≠ .rsi → g ≠ .rdi → g ≠ .rcx → t.regs.get g = s.regs.get g) ∧
      Stored (bytes s) (bytes t) j 8 (u64At (bytes s) p) := by
  have acc : fnAccessOf i304 s = [rd p 8,wr j 8] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,i304,src,dst,Size.bytes,rd,wr,
      show (s.regs.get .rcx = 0#64) ↔ False from iff_false_intro nz]
  generalize eq : step i304 s = t
  have pre := single ha h.ready i304 rfl (by decide) ⟨rfl,rfl⟩ eq.symm acc
  rw [step_i304_iter _ h.ready.live nz h.ready.df] at eq
  have mem : t.mem = s.mem.writeSize .q (addr j) (addr (u64At s.mem.read p)) := by
    rw [← eq];simp only [src,dst,readWord rp.fit rfl]
  have stored := wroteQ wp.fit (GetCurrentStoreEpoch.u64At_lt _ _) mem
  have other (g : GPR) (hs : g ≠ .rsi) (hd : g ≠ .rdi) (hc : g ≠ .rcx) :
      t.regs.get g = s.regs.get g := by
    rw [← eq];cases g <;> first | rfl | contradiction
  have ready : Ready e 304 t := by
    refine ⟨by rw [← eq];exact h.ready.pc,by rw [← eq];exact h.ready.live,by rw [← eq];exact h.ready.df,?_,?_⟩
    · unfold shallow;rw [other _ (by decide) (by decide) (by decide)];exact h.ready.depth
    · intro q hq
      exact (stored.away _ (fun hw => ha.entry.dataApart _ (wp.valid _ hw) hq)).trans (h.ready.stable q hq)
  exact ⟨t,⟨ready,(other _ (by decide) (by decide) (by decide)).trans h.sp,fun _ hj => keepFrame ha h wp stored hj⟩,
    pre,by rw [← eq];rfl,by rw [← eq];rfl,by rw [← eq];rfl,other,stored⟩

theorem op304End (ha : Admitted e m a) (h : At e 304 s) (z : s.regs.get .rcx = 0) :
    ∃ t, At e 307 t ∧ Segment e s t [entry e 304 i304] [] ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  have acc : fnAccessOf i304 s = [] := by
    simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,i304,z]
  generalize eq : step i304 s = t
  have pre := single ha h.ready i304 rfl (by decide) ⟨rfl,rfl⟩ eq.symm acc
  rw [step_i304_done _ h.ready.live z] at eq
  rw [← eq] at pre
  have ready : Ready e 307 {s with rip := s.rip + 3#64} :=
    h.ready.change (n:=3) rfl h.ready.live rfl rfl rfl
  exact ⟨_,h.change ready rfl rfl,pre,rfl,rfl⟩

end Lantern.Proofs.X86_64.StorePrune
