import LanternProofs.RISCV64.lantern_node_size.Traversal

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false


def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.cpu.reg 2,
    match off with
    | 0 => [⟨false, addr (a.room + 40), 8⟩]
    | 20 => [⟨false, addr (a.room + 32), 8⟩]
    | 36 => [⟨false, addr (a.room + 144), 8⟩]
    | 56 => [⟨false, addr (a.room + 136), 8⟩]
    | 80 => [⟨false, addr (a.room + 0), 8⟩]
    | 108 => [⟨false, addr (a.room + 8), 8⟩]
    | 136 => [⟨false, addr (a.room + 16), 8⟩]
    | 164 => [⟨false, addr (a.room + 24), 8⟩]
    | 192 => [⟨false, addr (a.room + 56), 8⟩]
    | 220 => [⟨false, addr (a.room + 64), 8⟩]
    | 248 => [⟨false, addr (a.room + 96), 8⟩]
    | 276 => [⟨false, addr (a.room + 104), 8⟩]
    | 304 => [⟨false, addr (a.room + 112), 8⟩]
    | 332 => [⟨false, addr (a.room + 120), 8⟩]
    | 360 => [⟨false, addr (a.room + 128), 8⟩]
    | 388 => [⟨false, addr (a.room + 48), 8⟩]
    | 414 => [⟨false, addr (a.room + 72), 8⟩]
    | 440 => [⟨false, addr (a.room + 88), 8⟩]
    | 478 => [⟨false, addr (a.room + 80), 8⟩]
    | 530 => [⟨true, addr a.size, 8⟩]
    | _ => [], none⟩

def events (e : Env) (a : Args) (path : List Nat) : List Event :=
  path.map (atOffset e a)

variable {canRead : Addr → Nat → Bool}

theorem wordIn {a : Nat} {i : Nat} (hf : Fits a 8) (hi : i < 8) : Within a 8 (addr a + addr i) := by
  simpa only [Nat.add_zero] using addr_within_sub hf (off := 0) (by decide) hi

theorem ramOfBytes (a : Nat) (hf : Fits a 8) (h : ∀ p, Within a 8 p → RAMWindow p 1) :
    RAMWindow (addr a) 8 := by
  have hlo := h _ (by simpa only [BitVec.add_zero] using wordIn hf (i := 0) (by decide))
  have hhi := h _ (wordIn hf (i := 7) (by decide))
  have hh : (addr a + addr 7).toNat = (addr a).toNat + 7 := by
    unfold Fits at hf
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hlo.1, by have h' := hhi.2; rw [hh] at h'; omega⟩

variable {canRead : Addr → Nat → Bool}

theorem keepImage {b a : Addr} {m : Memory} (h : Placed canRead b m)
    (ha : Fits a.toNat 8) (v : Addr)
    (hd : ∀ q, Within a.toNat 8 q → ¬Within b.toNat 542 q) :
    Placed canRead b (store64Mem m a v) := by
  refine ⟨h.window, h.aligned, (fun j hj => ?_), h.mapped⟩
  have haddr : addr a.toNat = a := by simp [addr]
  rw [← haddr, store64Mem_outside _ _ _ ha _ ?_, h.loaded j hj]
  intro hda
  have hcode := pcNat h (by omega : j < 544)
  exact hd _ hda (by unfold Within; rw [hcode]; omega)

theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]


def Preserved (e : Env) (s : CPU) : Prop :=
  ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 28 → r ≠ 10 → s.reg r = e.cpu.reg r

theorem Preserved.put {e : Env} {s : CPU} (h : Preserved e s) (n : Nat)
    (rd : Reg) (v : Addr) (hm : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 10) :
    Preserved e (cpuPut (cpuAdvance s n) rd v) := by
  intro r h5 h6 h7 h28 h10
  rw [putOther s n rd r v (by rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption)]
  exact h _ h5 h6 h7 h28 h10

theorem Preserved.sp {e : Env} {s : CPU} (h : Preserved e s) : s.reg 2 = e.cpu.reg 2 :=
  h 2 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Preserved.ra {e : Env} {s : CPU} (h : Preserved e s) : s.reg 1 = e.cpu.reg 1 :=
  h 1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Preserved.output {e : Env} {s : CPU} (h : Preserved e s) : s.reg 11 = e.cpu.reg 11 :=
  h 11 (by decide) (by decide) (by decide) (by decide) (by decide)

structure Prefix (e : Env) {off : Nat} (c : Cursor e.canRead e.base off) (es : List Event) : Prop where
  walk : ∀ {mf sf tail}, SailWalk e.canRead c.m c.s mf sf tail →
    SailWalk e.canRead e.sail e.cpu mf sf (es ++ tail)
  sys : SystemRegistersAgree e.sail c.m
  regs : Preserved e c.s

theorem initial (e : Env) (c : Cursor e.canRead e.base 0) (hm : c.m = e.sail)
    (hc : c.s = e.cpu) : Prefix e c [] := by
  refine ⟨?_, ?_, fun r _ _ _ _ _ => by rw [hc]⟩
  · intro mf sf tail hw
    simpa only [hm, hc, List.nil_append] using hw
  · rw [hm]
    exact fun _ _ => rfl

theorem Prefix.advance {e : Env} {off off' : Nat} {c : Cursor e.canRead e.base off}
    {es : List Event} {i : instruction} (h : Prefix e c es) (t : Transition (off' := off') c i)
    (hn : isRetIns i = false) (ha : accesses c.s i = (atOffset e a off).accesses)
    (hr : Preserved e (cpuStep c.s i)) : Prefix e t.next (es ++ [atOffset e a off]) := by
  refine ⟨?_, h.sys.trans t.system, t.cpu.symm ▸ hr⟩
  intro mf sf tail hw
  have he : (⟨c.s.pc, c.s.reg 2, accesses c.s i, none⟩ : Event) = atOffset e a off := by
    rw [c.pc, h.regs.sp, ha]
    rfl
  simpa only [List.append_assoc, List.singleton_append] using h.walk (chain t hn hw he)

theorem pcEven {canRead : Addr → Nat → Bool} {b : Addr} {o : Nat}
    (c : Cursor canRead b o) (ho : o < 542) (he : o % 2 = 0) : c.s.pc.toNat % 2 = 0 := by
  rw [c.pc, pcNat c.placed (by omega : o < 544)]
  have := c.placed.aligned
  omega

theorem pcOffset {canRead : Addr → Nat → Bool} {b : Addr} {o n : Nat}
    (c : Cursor canRead b o) :
    c.s.pc + addr n = b + addr (o + n) := by rw [c.pc, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem branchTaken (s : CPU) (x y : Reg) (imm : BitVec 13) (op : bop)
    (hb : (match op with
          | .BEQ => decide (s.reg x = s.reg y)
          | .BNE => decide (s.reg x ≠ s.reg y)
          | .BLTU => decide ((s.reg x).toNat < (s.reg y).toNat)
          | _ => false) = true) :
    cpuStep s (br x y imm op) = { s with pc := s.pc + imm.signExtend 64 } := by
  simp only [cpuStep]
  exact ite_eq_left hb

theorem branchPass (s : CPU) (x y : Reg) (imm : BitVec 13) (op : bop)
    (hb : (match op with
          | .BEQ => decide (s.reg x = s.reg y)
          | .BNE => decide (s.reg x ≠ s.reg y)
          | .BLTU => decide ((s.reg x).toNat < (s.reg y).toNat)
          | _ => false) = false) :
    cpuStep s (br x y imm op) = cpuAdvance s 4 := by
  simp only [cpuStep]
  apply ite_eq_right
  intro ht
  cases hb.symm.trans ht

theorem roomRead (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) {o : Nat} (ho : o + 8 ≤ 152) :
    RAMWindow (addr (a.room + o)) 8 ∧ canReadSpan e.canRead (addr (a.room + o)) 8 = true ∧
      read64Mem e.cpu.mem (addr (a.room + o)) = addr (u64At m (a.room + o)) := by
  have hf : Fits (a.room + o) 8 := by have h := he.2.1; change Fits a.room 152 at h; unfold Fits at *; omega
  have hroom (q : Addr) (hq : Within (a.room + o) 8 q) : readable m a q := by
    unfold readable Within at *
    change a.room ≤ q.toNat ∧ q.toNat < a.room + 152
    omega
  refine ⟨ramOfBytes _ hf (fun q h => ha.1.dataRAM _ (ha.2.readPerm _ (hroom _ h))), ?_, ?_⟩
  · apply bytePermissions
    exact fun j hj => ha.2.readPerm _ (hroom _ (wordIn hf hj))
  · rw [funext ha.2.memory, read64Mem_eq_ofNat_u64At _ _ hf]

structure Point (e : Env) (off : Nat) (trace : List Event) where
  cursor : Cursor e.canRead e.base off
  walked : Prefix e cursor trace
  memory : cursor.s.mem = e.cpu.mem

def enter (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a) :
    Point e 0 [] := by
  obtain ⟨hm, hv⟩ := ha
  let c : Cursor e.canRead e.base 0 := ⟨e.sail, e.cpu,
    hm.board ▸ hv.board, (by change StateAgrees e.canRead e.sail e.cpu; rw [← hm.view]; exact hv.view),
    hm.placed ▸ hv.placed, by rw [hv.pc, hm.entryOffset]⟩
  exact ⟨c, initial e c rfl rfl, rfl⟩

def Point.advance {e : Env} {a : Args} {o q : Nat} {trace : List Event}
    (p : Point e o trace) {i : instruction} (t : Transition (off' := q) p.cursor i)
    (hr : isRetIns i = false) (ha : accesses p.cursor.s i = (atOffset e a o).accesses)
    (hp : Preserved e (cpuStep p.cursor.s i)) (hm : (cpuStep p.cursor.s i).mem = p.cursor.s.mem) :
    Point e q (trace ++ [atOffset e a o]) :=
  ⟨t.next, p.walked.advance t hr ha hp, (congrArg CPU.mem t.cpu).trans (hm.trans p.memory)⟩

theorem loadAt (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) {off : Nat} {trace : List Event}
    (p : Point e off trace) (dst : Reg) (disp : Nat) (hdisp : disp + 8 ≤ 152)
    (hal : disp % 8 = 0) (hEven : off % 2 = 0) (hFit : off + 4 ≤ 542)
    (hwide : isRVC (half off) = false)
    (hdecode : Dec32 p.cursor.m off (loadRoom dst (BitVec.ofNat 12 disp)))
    (hacc : (atOffset e a off).accesses = [⟨false, addr (a.room + disp), 8⟩])
    (hdst : dst = 5 ∨ dst = 6 ∨ dst = 7 ∨ dst = 28 ∨ dst = 10)
    (hin : p.cursor.s.reg 10 = addr a.room) :
    ∃ q : Point e (off + 4) (trace ++ [atOffset e a off]),
      q.cursor.s = cpuPut (cpuAdvance p.cursor.s 4) dst (addr (u64At m (a.room + disp))) := by
  obtain ⟨window, canRead, val⟩ := roomRead e m a ha he hdisp
  have baseFit : Fits a.room 152 := he.2.1
  have offsetNorm : (BitVec.ofNat 12 disp).signExtend 64 = addr disp := by
    have h : disp < 2 ^ 11 := by omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend]
    simp [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : disp < 2 ^ 12),
      Nat.mod_eq_of_lt (by omega : disp < 2 ^ 64), h]
  have addrAt : p.cursor.s.reg 10 + (BitVec.ofNat 12 disp).signExtend 64 = addr (a.room + disp) := by
    rw [hin, offsetNorm, ← BitVec.ofNat_add]
  have align : (addr (a.room + disp)).toNat % 8 = 0 := by
    rw [addr_exact (by unfold Fits at baseFit; omega)]
    have := he.1
    omega
  let c := p.cursor
  let code := loadRoom dst (BitVec.ofNat 12 disp)
  have hst : cpuStep c.s code = cpuPut (cpuAdvance c.s 4) dst (addr (u64At m (a.room + disp))) := by
    change cpuPut (cpuAdvance c.s 4) dst
      (read64Mem p.cursor.s.mem (p.cursor.s.reg 10 + (BitVec.ofNat 12 disp).signExtend 64)) = _
    rw [addrAt, p.memory, val]
  obtain ⟨t⟩ := transition32 c code (o' := off + 4) hEven hFit hwide hdecode
    (retireLoad c.m c.s c.agree c.board dst (BitVec.ofNat 12 disp) (addrAt.symm ▸ window)
      (addrAt.symm ▸ align) (addrAt.symm ▸ canRead))
    (by rw [hst, cpuPut_pc]; exact advanceAt c.pc 4)
    (by rw [hst, cpuPut_mem, cpuAdvance_mem]; exact c.placed)
  have tac : accesses c.s code = (atOffset e a off).accesses := by
    change [DataAccess.mk false (p.cursor.s.reg 10 + (BitVec.ofNat 12 disp).signExtend 64) 8] = _
    rw [addrAt, hacc]
  refine ⟨p.advance t rfl tac ?_ ?_, t.cpu.trans hst⟩
  · rw [hst]
    exact p.walked.regs.put 4 _ _ hdst
  · rw [hst, cpuPut_mem, cpuAdvance_mem]

end Lantern.Proofs.RISCV64.lantern_node_size
