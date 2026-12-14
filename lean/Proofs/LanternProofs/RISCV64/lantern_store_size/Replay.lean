import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_store_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreSize Lantern.Proofs.StoreSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false


def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.cpu.reg 2,
    match off with
    | 0 => [⟨false, addr (a.room + 8), 8⟩]
    | 16 => [⟨false, addr a.room, 8⟩]
    | 60 => [⟨true, addr a.size, 8⟩]
    | _ => [], none⟩

def events (e : Env) (a : Args) (exit : Exit) : List Event :=
  (path a.preset exit).map fun row => atOffset e a row.1

def readsNodes (exit : Exit) : Bool := prefixCount exit ≥ 8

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

variable {pr : Preset}

theorem keepImage {b a : Addr} {m : Memory} (h : Placed pr canRead b m)
    (ha : Fits a.toNat 8) (v : Addr)
    (hd : ∀ q, Within a.toNat 8 q → ¬Within b.toNat 72 q) :
    Placed pr canRead b (store64Mem m a v) := by
  refine ⟨h.window, h.aligned, (fun j hj => ?_), h.mapped⟩
  have haddr : addr a.toNat = a := by simp [addr]
  rw [← haddr, store64Mem_outside _ _ _ ha _ ?_, h.loaded j hj]
  intro hda
  have hcode := pcNat h hj
  exact hd _ hda (by unfold Within; rw [hcode]; omega)

theorem advanceAt {s : CPU} {base : Addr} {i : Nat} (h : s.pc = base + addr i) (n : Nat) :
    (cpuAdvance s n).pc = base + addr (i + n) := by rw [cpuAdvance_pc, h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem putOther (s : CPU) (bytes : Nat) (rd r : Reg) (v : Addr) (h : r ≠ rd) :
    (cpuPut (cpuAdvance s bytes) rd v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr : r = 0
  · subst r; rfl
  · have hz : r ≠ 0#5 := hr
    simp [hz, h]

theorem putSelf (s : CPU) (bytes : Nat) (rd : Reg) (v : Addr) (h : rd ≠ 0) :
    (cpuPut (cpuAdvance s bytes) rd v).reg rd = v := by
  have hz : rd ≠ 0#5 := h
  rw [cpuPut_reg]
  simp [hz]

structure Cursor (pr : Preset) (canRead : Addr → Nat → Bool) (base : Addr) (off : Nat) where
  m : SailMachine
  s : CPU
  board : ScalarBoard m
  agree : Agrees canRead m s
  placed : Placed pr canRead base s.mem
  pc : s.pc = base + addr off

structure Transition {base : Addr} {off off' : Nat}
    (cur : Cursor pr canRead base off) (i : instruction) where
  next : Cursor pr canRead base off'
  cpu : next.s = cpuStep cur.s i
  retired : stepScalar.run cur.m = .ok (some i) next.m
  system : SystemRegistersAgree cur.m next.m

theorem transition16 {b : Addr} {o o' : Nat} (cur : Cursor pr canRead b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 2 ≤ 72) (hw : o + 4 ≤ 72 ∨ o % 4 = 2)
    (wide : isRVC (half pr o) = true) (hd : Dec16 pr cur.m o i) (rt : Retired canRead cur.m cur.s 2 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed pr canRead b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step16 cur.agree cur.board cur.placed o he hr cur.pc hw i wide hd hret, hsys⟩⟩

theorem transition32 {b : Addr} {o o' : Nat} (cur : Cursor pr canRead b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 4 ≤ 72) (wide : isRVC (half pr o) = false)
    (hd : Dec32 pr cur.m o i) (rt : Retired canRead cur.m cur.s 4 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed pr canRead b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step32 cur.agree cur.board cur.placed o he hr cur.pc i wide hd hret, hsys⟩⟩

theorem chain {b : Addr} {o o' : Nat} {c : Cursor pr canRead b o} {i : instruction}
    (t : Transition (off' := o') c i) (hn : isRetIns i = false) {mf sf es}
    (hs : SailWalk canRead t.next.m t.next.s mf sf es)
    {ev : Event} (he : ⟨c.s.pc, c.s.reg 2, accesses c.s i, none⟩ = ev) :
    SailWalk canRead c.m c.s mf sf (ev :: es) := by
  rw [← he]
  exact .step hn t.retired t.cpu t.next.agree hs

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]


private def Preserved (e : Env) (s : CPU) : Prop :=
  ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 28 → r ≠ 10 → s.reg r = e.cpu.reg r

private theorem Preserved.put {e : Env} {s : CPU} (h : Preserved e s) (n : Nat)
    (rd : Reg) (v : Addr) (hm : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 10) :
    Preserved e (cpuPut (cpuAdvance s n) rd v) := by
  intro r h5 h6 h7 h28 h10
  rw [putOther s n rd r v (by rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption)]
  exact h _ h5 h6 h7 h28 h10

private theorem Preserved.sp {e : Env} {s : CPU} (h : Preserved e s) : s.reg 2 = e.cpu.reg 2 :=
  h 2 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem Preserved.ra {e : Env} {s : CPU} (h : Preserved e s) : s.reg 1 = e.cpu.reg 1 :=
  h 1 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem Preserved.output {e : Env} {s : CPU} (h : Preserved e s) : s.reg 11 = e.cpu.reg 11 :=
  h 11 (by decide) (by decide) (by decide) (by decide) (by decide)

private structure Prefix (e : Env) {off : Nat} (c : Cursor pr e.canRead e.base off) (es : List Event) : Prop where
  walk : ∀ {mf sf tail}, SailWalk e.canRead c.m c.s mf sf tail →
    SailWalk e.canRead e.sail e.cpu mf sf (es ++ tail)
  sys : SystemRegistersAgree e.sail c.m
  regs : Preserved e c.s

private theorem initial (e : Env) (c : Cursor pr e.canRead e.base 0) (hm : c.m = e.sail)
    (hc : c.s = e.cpu) : Prefix e c [] := by
  refine ⟨?_, ?_, fun r _ _ _ _ _ => by rw [hc]⟩
  · intro mf sf tail hw
    simpa only [hm, hc, List.nil_append] using hw
  · rw [hm]
    exact fun _ _ => rfl

private theorem Prefix.advance {e : Env} {off off' : Nat} {c : Cursor pr e.canRead e.base off}
    {es : List Event} {i : instruction} (h : Prefix e c es) (t : Transition (off' := off') c i)
    (hn : isRetIns i = false) (ha : accesses c.s i = (atOffset e a off).accesses)
    (hr : Preserved e (cpuStep c.s i)) : Prefix e t.next (es ++ [atOffset e a off]) := by
  refine ⟨?_, h.sys.trans t.system, t.cpu.symm ▸ hr⟩
  intro mf sf tail hw
  have he : (⟨c.s.pc, c.s.reg 2, accesses c.s i, none⟩ : Event) = atOffset e a off := by
    rw [c.pc, h.regs.sp, ha]
    rfl
  simpa only [List.append_assoc, List.singleton_append] using h.walk (chain t hn hw he)

private theorem pcEven {canRead : Addr → Nat → Bool} {b : Addr} {o : Nat}
    (c : Cursor pr canRead b o) (ho : o < 72) (he : o % 2 = 0) : c.s.pc.toNat % 2 = 0 := by
  rw [c.pc, pcNat c.placed ho]
  have := c.placed.aligned
  omega

private theorem pcOffset {canRead : Addr → Nat → Bool} {b : Addr} {o n : Nat}
    (c : Cursor pr canRead b o) :
    c.s.pc + addr n = b + addr (o + n) := by rw [c.pc, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem branchTaken (s : CPU) (x y : Reg) (imm : BitVec 13) (op : bop)
    (hb : (match op with
          | .BEQ => decide (s.reg x = s.reg y)
          | .BNE => decide (s.reg x ≠ s.reg y)
          | .BLTU => decide ((s.reg x).toNat < (s.reg y).toNat)
          | _ => false) = true) :
    cpuStep s (br x y imm op) = { s with pc := s.pc + imm.signExtend 64 } := by
  simp only [cpuStep]
  exact ite_eq_left hb

private theorem branchPass (s : CPU) (x y : Reg) (imm : BitVec 13) (op : bop)
    (hb : (match op with
          | .BEQ => decide (s.reg x = s.reg y)
          | .BNE => decide (s.reg x ≠ s.reg y)
          | .BLTU => decide ((s.reg x).toNat < (s.reg y).toNat)
          | _ => false) = false) :
    cpuStep s (br x y imm op) = cpuAdvance s 4 := by
  simp only [cpuStep]
  exact ite_eq_right (fun h => Bool.noConfusion (hb.symm.trans h))

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e a (outcome m a))
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  status : final.cpu.reg 10 = if outcome m a = .success then 0 else 4
  memory : final.cpu.mem = if outcome m a = .success then
    store64Mem e.cpu.mem (addr a.size) (addr (exactSize a.preset (u64At m a.room) (u64At m (a.room + 8))))
    else e.cpu.mem

private theorem preservedAvoids :
    ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
      let x := BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val]
      x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 28 ∧ x ≠ 10 := by decide

private theorem addr_zero_iff {n : Nat} (hn : n < 2 ^ 64) : addr n = 0#64 ↔ n = 0 := by
  rw [BitVec.toNat_eq, addr_exact hn]
  rfl

private theorem complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {o : Nat} (c : Cursor a.preset e.canRead e.base o) (es : List Event) (p : Prefix e c es)
    (hret : o = 66 ∨ o = 70)
    (htrace : events e a (outcome m a) = es ++ [atOffset e a o])
    (hs : c.s.reg 10 = if outcome m a = .success then 0 else 4)
    (hm : c.s.mem = if outcome m a = .success then
      store64Mem e.cpu.mem (addr a.size) (addr (exactSize a.preset (u64At m a.room) (u64At m (a.room + 8))))
      else e.cpu.mem) : Nonempty (Replay e m a) := by
  have hwide : isRVC (half a.preset o) = true := by rcases hret with rfl | rfl <;> cases a.preset <;> decide
  have hdec : Dec16 a.preset c.m o returnInst := by
    rcases hret with rfl | rfl
    · exact decode66 a.preset _ c.board
    · exact decode70 a.preset _ c.board
  have hal : (c.s.reg 1).toNat % 2 = 0 := p.regs.ra.symm ▸ ha.2.raEven
  obtain ⟨mf, hr, _, ag, hsys⟩ := retireReturn c.m c.s c.agree c.board hal
  have hstep := step16 c.agree c.board c.placed o (by omega) (by omega) c.pc (by omega)
    returnInst hwide hdec hr
  let final : Final := ⟨mf, cpuStep c.s returnInst⟩
  have hev : (⟨c.s.pc, c.s.reg 2, accesses c.s returnInst, none⟩ : Event) = atOffset e a o := by
    rw [c.pc, p.regs.sp]
    rcases hret with rfl | rfl <;> rfl
  refine ⟨⟨final, ?_, ?_, hs, hm⟩⟩
  · rw [htrace, ← hev]
    exact p.walk (.last rfl hstep rfl ag)
  · refine ⟨⟨?_, ?_⟩, p.sys.trans hsys⟩
    · change c.s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
      rw [evenMask _ hal]
      exact p.regs.ra
    · intro r hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨h5, h6, h7, h28, h10⟩ := preservedAvoids ⟨k, hk⟩
      exact p.regs _ h5 h6 h7 h28 h10

private theorem failAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (c : Cursor a.preset e.canRead e.base 68) (es : List Event) (p : Prefix e c es)
    (htrace : events e a (outcome m a) = es ++ [atOffset e a 68, atOffset e a 70])
    (hexit : outcome m a ≠ .success) (hm : c.s.mem = e.cpu.mem) : Nonempty (Replay e m a) := by
  obtain ⟨t⟩ := transition16 c (cStatus 4) (o' := 70) (by decide) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode68 a.preset _ c.board) (retireStatus c.m c.s c.agree c.board 4 (by decide))
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c.placed)
  have p' := p.advance (a := a) t rfl rfl (p.regs.put 2 10 4 (by decide))
  apply complete e m a ha t.next _ p' (Or.inr rfl)
  · simpa only [List.append_assoc, List.singleton_append] using htrace
  · rw [ite_eq_right hexit, t.cpu]
    exact putSelf _ _ _ _ (by decide)
  · rw [ite_eq_right hexit, t.cpu, cpuStep, cpuPut_mem, cpuAdvance_mem, hm]

private theorem roomRead (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) {o : Nat} (ho : o + 8 ≤ 16) :
    RAMWindow (addr (a.room + o)) 8 ∧ canReadSpan e.canRead (addr (a.room + o)) 8 = true ∧
      read64Mem e.cpu.mem (addr (a.room + o)) = addr (u64At m (a.room + o)) := by
  have hf : Fits (a.room + o) 8 := by have h := he.2.1; unfold Fits at *; omega
  have hroom (q : Addr) (hq : Within (a.room + o) 8 q) : readable m a q := by
    unfold readable Within at *
    omega
  refine ⟨ramOfBytes _ hf (fun q h => ha.1.dataRAM _ (ha.2.readPerm _ (hroom _ h))), ?_, ?_⟩
  · apply bytePermissions
    exact fun j hj => ha.2.readPerm _ (hroom _ (wordIn hf hj))
  · rw [funext ha.2.memory, read64Mem_eq_ofNat_u64At _ _ hf]

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨hm, hv⟩ := ha
  let nodes := u64At m a.room
  let validators := u64At m (a.room + 8)
  have hs : nodes < 2 ^ 64 := StoreSize.u64At_lt _ _
  have hr : validators < 2 ^ 64 := StoreSize.u64At_lt _ _
  have hi : e.cpu.reg 10 = addr a.room := hv.argRegs 0 (by simp [argsList])
  have hout : e.cpu.reg 11 = addr a.size := hv.argRegs 1 (by simp [argsList])
  have hfRoom := he.2.1
  have hfSize := he.2.2.2.1
  have halRoom (o : Nat) (ho : o + 8 ≤ 16) (hd : o % 8 = 0) :
      (addr (a.room + o)).toNat % 8 = 0 := by
    rw [addr_exact (by unfold Fits at hfRoom; omega)]
    have := he.1
    omega
  obtain ⟨winR, readR, valR⟩ := roomRead e m a ⟨hm, hv⟩ he (o := 8) (by decide)
  obtain ⟨winS, readS, valS⟩ := roomRead e m a ⟨hm, hv⟩ he (o := 0) (by decide)
  let c0 : Cursor a.preset e.canRead e.base 0 := ⟨e.sail, e.cpu,
    hm.board ▸ hv.board, (by change StateAgrees e.canRead e.sail e.cpu; rw [← hm.view]; exact hv.view),
    hm.placed ▸ hv.placed, by rw [hv.pc, hm.entryOffset]⟩
  have p0 := initial e c0 rfl rfl
  have hAddr0 : c0.s.reg 10 + (8#12).signExtend 64 = addr (a.room + 8) := by
    change e.cpu.reg 10 + addr 8 = _
    rw [hi, ← BitVec.ofNat_add]
  have step0 : cpuStep c0.s (loadRoom 8) = cpuPut (cpuAdvance c0.s 4) 5 (addr validators) := by
    change cpuPut (cpuAdvance c0.s 4) 5
      (read64Mem c0.s.mem (c0.s.reg 10 + (8#12).signExtend 64)) = _
    rw [hAddr0, valR]
  obtain ⟨t0⟩ := transition32 c0 (loadRoom 8) (o' := 4)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode0 a.preset _ c0.board)
    (retireLoad c0.m c0.s c0.agree c0.board 8 (hAddr0.symm ▸ winR)
      (hAddr0.symm ▸ halRoom 8 (by decide) (by decide)) (hAddr0.symm ▸ readR))
    (by rw [step0, cpuPut_pc]; exact advanceAt c0.pc 4)
    (by rw [step0, cpuPut_mem, cpuAdvance_mem]; exact c0.placed)
  let c4 := t0.next
  have p4 := p0.advance (a := a) t0 rfl (by change [DataAccess.mk false (c0.s.reg 10 + (8#12).signExtend 64) 8] = _; rw [hAddr0]; rfl) (by rw [step0]; exact p0.regs.put 4 _ _ (by decide))
  have mem4 : c4.s.mem = e.cpu.mem := by rw [t0.cpu, step0, cpuPut_mem, cpuAdvance_mem]
  have reg4_5 : c4.s.reg 5 = addr validators := by
    rw [t0.cpu, step0]
    exact putSelf _ _ _ _ (by decide)
  have reg4_10 : c4.s.reg 10 = addr a.room := by
    rw [t0.cpu, step0]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5)).trans hi
  have step4 : cpuStep c4.s (shift 6 5 59 .SRLI) = cpuPut (cpuAdvance c4.s 4) 6 (addr validators >>> 59) := by
    change cpuPut (cpuAdvance c4.s 4) 6 (c4.s.reg 5 >>> 59) = _
    rw [reg4_5]
  obtain ⟨t4⟩ := transition32 c4 (shift 6 5 59 .SRLI) (o' := 8)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode4 a.preset _ c4.board)
    (retireSrl c4.m c4.s c4.agree c4.board 6 5 59)
    (by rw [step4, cpuPut_pc]; exact advanceAt c4.pc 4)
    (by rw [step4, cpuPut_mem, cpuAdvance_mem]; exact c4.placed)
  let c8 := t4.next
  have p8 := p4.advance (a := a) t4 rfl rfl (by rw [step4]; exact p4.regs.put 4 _ _ (by decide))
  have mem8 : c8.s.mem = e.cpu.mem := by rw [t4.cpu, step4, cpuPut_mem, cpuAdvance_mem]; exact mem4
  have reg8_5 : c8.s.reg 5 = addr validators := by
    rw [t4.cpu, step4]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans reg4_5
  have reg8_6 : c8.s.reg 6 = addr validators >>> 59 := by
    rw [t4.cpu, step4]
    exact putSelf _ _ _ _ (by decide)
  have reg8_10 : c8.s.reg 10 = addr a.room := by
    rw [t4.cpu, step4]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 6)).trans reg4_10
  have cond8 : c8.s.reg 6 ≠ c8.s.reg 0 ↔ 2 ^ 64 ≤ validators * 32 := by
    rw [reg8_6, (show c8.s.reg 0 = 0#64 from rfl)]
    exact (not_congr (validatorBytesHigh hr)).trans Nat.not_lt
  have retire8 := retireBne c8.m c8.s c8.agree c8.board 6 0 60 (by decide) (pcEven c8 (by decide) (by decide))
  by_cases hbValidator : 2 ^ 64 ≤ validators * 32
  · have stateEq : cpuStep c8.s (br 6 0 60 .BNE) = { c8.s with pc := c8.s.pc + addr 60 } := by
      apply branchTaken c8.s 6 0 60 .BNE
      exact decide_eq_true (cond8.mpr hbValidator)
    obtain ⟨t⟩ := transition32 c8 (br 6 0 60 .BNE) (o' := 68)
      (by decide) (by decide) (by cases a.preset <;> decide) (decode8 a.preset _ c8.board) retire8
      (by rw [stateEq]; exact pcOffset c8) (by rw [stateEq]; exact c8.placed)
    have pf := p8.advance (a := a) t rfl rfl (by rw [stateEq]; exact p8.regs)
    have hx : outcome m a = .validatorOverflow := by
      change exitFor a.preset nodes validators = _
      simp [exitFor, hbValidator]
    apply failAt e m a ⟨hm, hv⟩ t.next _ pf
    · rw [hx]; rfl
    · rw [hx]; decide
    · rw [t.cpu, stateEq]
      exact mem8
  have step8 : cpuStep c8.s (br 6 0 60 .BNE) = cpuAdvance c8.s 4 := by
    apply branchPass c8.s 6 0 60 .BNE
    exact decide_eq_false_iff_not.mpr (fun hc => hbValidator (cond8.mp hc))
  obtain ⟨t8⟩ := transition32 c8 (br 6 0 60 .BNE) (o' := 12)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode8 a.preset _ c8.board) retire8
    (by rw [step8]; exact advanceAt c8.pc 4) (by rw [step8]; exact c8.placed)
  let c12 := t8.next
  have p12 := p8.advance (a := a) t8 rfl rfl (by rw [step8]; exact p8.regs)
  have mem12 : c12.s.mem = e.cpu.mem := by rw [t8.cpu, step8]; exact mem8
  have reg12_5 : c12.s.reg 5 = addr validators := by
    rw [t8.cpu, step8]
    exact reg8_5
  have reg12_10 : c12.s.reg 10 = addr a.room := by
    rw [t8.cpu, step8]
    exact reg8_10
  have step12 : cpuStep c12.s (shift 7 5 5 .SLLI) = cpuPut (cpuAdvance c12.s 4) 7 (addr (validators * 32)) := by
    change cpuPut (cpuAdvance c12.s 4) 7 (c12.s.reg 5 <<< 5) = _
    rw [reg12_5, validatorBytesLow]
  obtain ⟨t12⟩ := transition32 c12 (shift 7 5 5 .SLLI) (o' := 16)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode12 a.preset _ c12.board)
    (retireSll c12.m c12.s c12.agree c12.board 7 5 5)
    (by rw [step12, cpuPut_pc]; exact advanceAt c12.pc 4)
    (by rw [step12, cpuPut_mem, cpuAdvance_mem]; exact c12.placed)
  let c16 := t12.next
  have p16 := p12.advance (a := a) t12 rfl rfl (by rw [step12]; exact p12.regs.put 4 _ _ (by decide))
  have mem16 : c16.s.mem = e.cpu.mem := by rw [t12.cpu, step12, cpuPut_mem, cpuAdvance_mem]; exact mem12
  have reg16_7 : c16.s.reg 7 = addr (validators * 32) := by
    rw [t12.cpu, step12]
    exact putSelf _ _ _ _ (by decide)
  have reg16_10 : c16.s.reg 10 = addr a.room := by
    rw [t12.cpu, step12]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 7)).trans reg12_10
  have hAddr16 : c16.s.reg 10 + (0#12).signExtend 64 = addr (a.room + 0) := by
    change c16.s.reg 10 + 0#64 = _
    rw [BitVec.add_zero, reg16_10, Nat.add_zero]
  have step16 : cpuStep c16.s (loadRoom 0) = cpuPut (cpuAdvance c16.s 4) 5 (addr nodes) := by
    change cpuPut (cpuAdvance c16.s 4) 5
      (read64Mem c16.s.mem (c16.s.reg 10 + (0#12).signExtend 64)) = _
    rw [hAddr16, mem16, valS, Nat.add_zero]
  obtain ⟨t16⟩ := transition32 c16 (loadRoom 0) (o' := 20)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode16 a.preset _ c16.board)
    (retireLoad c16.m c16.s c16.agree c16.board 0 (hAddr16.symm ▸ winS)
      (hAddr16.symm ▸ halRoom 0 (by decide) (by decide)) (hAddr16.symm ▸ readS))
    (by rw [step16, cpuPut_pc]; exact advanceAt c16.pc 4)
    (by rw [step16, cpuPut_mem, cpuAdvance_mem]; exact c16.placed)
  let c20 := t16.next
  have p20 := p16.advance (a := a) t16 rfl (by change [DataAccess.mk false (c16.s.reg 10 + (0#12).signExtend 64) 8] = _; rw [hAddr16]; rfl) (by rw [step16]; exact p16.regs.put 4 _ _ (by decide))
  have mem20 : c20.s.mem = e.cpu.mem := by rw [t16.cpu, step16, cpuPut_mem, cpuAdvance_mem]; exact mem16
  have reg20_5 : c20.s.reg 5 = addr nodes := by
    rw [t16.cpu, step16]
    exact putSelf _ _ _ _ (by decide)
  have reg20_7 : c20.s.reg 7 = addr (validators * 32) := by
    rw [t16.cpu, step16]
    exact (putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 5)).trans reg16_7
  have step20 : cpuStep c20.s (addi 6 0 (BitVec.ofNat 12 (nodeStride a.preset))) = cpuPut (cpuAdvance c20.s 4) 6 (addr (nodeStride a.preset)) := by
    change cpuPut (cpuAdvance c20.s 4) 6
      (0#64 + (BitVec.ofNat 12 (nodeStride a.preset)).signExtend 64) = _
    rw [show (BitVec.ofNat 12 (nodeStride a.preset)).signExtend 64 = addr (nodeStride a.preset)
      by cases a.preset <;> decide]
    rw [BitVec.zero_add]
  obtain ⟨t20⟩ := transition32 c20 (addi 6 0 (BitVec.ofNat 12 (nodeStride a.preset))) (o' := 24)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode20 a.preset _ c20.board)
    (retireAddi c20.m c20.s c20.agree c20.board 6 0 (BitVec.ofNat 12 (nodeStride a.preset)))
    (by rw [step20, cpuPut_pc]; exact advanceAt c20.pc 4)
    (by rw [step20, cpuPut_mem, cpuAdvance_mem]; exact c20.placed)
  let c24 := t20.next
  have p24 := p20.advance (a := a) t20 rfl rfl (by rw [step20]; exact p20.regs.put 4 _ _ (by decide))
  have mem24 : c24.s.mem = e.cpu.mem := by rw [t20.cpu, step20, cpuPut_mem, cpuAdvance_mem]; exact mem20
  have reg24_5 : c24.s.reg 5 = addr nodes := by
    rw [t20.cpu, step20]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans reg20_5
  have reg24_6 : c24.s.reg 6 = addr (nodeStride a.preset) := by
    rw [t20.cpu, step20]
    exact putSelf _ _ _ _ (by decide)
  have reg24_7 : c24.s.reg 7 = addr (validators * 32) := by
    rw [t20.cpu, step20]
    exact (putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 6)).trans reg20_7
  have step24 : cpuStep c24.s (multiply 28 mulhuOp) = cpuPut (cpuAdvance c24.s 4) 28 (addr (nodes * nodeStride a.preset / 2 ^ 64)) := by
    change cpuPut (cpuAdvance c24.s 4) 28 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (c24.s.reg 5) (c24.s.reg 6) .High) = _
    rw [reg24_5, reg24_6, mulhu_stride, addr_exact hs]
  obtain ⟨t24⟩ := transition32 c24 (multiply 28 mulhuOp) (o' := 28)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode24 a.preset _ c24.board)
    (retireMultiply c24.m c24.s c24.agree c24.board 28 mulhuOp)
    (by rw [step24, cpuPut_pc]; exact advanceAt c24.pc 4)
    (by rw [step24, cpuPut_mem, cpuAdvance_mem]; exact c24.placed)
  let c28 := t24.next
  have p28 := p24.advance (a := a) t24 rfl rfl (by rw [step24]; exact p24.regs.put 4 _ _ (by decide))
  have mem28 : c28.s.mem = e.cpu.mem := by rw [t24.cpu, step24, cpuPut_mem, cpuAdvance_mem]; exact mem24
  have reg28_5 : c28.s.reg 5 = addr nodes := by
    rw [t24.cpu, step24]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 28)).trans reg24_5
  have reg28_6 : c28.s.reg 6 = addr (nodeStride a.preset) := by
    rw [t24.cpu, step24]
    exact (putOther _ _ _ _ _ (by decide : (6 : Reg) ≠ 28)).trans reg24_6
  have reg28_7 : c28.s.reg 7 = addr (validators * 32) := by
    rw [t24.cpu, step24]
    exact (putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 28)).trans reg24_7
  have reg28_28 : c28.s.reg 28 = addr (nodes * nodeStride a.preset / 2 ^ 64) := by
    rw [t24.cpu, step24]
    exact putSelf _ _ _ _ (by decide)
  have cond28 : c28.s.reg 28 ≠ c28.s.reg 0 ↔ 2 ^ 64 ≤ nodes * nodeStride a.preset := by
    rw [reg28_28, (show c28.s.reg 0 = 0#64 from rfl)]
    have hprod : nodes * nodeStride a.preset < 2 ^ 128 := by
      cases a.preset <;> simp only [stride_mainnet, stride_minimal] <;> omega
    exact (not_congr (addr_zero_iff (by omega))).trans (show ¬nodes * nodeStride a.preset / 2 ^ 64 = 0 ↔ _ by omega)
  have retire28 := retireBne c28.m c28.s c28.agree c28.board 28 0 40 (by decide) (pcEven c28 (by decide) (by decide))
  by_cases hbNode : 2 ^ 64 ≤ nodes * nodeStride a.preset
  · have stateEq : cpuStep c28.s (br 28 0 40 .BNE) = { c28.s with pc := c28.s.pc + addr 40 } := by
      apply branchTaken c28.s 28 0 40 .BNE
      exact decide_eq_true (cond28.mpr hbNode)
    obtain ⟨t⟩ := transition32 c28 (br 28 0 40 .BNE) (o' := 68)
      (by decide) (by decide) (by cases a.preset <;> decide) (decode28 a.preset _ c28.board) retire28
      (by rw [stateEq]; exact pcOffset c28) (by rw [stateEq]; exact c28.placed)
    have pf := p28.advance (a := a) t rfl rfl (by rw [stateEq]; exact p28.regs)
    have hx : outcome m a = .nodeOverflow := by
      change exitFor a.preset nodes validators = _
      simp [exitFor, hbValidator, hbNode]
    apply failAt e m a ⟨hm, hv⟩ t.next _ pf
    · rw [hx]; rfl
    · rw [hx]; decide
    · rw [t.cpu, stateEq]
      exact mem28
  have step28 : cpuStep c28.s (br 28 0 40 .BNE) = cpuAdvance c28.s 4 := by
    apply branchPass c28.s 28 0 40 .BNE
    exact decide_eq_false_iff_not.mpr (fun hc => hbNode (cond28.mp hc))
  obtain ⟨t28⟩ := transition32 c28 (br 28 0 40 .BNE) (o' := 32)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode28 a.preset _ c28.board) retire28
    (by rw [step28]; exact advanceAt c28.pc 4) (by rw [step28]; exact c28.placed)
  let c32 := t28.next
  have p32 := p28.advance (a := a) t28 rfl rfl (by rw [step28]; exact p28.regs)
  have mem32 : c32.s.mem = e.cpu.mem := by rw [t28.cpu, step28]; exact mem28
  have reg32_5 : c32.s.reg 5 = addr nodes := by
    rw [t28.cpu, step28]
    exact reg28_5
  have reg32_6 : c32.s.reg 6 = addr (nodeStride a.preset) := by
    rw [t28.cpu, step28]
    exact reg28_6
  have reg32_7 : c32.s.reg 7 = addr (validators * 32) := by
    rw [t28.cpu, step28]
    exact reg28_7
  have step32 : cpuStep c32.s (multiply 5 mulOp) = cpuPut (cpuAdvance c32.s 4) 5 (addr (nodes * nodeStride a.preset)) := by
    change cpuPut (cpuAdvance c32.s 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed (c32.s.reg 5) (c32.s.reg 6) .Low) = _
    rw [reg32_5, reg32_6, mul_stride, addr_exact hs]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [addr, Nat.mod_mod]
  obtain ⟨t32⟩ := transition32 c32 (multiply 5 mulOp) (o' := 36)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode32 a.preset _ c32.board)
    (retireMultiply c32.m c32.s c32.agree c32.board 5 mulOp)
    (by rw [step32, cpuPut_pc]; exact advanceAt c32.pc 4)
    (by rw [step32, cpuPut_mem, cpuAdvance_mem]; exact c32.placed)
  let c36 := t32.next
  have p36 := p32.advance (a := a) t32 rfl rfl (by rw [step32]; exact p32.regs.put 4 _ _ (by decide))
  have mem36 : c36.s.mem = e.cpu.mem := by rw [t32.cpu, step32, cpuPut_mem, cpuAdvance_mem]; exact mem32
  have reg36_5 : c36.s.reg 5 = addr (nodes * nodeStride a.preset) := by
    rw [t32.cpu, step32]
    exact putSelf _ _ _ _ (by decide)
  have reg36_7 : c36.s.reg 7 = addr (validators * 32) := by
    rw [t32.cpu, step32]
    exact (putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 5)).trans reg32_7
  have step36 : cpuStep c36.s (alu 28 7 5 .ADD) = cpuPut (cpuAdvance c36.s 4) 28 (addr (validators * 32 + nodes * nodeStride a.preset)) := by
    change cpuPut (cpuAdvance c36.s 4) 28 (c36.s.reg 7 + c36.s.reg 5) = _
    rw [reg36_7, reg36_5, ← BitVec.ofNat_add]
  obtain ⟨t36⟩ := transition32 c36 (alu 28 7 5 .ADD) (o' := 40)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode36 a.preset _ c36.board)
    (retireAdd c36.m c36.s c36.agree c36.board 28 7 5)
    (by rw [step36, cpuPut_pc]; exact advanceAt c36.pc 4)
    (by rw [step36, cpuPut_mem, cpuAdvance_mem]; exact c36.placed)
  let c40 := t36.next
  have p40 := p36.advance (a := a) t36 rfl rfl (by rw [step36]; exact p36.regs.put 4 _ _ (by decide))
  have mem40 : c40.s.mem = e.cpu.mem := by rw [t36.cpu, step36, cpuPut_mem, cpuAdvance_mem]; exact mem36
  have reg40_7 : c40.s.reg 7 = addr (validators * 32) := by
    rw [t36.cpu, step36]
    exact (putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 28)).trans reg36_7
  have reg40_28 : c40.s.reg 28 = addr (validators * 32 + nodes * nodeStride a.preset) := by
    rw [t36.cpu, step36]
    exact putSelf _ _ _ _ (by decide)
  have cond40 : (c40.s.reg 28).toNat < (c40.s.reg 7).toNat ↔ 2 ^ 64 ≤ validators * 32 + nodes * nodeStride a.preset := by
    rw [reg40_28, reg40_7]
    exact addCarry (Nat.lt_of_not_ge hbValidator) (Nat.lt_of_not_ge hbNode)
  have retire40 := retireBltu c40.m c40.s c40.agree c40.board 28 7 28 (by
      change Sail.BitVec.access (c40.s.pc + addr 28) 0 = 0#1
      rw [pcOffset c40 (n := 28)]
      apply access0_of_mod2
      rw [pcNat c40.placed (off := 68) (by decide)]
      have := c40.placed.aligned
      omega)
  by_cases hbParts : 2 ^ 64 ≤ validators * 32 + nodes * nodeStride a.preset
  · have stateEq : cpuStep c40.s (br 28 7 28 .BLTU) = { c40.s with pc := c40.s.pc + addr 28 } := by
      apply branchTaken c40.s 28 7 28 .BLTU
      exact decide_eq_true (cond40.mpr hbParts)
    obtain ⟨t⟩ := transition32 c40 (br 28 7 28 .BLTU) (o' := 68)
      (by decide) (by decide) (by cases a.preset <;> decide) (decode40 a.preset _ c40.board) retire40
      (by rw [stateEq]; exact pcOffset c40) (by rw [stateEq]; exact c40.placed)
    have pf := p40.advance (a := a) t rfl rfl (by rw [stateEq]; exact p40.regs)
    have hx : outcome m a = .partsOverflow := by
      change exitFor a.preset nodes validators = _
      simp [exitFor, hbValidator, hbNode, hbParts]
    apply failAt e m a ⟨hm, hv⟩ t.next _ pf
    · rw [hx]; rfl
    · rw [hx]; decide
    · rw [t.cpu, stateEq]
      exact mem40
  have step40 : cpuStep c40.s (br 28 7 28 .BLTU) = cpuAdvance c40.s 4 := by
    apply branchPass c40.s 28 7 28 .BLTU
    exact decide_eq_false_iff_not.mpr (fun hc => hbParts (cond40.mp hc))
  obtain ⟨t40⟩ := transition32 c40 (br 28 7 28 .BLTU) (o' := 44)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode40 a.preset _ c40.board) retire40
    (by rw [step40]; exact advanceAt c40.pc 4) (by rw [step40]; exact c40.placed)
  let c44 := t40.next
  have p44 := p40.advance (a := a) t40 rfl rfl (by rw [step40]; exact p40.regs)
  have mem44 : c44.s.mem = e.cpu.mem := by rw [t40.cpu, step40]; exact mem40
  have reg44_28 : c44.s.reg 28 = addr (validators * 32 + nodes * nodeStride a.preset) := by
    rw [t40.cpu, step40]
    exact reg40_28
  have step44 : cpuStep c44.s (addi 6 0 1112) =
      cpuPut (cpuAdvance c44.s 4) 6 (addr 1112) := by
    change cpuPut (cpuAdvance c44.s 4) 6 (c44.s.reg 0 + addr 1112) = _
    rfl
  obtain ⟨t44⟩ := transition32 c44 (addi 6 0 1112) (o' := 48)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode44 a.preset _ c44.board)
    (retireAddi c44.m c44.s c44.agree c44.board 6 0 1112)
    (by rw [step44, cpuPut_pc]; exact advanceAt c44.pc 4)
    (by rw [step44, cpuPut_mem, cpuAdvance_mem]; exact c44.placed)
  let c48 := t44.next
  have p48 := p44.advance (a := a) t44 rfl rfl (by rw [step44]; exact p44.regs.put 4 _ _ (by decide))
  have mem48 : c48.s.mem = e.cpu.mem := by rw [t44.cpu, step44, cpuPut_mem, cpuAdvance_mem]; exact mem44
  have reg48_6 : c48.s.reg 6 = addr 1112 := by
    rw [t44.cpu, step44]
    exact putSelf _ _ _ _ (by decide)
  have reg48_28 : c48.s.reg 28 = addr (validators * 32 + nodes * nodeStride a.preset) := by
    rw [t44.cpu, step44]
    exact (putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 6)).trans reg44_28
  have step48 : cpuStep c48.s (addi 6 6 1112) =
      cpuPut (cpuAdvance c48.s 4) 6 (addr 2224) := by
    change cpuPut (cpuAdvance c48.s 4) 6 (c48.s.reg 6 + addr 1112) = _
    rw [reg48_6]; rfl
  obtain ⟨t48⟩ := transition32 c48 (addi 6 6 1112) (o' := 52)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode48 a.preset _ c48.board)
    (retireAddi c48.m c48.s c48.agree c48.board 6 6 1112)
    (by rw [step48, cpuPut_pc]; exact advanceAt c48.pc 4)
    (by rw [step48, cpuPut_mem, cpuAdvance_mem]; exact c48.placed)
  let c52 := t48.next
  have p52 := p48.advance (a := a) t48 rfl rfl (by rw [step48]; exact p48.regs.put 4 _ _ (by decide))
  have mem52 : c52.s.mem = e.cpu.mem := by rw [t48.cpu, step48, cpuPut_mem, cpuAdvance_mem]; exact mem48
  have reg52_6 : c52.s.reg 6 = addr 2224 := by
    rw [t48.cpu, step48]
    exact putSelf _ _ _ _ (by decide)
  have reg52_28 : c52.s.reg 28 = addr (validators * 32 + nodes * nodeStride a.preset) := by
    rw [t48.cpu, step48]
    exact (putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 6)).trans reg48_28
  have step52 : cpuStep c52.s (alu 7 28 6 .ADD) = cpuPut (cpuAdvance c52.s 4) 7 (addr (exactSize a.preset nodes validators)) := by
    change cpuPut (cpuAdvance c52.s 4) 7 (c52.s.reg 28 + c52.s.reg 6) = _
    rw [reg52_28, reg52_6, ← BitVec.ofNat_add]
    rfl
  obtain ⟨t52⟩ := transition32 c52 (alu 7 28 6 .ADD) (o' := 56)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode52 a.preset _ c52.board)
    (retireAdd c52.m c52.s c52.agree c52.board 7 28 6)
    (by rw [step52, cpuPut_pc]; exact advanceAt c52.pc 4)
    (by rw [step52, cpuPut_mem, cpuAdvance_mem]; exact c52.placed)
  let c56 := t52.next
  have p56 := p52.advance (a := a) t52 rfl rfl (by rw [step52]; exact p52.regs.put 4 _ _ (by decide))
  have mem56 : c56.s.mem = e.cpu.mem := by rw [t52.cpu, step52, cpuPut_mem, cpuAdvance_mem]; exact mem52
  have reg56_7 : c56.s.reg 7 = addr (exactSize a.preset nodes validators) := by
    rw [t52.cpu, step52]
    exact putSelf _ _ _ _ (by decide)
  have reg56_28 : c56.s.reg 28 = addr (validators * 32 + nodes * nodeStride a.preset) := by
    rw [t52.cpu, step52]
    exact (putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 7)).trans reg52_28
  have cond56 : (c56.s.reg 7).toNat < (c56.s.reg 28).toNat ↔ 2 ^ 64 ≤ exactSize a.preset nodes validators := by
    rw [reg56_7, reg56_28]
    exact addCarry (Nat.lt_of_not_ge hbParts) (by decide : 2224 < 2 ^ 64)
  have retire56 := retireBltu c56.m c56.s c56.agree c56.board 7 28 12 (by
      change Sail.BitVec.access (c56.s.pc + addr 12) 0 = 0#1
      rw [pcOffset c56 (n := 12)]
      apply access0_of_mod2
      rw [pcNat c56.placed (off := 68) (by decide)]
      have := c56.placed.aligned
      omega)
  by_cases hbFixed : 2 ^ 64 ≤ exactSize a.preset nodes validators
  · have stateEq : cpuStep c56.s (br 7 28 12 .BLTU) = { c56.s with pc := c56.s.pc + addr 12 } := by
      apply branchTaken c56.s 7 28 12 .BLTU
      exact decide_eq_true (cond56.mpr hbFixed)
    obtain ⟨t⟩ := transition32 c56 (br 7 28 12 .BLTU) (o' := 68)
      (by decide) (by decide) (by cases a.preset <;> decide) (decode56 a.preset _ c56.board) retire56
      (by rw [stateEq]; exact pcOffset c56) (by rw [stateEq]; exact c56.placed)
    have pf := p56.advance (a := a) t rfl rfl (by rw [stateEq]; exact p56.regs)
    have hx : outcome m a = .fixedOverflow := by
      change exitFor a.preset nodes validators = _
      simp [exitFor, hbValidator, hbNode, hbParts, hbFixed]
    apply failAt e m a ⟨hm, hv⟩ t.next _ pf
    · rw [hx]; rfl
    · rw [hx]; decide
    · rw [t.cpu, stateEq]
      exact mem56
  have step56 : cpuStep c56.s (br 7 28 12 .BLTU) = cpuAdvance c56.s 4 := by
    apply branchPass c56.s 7 28 12 .BLTU
    exact decide_eq_false_iff_not.mpr (fun hc => hbFixed (cond56.mp hc))
  obtain ⟨t56⟩ := transition32 c56 (br 7 28 12 .BLTU) (o' := 60)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode56 a.preset _ c56.board) retire56
    (by rw [step56]; exact advanceAt c56.pc 4) (by rw [step56]; exact c56.placed)
  let c60 := t56.next
  have p60 := p56.advance (a := a) t56 rfl rfl (by rw [step56]; exact p56.regs)
  have mem60 : c60.s.mem = e.cpu.mem := by rw [t56.cpu, step56]; exact mem56
  have reg60_7 : c60.s.reg 7 = addr (exactSize a.preset nodes validators) := by
    rw [t56.cpu, step56]
    exact reg56_7

  have hx : outcome m a = .success := by
    change exitFor a.preset nodes validators = _
    simp [exitFor, hbValidator, hbNode, hbParts, hbFixed]
  have hOut60 : c60.s.reg 11 = addr a.size := p60.regs.output.trans hout
  have winSize := ramOfBytes a.size hfSize (fun q h => hm.dataRAM _ (hv.writePerm _ h).1)
  have halSize : (addr a.size).toNat % 8 = 0 := by
    rw [addr_exact (by unfold Fits at hfSize; omega)]
    exact he.2.2.1
  have hstored : Placed a.preset e.canRead e.base
      (store64Mem e.cpu.mem (addr a.size) (addr (exactSize a.preset nodes validators))) := by
    apply keepImage c0.placed
    · rwa [addr_exact (by unfold Fits at hfSize; omega)]
    · intro q hq
      rw [addr_exact (by unfold Fits at hfSize; omega)] at hq
      simpa only [image, hm.size] using hv.dataApart q hq
  have step60 : cpuStep c60.s storeSize = { cpuAdvance c60.s 4 with
      mem := store64Mem e.cpu.mem (addr a.size) (addr (exactSize a.preset nodes validators)) } := by
    change { cpuAdvance c60.s 4 with
      mem := store64Mem c60.s.mem (c60.s.reg 11 + 0#64) (c60.s.reg 7) } = _
    rw [BitVec.add_zero, mem60, hOut60, reg60_7]
  obtain ⟨t60⟩ := transition32 c60 storeSize (o' := 64)
    (by decide) (by decide) (by cases a.preset <;> decide) (decode60 a.preset _ c60.board)
    (retireStore c60.m c60.s c60.agree c60.board (hOut60.symm ▸ winSize) (hOut60.symm ▸ halSize))
    (by rw [step60]; exact advanceAt c60.pc 4) (by rw [step60]; exact hstored)
  let c64 := t60.next
  have ev60 : accesses c60.s storeSize = (atOffset e a 60).accesses := by
    change [DataAccess.mk true (c60.s.reg 11 + 0#64) 8] = _
    rw [BitVec.add_zero, hOut60] <;> rfl
  have p64 := p60.advance t60 rfl ev60 (by rw [step60]; exact p60.regs)
  obtain ⟨t64⟩ := transition16 c64 (cStatus 0) (o' := 66)
    (by decide) (by decide) (by decide) (by cases a.preset <;> decide) (decode64 a.preset _ c64.board)
    (retireStatus c64.m c64.s c64.agree c64.board 0 (by decide))
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c64.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c64.placed)
  have p66 := p64.advance (a := a) t64 rfl rfl (p64.regs.put 2 10 0 (by decide))
  apply complete e m a ⟨hm, hv⟩ t64.next _ p66 (Or.inl rfl)
  · rw [hx]; rfl
  · rw [ite_eq_left hx, t64.cpu]
    exact putSelf _ _ _ _ (by decide)
  · rw [ite_eq_left hx, t64.cpu, cpuStep, cpuPut_mem, cpuAdvance_mem, t60.cpu, step60]

end Lantern.Proofs.RISCV64.lantern_store_size
