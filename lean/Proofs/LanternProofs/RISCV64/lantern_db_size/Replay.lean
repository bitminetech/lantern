import LanternProofs.RISCV64.lantern_db_size.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_db_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false


def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.cpu.reg 2,
    match off with
    | 0 => [⟨false, addr (a.room + 8), 8⟩]
    | 32 => [⟨false, addr a.room, 8⟩]
    | 68 => [⟨true, addr a.size, 8⟩]
    | _ => [], none⟩

def events (e : Env) (a : Args) (exit : Exit) : List Event :=
  (path exit).map fun row => atOffset e a row.1

def readsSlots (exit : Exit) : Bool := prefixCount exit ≥ 12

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
    (hd : ∀ q, Within a.toNat 8 q → ¬Within b.toNat 80 q) :
    Placed canRead b (store64Mem m a v) := by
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

structure Cursor (canRead : Addr → Nat → Bool) (base : Addr) (off : Nat) where
  m : SailMachine
  s : CPU
  board : ScalarBoard m
  agree : Agrees canRead m s
  placed : Placed canRead base s.mem
  pc : s.pc = base + addr off

structure Transition {base : Addr} {off off' : Nat}
    (cur : Cursor canRead base off) (i : instruction) where
  next : Cursor canRead base off'
  cpu : next.s = cpuStep cur.s i
  retired : stepScalar.run cur.m = .ok (some i) next.m
  system : SystemRegistersAgree cur.m next.m

theorem transition16 {b : Addr} {o o' : Nat} (cur : Cursor canRead b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 2 ≤ 80) (hw : o + 4 ≤ 80 ∨ o % 4 = 2)
    (wide : isRVC (half o) = true) (hd : Dec16 cur.m o i) (rt : Retired canRead cur.m cur.s 2 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed canRead b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step16 cur.agree cur.board cur.placed o he hr cur.pc hw i wide hd hret, hsys⟩⟩

theorem transition32 {b : Addr} {o o' : Nat} (cur : Cursor canRead b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 4 ≤ 80) (wide : isRVC (half o) = false)
    (hd : Dec32 cur.m o i) (rt : Retired canRead cur.m cur.s 4 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed canRead b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step32 cur.agree cur.board cur.placed o he hr cur.pc i wide hd hret, hsys⟩⟩

theorem chain {b : Addr} {o o' : Nat} {c : Cursor canRead b o} {i : instruction}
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

private structure Prefix (e : Env) {off : Nat} (c : Cursor e.canRead e.base off) (es : List Event) : Prop where
  walk : ∀ {mf sf tail}, SailWalk e.canRead c.m c.s mf sf tail →
    SailWalk e.canRead e.sail e.cpu mf sf (es ++ tail)
  sys : SystemRegistersAgree e.sail c.m
  regs : Preserved e c.s

private theorem initial (e : Env) (c : Cursor e.canRead e.base 0) (hm : c.m = e.sail)
    (hc : c.s = e.cpu) : Prefix e c [] := by
  refine ⟨?_, ?_, fun r _ _ _ _ _ => by rw [hc]⟩
  · intro mf sf tail hw
    simpa only [hm, hc, List.nil_append] using hw
  · rw [hm]
    exact fun _ _ => rfl

private theorem Prefix.advance {e : Env} {off off' : Nat} {c : Cursor e.canRead e.base off}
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
    (c : Cursor canRead b o) (ho : o < 80) (he : o % 2 = 0) : c.s.pc.toNat % 2 = 0 := by
  rw [c.pc, pcNat c.placed ho]
  have := c.placed.aligned
  omega

private theorem pcOffset {canRead : Addr → Nat → Bool} {b : Addr} {o n : Nat}
    (c : Cursor canRead b o) :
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
    store64Mem e.cpu.mem (addr a.size) (addr (exactSize (u64At m a.room) (u64At m (a.room + 8))))
    else e.cpu.mem

private theorem preservedAvoids :
    ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
      let x := BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val]
      x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 28 ∧ x ≠ 10 := by decide

private theorem complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {o : Nat} (c : Cursor e.canRead e.base o) (es : List Event) (p : Prefix e c es)
    (hret : o = 74 ∨ o = 78)
    (htrace : events e a (outcome m a) = es ++ [atOffset e a o])
    (hs : c.s.reg 10 = if outcome m a = .success then 0 else 4)
    (hm : c.s.mem = if outcome m a = .success then
      store64Mem e.cpu.mem (addr a.size) (addr (exactSize (u64At m a.room) (u64At m (a.room + 8))))
      else e.cpu.mem) : Nonempty (Replay e m a) := by
  have hwide : isRVC (half o) = true := by rcases hret with rfl | rfl <;> decide
  have hdec : Dec16 c.m o returnInst := by
    rcases hret with rfl | rfl
    · exact decode74 _ c.board
    · exact decode78 _ c.board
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
    (c : Cursor e.canRead e.base 76) (es : List Event) (p : Prefix e c es)
    (htrace : events e a (outcome m a) = es ++ [atOffset e a 76, atOffset e a 78])
    (hexit : outcome m a ≠ .success) (hm : c.s.mem = e.cpu.mem) : Nonempty (Replay e m a) := by
  obtain ⟨t⟩ := transition16 c (cStatus 4) (o' := 78) (by decide) (by decide) (by decide) (by decide)
    (decode76 _ c.board) (retireStatus c.m c.s c.agree c.board 4 (by decide))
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
  let slots := u64At m a.room
  let roots := u64At m (a.room + 8)
  have hs : slots < 2 ^ 64 := DbSize.u64At_lt _ _
  have hr : roots < 2 ^ 64 := DbSize.u64At_lt _ _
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
  let c0 : Cursor e.canRead e.base 0 := ⟨e.sail, e.cpu,
    hm.board ▸ hv.board, (by change StateAgrees e.canRead e.sail e.cpu; rw [← hm.view]; exact hv.view),
    hm.placed ▸ hv.placed, by rw [hv.pc, hm.entryOffset]⟩
  have p0 := initial e c0 rfl rfl
  have hAddr0 : c0.s.reg 10 + (8#12).signExtend 64 = addr (a.room + 8) := by
    change e.cpu.reg 10 + addr 8 = _
    rw [hi, ← BitVec.ofNat_add]
  have step0 : cpuStep c0.s (loadRoom 8) = cpuPut (cpuAdvance c0.s 4) 5 (addr roots) := by
    change cpuPut (cpuAdvance c0.s 4) 5
      (read64Mem c0.s.mem (c0.s.reg 10 + (8#12).signExtend 64)) = _
    rw [hAddr0, valR]
  obtain ⟨t0⟩ := transition32 c0 (loadRoom 8) (o' := 4)
    (by decide) (by decide) (by decide) (decode0 _ c0.board)
    (retireLoad c0.m c0.s c0.agree c0.board 8 (hAddr0.symm ▸ winR)
      (hAddr0.symm ▸ halRoom 8 (by decide) (by decide)) (hAddr0.symm ▸ readR))
    (by rw [step0, cpuPut_pc]; exact advanceAt c0.pc 4)
    (by rw [step0, cpuPut_mem, cpuAdvance_mem]; exact c0.placed)
  let c4 := t0.next
  have p4 := p0.advance (a := a) t0 rfl (by change [DataAccess.mk false (c0.s.reg 10 + (8#12).signExtend 64) 8] = _; rw [hAddr0]; rfl) (by rw [step0]; exact p0.regs.put 4 _ _ (by decide))
  have mem4 : c4.s.mem = e.cpu.mem := by rw [t0.cpu, step0, cpuPut_mem, cpuAdvance_mem]
  have reg4_5 : c4.s.reg 5 = addr roots := by
    rw [t0.cpu, step0]
    exact putSelf _ _ _ _ (by decide)
  have reg4_10 : c4.s.reg 10 = addr a.room := by
    rw [t0.cpu, step0]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5)).trans hi
  have cond4 : c4.s.reg 5 = c4.s.reg 0 ↔ roots = 0 := by
    rw [reg4_5, (show c4.s.reg 0 = 0#64 from rfl)]
    rw [addr_zero_iff hr]
  have retire4 := retireBeq c4.m c4.s c4.agree c4.board 5 0 72 (by decide) (pcEven c4 (by decide) (by decide))
  by_cases hz : roots = 0
  · have stateEq : cpuStep c4.s (br 5 0 72 .BEQ) = { c4.s with pc := c4.s.pc + addr 72 } := by
      apply branchTaken c4.s 5 0 72 .BEQ
      exact decide_eq_true (cond4.mpr hz)
    obtain ⟨t⟩ := transition32 c4 (br 5 0 72 .BEQ) (o' := 76)
      (by decide) (by decide) (by decide) (decode4 _ c4.board) retire4
      (by rw [stateEq]; exact pcOffset c4) (by rw [stateEq]; exact c4.placed)
    have pf := p4.advance (a := a) t rfl rfl (by rw [stateEq]; exact p4.regs)
    have hx : outcome m a = .zeroRoots := by
      change exitFor slots roots = _
      simp [exitFor, hz]
    apply failAt e m a ⟨hm, hv⟩ t.next _ pf
    · rw [hx]; rfl
    · rw [hx]; decide
    · rw [t.cpu, stateEq]
      exact mem4
  have step4 : cpuStep c4.s (br 5 0 72 .BEQ) = cpuAdvance c4.s 4 := by
    apply branchPass c4.s 5 0 72 .BEQ
    exact decide_eq_false_iff_not.mpr (fun hc => hz (cond4.mp hc))
  obtain ⟨t4⟩ := transition32 c4 (br 5 0 72 .BEQ) (o' := 8)
    (by decide) (by decide) (by decide) (decode4 _ c4.board) retire4
    (by rw [step4]; exact advanceAt c4.pc 4) (by rw [step4]; exact c4.placed)
  let c8 := t4.next
  have p8 := p4.advance (a := a) t4 rfl rfl (by rw [step4]; exact p4.regs)
  have mem8 : c8.s.mem = e.cpu.mem := by rw [t4.cpu, step4]; exact mem4
  have reg8_5 : c8.s.reg 5 = addr roots := by
    rw [t4.cpu, step4]
    exact reg4_5
  have reg8_10 : c8.s.reg 10 = addr a.room := by
    rw [t4.cpu, step4]
    exact reg4_10
  have step8 : cpuStep c8.s (addi 6 5 (-1)) = cpuPut (cpuAdvance c8.s 4) 6 (addr roots - 1#64) := by
    change cpuPut (cpuAdvance c8.s 4) 6 (c8.s.reg 5 + -(1#64)) = _
    rw [reg8_5, ← BitVec.sub_eq_add_neg]
  obtain ⟨t8⟩ := transition32 c8 (addi 6 5 (-1)) (o' := 12)
    (by decide) (by decide) (by decide) (decode8 _ c8.board)
    (retireAddi c8.m c8.s c8.agree c8.board 6 5 (-1))
    (by rw [step8, cpuPut_pc]; exact advanceAt c8.pc 4)
    (by rw [step8, cpuPut_mem, cpuAdvance_mem]; exact c8.placed)
  let c12 := t8.next
  have p12 := p8.advance (a := a) t8 rfl rfl (by rw [step8]; exact p8.regs.put 4 _ _ (by decide))
  have mem12 : c12.s.mem = e.cpu.mem := by rw [t8.cpu, step8, cpuPut_mem, cpuAdvance_mem]; exact mem8
  have reg12_5 : c12.s.reg 5 = addr roots := by
    rw [t8.cpu, step8]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans reg8_5
  have reg12_6 : c12.s.reg 6 = addr roots - 1#64 := by
    rw [t8.cpu, step8]
    exact putSelf _ _ _ _ (by decide)
  have reg12_10 : c12.s.reg 10 = addr a.room := by
    rw [t8.cpu, step8]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 6)).trans reg8_10
  have step12 : cpuStep c12.s (alu 6 6 5 .AND) = cpuPut (cpuAdvance c12.s 4) 6 ((addr roots - 1#64) &&& addr roots) := by
    change cpuPut (cpuAdvance c12.s 4) 6 (c12.s.reg 6 &&& c12.s.reg 5) = _
    rw [reg12_6, reg12_5]
  obtain ⟨t12⟩ := transition32 c12 (alu 6 6 5 .AND) (o' := 16)
    (by decide) (by decide) (by decide) (decode12 _ c12.board)
    (retireAnd c12.m c12.s c12.agree c12.board 6 6 5)
    (by rw [step12, cpuPut_pc]; exact advanceAt c12.pc 4)
    (by rw [step12, cpuPut_mem, cpuAdvance_mem]; exact c12.placed)
  let c16 := t12.next
  have p16 := p12.advance (a := a) t12 rfl rfl (by rw [step12]; exact p12.regs.put 4 _ _ (by decide))
  have mem16 : c16.s.mem = e.cpu.mem := by rw [t12.cpu, step12, cpuPut_mem, cpuAdvance_mem]; exact mem12
  have reg16_5 : c16.s.reg 5 = addr roots := by
    rw [t12.cpu, step12]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans reg12_5
  have reg16_6 : c16.s.reg 6 = (addr roots - 1#64) &&& addr roots := by
    rw [t12.cpu, step12]
    exact putSelf _ _ _ _ (by decide)
  have reg16_10 : c16.s.reg 10 = addr a.room := by
    rw [t12.cpu, step12]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 6)).trans reg12_10
  have cond16 : c16.s.reg 6 ≠ c16.s.reg 0 ↔ ¬roots.isPowerOfTwo := by
    rw [reg16_6, (show c16.s.reg 0 = 0#64 from rfl)]
    rw [BitVec.and_comm]
    exact not_congr (rootsTest hr hz)
  have retire16 := retireBne c16.m c16.s c16.agree c16.board 6 0 60 (by decide) (pcEven c16 (by decide) (by decide))
  by_cases hp : ¬roots.isPowerOfTwo
  · have stateEq : cpuStep c16.s (br 6 0 60 .BNE) = { c16.s with pc := c16.s.pc + addr 60 } := by
      apply branchTaken c16.s 6 0 60 .BNE
      exact decide_eq_true (cond16.mpr hp)
    obtain ⟨t⟩ := transition32 c16 (br 6 0 60 .BNE) (o' := 76)
      (by decide) (by decide) (by decide) (decode16 _ c16.board) retire16
      (by rw [stateEq]; exact pcOffset c16) (by rw [stateEq]; exact c16.placed)
    have pf := p16.advance (a := a) t rfl rfl (by rw [stateEq]; exact p16.regs)
    have hx : outcome m a = .invalidRoots := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp]
    apply failAt e m a ⟨hm, hv⟩ t.next _ pf
    · rw [hx]; rfl
    · rw [hx]; decide
    · rw [t.cpu, stateEq]
      exact mem16
  have step16 : cpuStep c16.s (br 6 0 60 .BNE) = cpuAdvance c16.s 4 := by
    apply branchPass c16.s 6 0 60 .BNE
    exact decide_eq_false_iff_not.mpr (fun hc => hp (cond16.mp hc))
  obtain ⟨t16⟩ := transition32 c16 (br 6 0 60 .BNE) (o' := 20)
    (by decide) (by decide) (by decide) (decode16 _ c16.board) retire16
    (by rw [step16]; exact advanceAt c16.pc 4) (by rw [step16]; exact c16.placed)
  let c20 := t16.next
  have p20 := p16.advance (a := a) t16 rfl rfl (by rw [step16]; exact p16.regs)
  have mem20 : c20.s.mem = e.cpu.mem := by rw [t16.cpu, step16]; exact mem16
  have hp : roots.isPowerOfTwo := Classical.not_not.mp hp
  have reg20_5 : c20.s.reg 5 = addr roots := by
    rw [t16.cpu, step16]
    exact reg16_5
  have reg20_10 : c20.s.reg 10 = addr a.room := by
    rw [t16.cpu, step16]
    exact reg16_10
  have step20 : cpuStep c20.s (shift 6 5 61 .SRLI) = cpuPut (cpuAdvance c20.s 4) 6 (addr roots >>> 61) := by
    change cpuPut (cpuAdvance c20.s 4) 6 (c20.s.reg 5 >>> 61) = _
    rw [reg20_5]
  obtain ⟨t20⟩ := transition32 c20 (shift 6 5 61 .SRLI) (o' := 24)
    (by decide) (by decide) (by decide) (decode20 _ c20.board)
    (retireSrl c20.m c20.s c20.agree c20.board 6 5 61)
    (by rw [step20, cpuPut_pc]; exact advanceAt c20.pc 4)
    (by rw [step20, cpuPut_mem, cpuAdvance_mem]; exact c20.placed)
  let c24 := t20.next
  have p24 := p20.advance (a := a) t20 rfl rfl (by rw [step20]; exact p20.regs.put 4 _ _ (by decide))
  have mem24 : c24.s.mem = e.cpu.mem := by rw [t20.cpu, step20, cpuPut_mem, cpuAdvance_mem]; exact mem20
  have reg24_5 : c24.s.reg 5 = addr roots := by
    rw [t20.cpu, step20]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans reg20_5
  have reg24_6 : c24.s.reg 6 = addr roots >>> 61 := by
    rw [t20.cpu, step20]
    exact putSelf _ _ _ _ (by decide)
  have reg24_10 : c24.s.reg 10 = addr a.room := by
    rw [t20.cpu, step20]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 6)).trans reg20_10
  have cond24 : c24.s.reg 6 ≠ c24.s.reg 0 ↔ 2 ^ 64 ≤ roots * 8 := by
    rw [reg24_6, (show c24.s.reg 0 = 0#64 from rfl)]
    exact (not_congr (rootBytesHigh hr)).trans Nat.not_lt
  have retire24 := retireBne c24.m c24.s c24.agree c24.board 6 0 52 (by decide) (pcEven c24 (by decide) (by decide))
  by_cases hbRoot : 2 ^ 64 ≤ roots * 8
  · have stateEq : cpuStep c24.s (br 6 0 52 .BNE) = { c24.s with pc := c24.s.pc + addr 52 } := by
      apply branchTaken c24.s 6 0 52 .BNE
      exact decide_eq_true (cond24.mpr hbRoot)
    obtain ⟨t⟩ := transition32 c24 (br 6 0 52 .BNE) (o' := 76)
      (by decide) (by decide) (by decide) (decode24 _ c24.board) retire24
      (by rw [stateEq]; exact pcOffset c24) (by rw [stateEq]; exact c24.placed)
    have pf := p24.advance (a := a) t rfl rfl (by rw [stateEq]; exact p24.regs)
    have hx : outcome m a = .rootOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot]
    apply failAt e m a ⟨hm, hv⟩ t.next _ pf
    · rw [hx]; rfl
    · rw [hx]; decide
    · rw [t.cpu, stateEq]
      exact mem24
  have step24 : cpuStep c24.s (br 6 0 52 .BNE) = cpuAdvance c24.s 4 := by
    apply branchPass c24.s 6 0 52 .BNE
    exact decide_eq_false_iff_not.mpr (fun hc => hbRoot (cond24.mp hc))
  obtain ⟨t24⟩ := transition32 c24 (br 6 0 52 .BNE) (o' := 28)
    (by decide) (by decide) (by decide) (decode24 _ c24.board) retire24
    (by rw [step24]; exact advanceAt c24.pc 4) (by rw [step24]; exact c24.placed)
  let c28 := t24.next
  have p28 := p24.advance (a := a) t24 rfl rfl (by rw [step24]; exact p24.regs)
  have mem28 : c28.s.mem = e.cpu.mem := by rw [t24.cpu, step24]; exact mem24
  have reg28_5 : c28.s.reg 5 = addr roots := by
    rw [t24.cpu, step24]
    exact reg24_5
  have reg28_10 : c28.s.reg 10 = addr a.room := by
    rw [t24.cpu, step24]
    exact reg24_10
  have step28 : cpuStep c28.s (shift 7 5 3 .SLLI) = cpuPut (cpuAdvance c28.s 4) 7 (addr (roots * 8)) := by
    change cpuPut (cpuAdvance c28.s 4) 7 (c28.s.reg 5 <<< 3) = _
    rw [reg28_5, rootBytesLow]
  obtain ⟨t28⟩ := transition32 c28 (shift 7 5 3 .SLLI) (o' := 32)
    (by decide) (by decide) (by decide) (decode28 _ c28.board)
    (retireSll c28.m c28.s c28.agree c28.board 7 5 3)
    (by rw [step28, cpuPut_pc]; exact advanceAt c28.pc 4)
    (by rw [step28, cpuPut_mem, cpuAdvance_mem]; exact c28.placed)
  let c32 := t28.next
  have p32 := p28.advance (a := a) t28 rfl rfl (by rw [step28]; exact p28.regs.put 4 _ _ (by decide))
  have mem32 : c32.s.mem = e.cpu.mem := by rw [t28.cpu, step28, cpuPut_mem, cpuAdvance_mem]; exact mem28
  have reg32_7 : c32.s.reg 7 = addr (roots * 8) := by
    rw [t28.cpu, step28]
    exact putSelf _ _ _ _ (by decide)
  have reg32_10 : c32.s.reg 10 = addr a.room := by
    rw [t28.cpu, step28]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 7)).trans reg28_10
  have hAddr32 : c32.s.reg 10 + (0#12).signExtend 64 = addr (a.room + 0) := by
    change c32.s.reg 10 + 0#64 = _
    rw [BitVec.add_zero, reg32_10, Nat.add_zero]
  have step32 : cpuStep c32.s (loadRoom 0) = cpuPut (cpuAdvance c32.s 4) 5 (addr slots) := by
    change cpuPut (cpuAdvance c32.s 4) 5
      (read64Mem c32.s.mem (c32.s.reg 10 + (0#12).signExtend 64)) = _
    rw [hAddr32, mem32, valS, Nat.add_zero]
  obtain ⟨t32⟩ := transition32 c32 (loadRoom 0) (o' := 36)
    (by decide) (by decide) (by decide) (decode32 _ c32.board)
    (retireLoad c32.m c32.s c32.agree c32.board 0 (hAddr32.symm ▸ winS)
      (hAddr32.symm ▸ halRoom 0 (by decide) (by decide)) (hAddr32.symm ▸ readS))
    (by rw [step32, cpuPut_pc]; exact advanceAt c32.pc 4)
    (by rw [step32, cpuPut_mem, cpuAdvance_mem]; exact c32.placed)
  let c36 := t32.next
  have p36 := p32.advance (a := a) t32 rfl (by change [DataAccess.mk false (c32.s.reg 10 + (0#12).signExtend 64) 8] = _; rw [hAddr32]; rfl) (by rw [step32]; exact p32.regs.put 4 _ _ (by decide))
  have mem36 : c36.s.mem = e.cpu.mem := by rw [t32.cpu, step32, cpuPut_mem, cpuAdvance_mem]; exact mem32
  have reg36_5 : c36.s.reg 5 = addr slots := by
    rw [t32.cpu, step32]
    exact putSelf _ _ _ _ (by decide)
  have reg36_7 : c36.s.reg 7 = addr (roots * 8) := by
    rw [t32.cpu, step32]
    exact (putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 5)).trans reg32_7
  have step36 : cpuStep c36.s (addi 6 0 104) = cpuPut (cpuAdvance c36.s 4) 6 (104#64) := by
    change cpuPut (cpuAdvance c36.s 4) 6 (0#64 + 104#64) = _
    rw [BitVec.zero_add]
  obtain ⟨t36⟩ := transition32 c36 (addi 6 0 104) (o' := 40)
    (by decide) (by decide) (by decide) (decode36 _ c36.board)
    (retireAddi c36.m c36.s c36.agree c36.board 6 0 104)
    (by rw [step36, cpuPut_pc]; exact advanceAt c36.pc 4)
    (by rw [step36, cpuPut_mem, cpuAdvance_mem]; exact c36.placed)
  let c40 := t36.next
  have p40 := p36.advance (a := a) t36 rfl rfl (by rw [step36]; exact p36.regs.put 4 _ _ (by decide))
  have mem40 : c40.s.mem = e.cpu.mem := by rw [t36.cpu, step36, cpuPut_mem, cpuAdvance_mem]; exact mem36
  have reg40_5 : c40.s.reg 5 = addr slots := by
    rw [t36.cpu, step36]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans reg36_5
  have reg40_6 : c40.s.reg 6 = 104#64 := by
    rw [t36.cpu, step36]
    exact putSelf _ _ _ _ (by decide)
  have reg40_7 : c40.s.reg 7 = addr (roots * 8) := by
    rw [t36.cpu, step36]
    exact (putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 6)).trans reg36_7
  have step40 : cpuStep c40.s (multiply 28 mulhuOp) = cpuPut (cpuAdvance c40.s 4) 28 (addr (slots * 104 / 2 ^ 64)) := by
    change cpuPut (cpuAdvance c40.s 4) 28 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (c40.s.reg 5) (c40.s.reg 6) .High) = _
    rw [reg40_5, reg40_6, mulhu_stride, addr_exact hs]
  obtain ⟨t40⟩ := transition32 c40 (multiply 28 mulhuOp) (o' := 44)
    (by decide) (by decide) (by decide) (decode40 _ c40.board)
    (retireMultiply c40.m c40.s c40.agree c40.board 28 mulhuOp)
    (by rw [step40, cpuPut_pc]; exact advanceAt c40.pc 4)
    (by rw [step40, cpuPut_mem, cpuAdvance_mem]; exact c40.placed)
  let c44 := t40.next
  have p44 := p40.advance (a := a) t40 rfl rfl (by rw [step40]; exact p40.regs.put 4 _ _ (by decide))
  have mem44 : c44.s.mem = e.cpu.mem := by rw [t40.cpu, step40, cpuPut_mem, cpuAdvance_mem]; exact mem40
  have reg44_5 : c44.s.reg 5 = addr slots := by
    rw [t40.cpu, step40]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 28)).trans reg40_5
  have reg44_6 : c44.s.reg 6 = 104#64 := by
    rw [t40.cpu, step40]
    exact (putOther _ _ _ _ _ (by decide : (6 : Reg) ≠ 28)).trans reg40_6
  have reg44_7 : c44.s.reg 7 = addr (roots * 8) := by
    rw [t40.cpu, step40]
    exact (putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 28)).trans reg40_7
  have reg44_28 : c44.s.reg 28 = addr (slots * 104 / 2 ^ 64) := by
    rw [t40.cpu, step40]
    exact putSelf _ _ _ _ (by decide)
  have cond44 : c44.s.reg 28 ≠ c44.s.reg 0 ↔ 2 ^ 64 ≤ slots * 104 := by
    rw [reg44_28, (show c44.s.reg 0 = 0#64 from rfl)]
    exact (not_congr (addr_zero_iff (by omega))).trans (show ¬slots * 104 / 2 ^ 64 = 0 ↔ _ by omega)
  have retire44 := retireBne c44.m c44.s c44.agree c44.board 28 0 32 (by decide) (pcEven c44 (by decide) (by decide))
  by_cases hbSlot : 2 ^ 64 ≤ slots * 104
  · have stateEq : cpuStep c44.s (br 28 0 32 .BNE) = { c44.s with pc := c44.s.pc + addr 32 } := by
      apply branchTaken c44.s 28 0 32 .BNE
      exact decide_eq_true (cond44.mpr hbSlot)
    obtain ⟨t⟩ := transition32 c44 (br 28 0 32 .BNE) (o' := 76)
      (by decide) (by decide) (by decide) (decode44 _ c44.board) retire44
      (by rw [stateEq]; exact pcOffset c44) (by rw [stateEq]; exact c44.placed)
    have pf := p44.advance (a := a) t rfl rfl (by rw [stateEq]; exact p44.regs)
    have hx : outcome m a = .slotOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot, hbSlot]
    apply failAt e m a ⟨hm, hv⟩ t.next _ pf
    · rw [hx]; rfl
    · rw [hx]; decide
    · rw [t.cpu, stateEq]
      exact mem44
  have step44 : cpuStep c44.s (br 28 0 32 .BNE) = cpuAdvance c44.s 4 := by
    apply branchPass c44.s 28 0 32 .BNE
    exact decide_eq_false_iff_not.mpr (fun hc => hbSlot (cond44.mp hc))
  obtain ⟨t44⟩ := transition32 c44 (br 28 0 32 .BNE) (o' := 48)
    (by decide) (by decide) (by decide) (decode44 _ c44.board) retire44
    (by rw [step44]; exact advanceAt c44.pc 4) (by rw [step44]; exact c44.placed)
  let c48 := t44.next
  have p48 := p44.advance (a := a) t44 rfl rfl (by rw [step44]; exact p44.regs)
  have mem48 : c48.s.mem = e.cpu.mem := by rw [t44.cpu, step44]; exact mem44
  have reg48_5 : c48.s.reg 5 = addr slots := by
    rw [t44.cpu, step44]
    exact reg44_5
  have reg48_6 : c48.s.reg 6 = 104#64 := by
    rw [t44.cpu, step44]
    exact reg44_6
  have reg48_7 : c48.s.reg 7 = addr (roots * 8) := by
    rw [t44.cpu, step44]
    exact reg44_7
  have step48 : cpuStep c48.s (multiply 5 mulOp) = cpuPut (cpuAdvance c48.s 4) 5 (addr (slots * 104)) := by
    change cpuPut (cpuAdvance c48.s 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed (c48.s.reg 5) (c48.s.reg 6) .Low) = _
    rw [reg48_5, reg48_6, mul_stride, addr_exact hs]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [addr, Nat.mod_mod]
  obtain ⟨t48⟩ := transition32 c48 (multiply 5 mulOp) (o' := 52)
    (by decide) (by decide) (by decide) (decode48 _ c48.board)
    (retireMultiply c48.m c48.s c48.agree c48.board 5 mulOp)
    (by rw [step48, cpuPut_pc]; exact advanceAt c48.pc 4)
    (by rw [step48, cpuPut_mem, cpuAdvance_mem]; exact c48.placed)
  let c52 := t48.next
  have p52 := p48.advance (a := a) t48 rfl rfl (by rw [step48]; exact p48.regs.put 4 _ _ (by decide))
  have mem52 : c52.s.mem = e.cpu.mem := by rw [t48.cpu, step48, cpuPut_mem, cpuAdvance_mem]; exact mem48
  have reg52_5 : c52.s.reg 5 = addr (slots * 104) := by
    rw [t48.cpu, step48]
    exact putSelf _ _ _ _ (by decide)
  have reg52_7 : c52.s.reg 7 = addr (roots * 8) := by
    rw [t48.cpu, step48]
    exact (putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 5)).trans reg48_7
  have step52 : cpuStep c52.s (alu 28 7 5 .ADD) = cpuPut (cpuAdvance c52.s 4) 28 (addr (roots * 8 + slots * 104)) := by
    change cpuPut (cpuAdvance c52.s 4) 28 (c52.s.reg 7 + c52.s.reg 5) = _
    rw [reg52_7, reg52_5, ← BitVec.ofNat_add]
  obtain ⟨t52⟩ := transition32 c52 (alu 28 7 5 .ADD) (o' := 56)
    (by decide) (by decide) (by decide) (decode52 _ c52.board)
    (retireAdd c52.m c52.s c52.agree c52.board 28 7 5)
    (by rw [step52, cpuPut_pc]; exact advanceAt c52.pc 4)
    (by rw [step52, cpuPut_mem, cpuAdvance_mem]; exact c52.placed)
  let c56 := t52.next
  have p56 := p52.advance (a := a) t52 rfl rfl (by rw [step52]; exact p52.regs.put 4 _ _ (by decide))
  have mem56 : c56.s.mem = e.cpu.mem := by rw [t52.cpu, step52, cpuPut_mem, cpuAdvance_mem]; exact mem52
  have reg56_7 : c56.s.reg 7 = addr (roots * 8) := by
    rw [t52.cpu, step52]
    exact (putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 28)).trans reg52_7
  have reg56_28 : c56.s.reg 28 = addr (roots * 8 + slots * 104) := by
    rw [t52.cpu, step52]
    exact putSelf _ _ _ _ (by decide)
  have cond56 : (c56.s.reg 28).toNat < (c56.s.reg 7).toNat ↔ 2 ^ 64 ≤ roots * 8 + slots * 104 := by
    rw [reg56_28, reg56_7]
    exact addCarry (Nat.lt_of_not_ge hbRoot) (Nat.lt_of_not_ge hbSlot)
  have retire56 := retireBltu c56.m c56.s c56.agree c56.board 28 7 20 (by
      change Sail.BitVec.access (c56.s.pc + addr 20) 0 = 0#1
      rw [pcOffset c56 (n := 20)]
      apply access0_of_mod2
      rw [pcNat c56.placed (off := 76) (by decide)]
      have := c56.placed.aligned
      omega)
  by_cases hbParts : 2 ^ 64 ≤ roots * 8 + slots * 104
  · have stateEq : cpuStep c56.s (br 28 7 20 .BLTU) = { c56.s with pc := c56.s.pc + addr 20 } := by
      apply branchTaken c56.s 28 7 20 .BLTU
      exact decide_eq_true (cond56.mpr hbParts)
    obtain ⟨t⟩ := transition32 c56 (br 28 7 20 .BLTU) (o' := 76)
      (by decide) (by decide) (by decide) (decode56 _ c56.board) retire56
      (by rw [stateEq]; exact pcOffset c56) (by rw [stateEq]; exact c56.placed)
    have pf := p56.advance (a := a) t rfl rfl (by rw [stateEq]; exact p56.regs)
    have hx : outcome m a = .partsOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot, hbSlot, hbParts]
    apply failAt e m a ⟨hm, hv⟩ t.next _ pf
    · rw [hx]; rfl
    · rw [hx]; decide
    · rw [t.cpu, stateEq]
      exact mem56
  have step56 : cpuStep c56.s (br 28 7 20 .BLTU) = cpuAdvance c56.s 4 := by
    apply branchPass c56.s 28 7 20 .BLTU
    exact decide_eq_false_iff_not.mpr (fun hc => hbParts (cond56.mp hc))
  obtain ⟨t56⟩ := transition32 c56 (br 28 7 20 .BLTU) (o' := 60)
    (by decide) (by decide) (by decide) (decode56 _ c56.board) retire56
    (by rw [step56]; exact advanceAt c56.pc 4) (by rw [step56]; exact c56.placed)
  let c60 := t56.next
  have p60 := p56.advance (a := a) t56 rfl rfl (by rw [step56]; exact p56.regs)
  have mem60 : c60.s.mem = e.cpu.mem := by rw [t56.cpu, step56]; exact mem56
  have reg60_28 : c60.s.reg 28 = addr (roots * 8 + slots * 104) := by
    rw [t56.cpu, step56]
    exact reg56_28
  have step60 : cpuStep c60.s (addi 7 28 64) = cpuPut (cpuAdvance c60.s 4) 7 (addr (exactSize slots roots)) := by
    change cpuPut (cpuAdvance c60.s 4) 7 (c60.s.reg 28 + addr 64) = _
    rw [reg60_28, ← BitVec.ofNat_add]
    rfl
  obtain ⟨t60⟩ := transition32 c60 (addi 7 28 64) (o' := 64)
    (by decide) (by decide) (by decide) (decode60 _ c60.board)
    (retireAddi c60.m c60.s c60.agree c60.board 7 28 64)
    (by rw [step60, cpuPut_pc]; exact advanceAt c60.pc 4)
    (by rw [step60, cpuPut_mem, cpuAdvance_mem]; exact c60.placed)
  let c64 := t60.next
  have p64 := p60.advance (a := a) t60 rfl rfl (by rw [step60]; exact p60.regs.put 4 _ _ (by decide))
  have mem64 : c64.s.mem = e.cpu.mem := by rw [t60.cpu, step60, cpuPut_mem, cpuAdvance_mem]; exact mem60
  have reg64_7 : c64.s.reg 7 = addr (exactSize slots roots) := by
    rw [t60.cpu, step60]
    exact putSelf _ _ _ _ (by decide)
  have reg64_28 : c64.s.reg 28 = addr (roots * 8 + slots * 104) := by
    rw [t60.cpu, step60]
    exact (putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 7)).trans reg60_28
  have cond64 : (c64.s.reg 7).toNat < (c64.s.reg 28).toNat ↔ 2 ^ 64 ≤ exactSize slots roots := by
    rw [reg64_7, reg64_28]
    exact addCarry (Nat.lt_of_not_ge hbParts) (by decide : 64 < 2 ^ 64)
  have retire64 := retireBltu c64.m c64.s c64.agree c64.board 7 28 12 (by
      change Sail.BitVec.access (c64.s.pc + addr 12) 0 = 0#1
      rw [pcOffset c64 (n := 12)]
      apply access0_of_mod2
      rw [pcNat c64.placed (off := 76) (by decide)]
      have := c64.placed.aligned
      omega)
  by_cases hbFixed : 2 ^ 64 ≤ exactSize slots roots
  · have stateEq : cpuStep c64.s (br 7 28 12 .BLTU) = { c64.s with pc := c64.s.pc + addr 12 } := by
      apply branchTaken c64.s 7 28 12 .BLTU
      exact decide_eq_true (cond64.mpr hbFixed)
    obtain ⟨t⟩ := transition32 c64 (br 7 28 12 .BLTU) (o' := 76)
      (by decide) (by decide) (by decide) (decode64 _ c64.board) retire64
      (by rw [stateEq]; exact pcOffset c64) (by rw [stateEq]; exact c64.placed)
    have pf := p64.advance (a := a) t rfl rfl (by rw [stateEq]; exact p64.regs)
    have hx : outcome m a = .fixedOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot, hbSlot, hbParts, hbFixed]
    apply failAt e m a ⟨hm, hv⟩ t.next _ pf
    · rw [hx]; rfl
    · rw [hx]; decide
    · rw [t.cpu, stateEq]
      exact mem64
  have step64 : cpuStep c64.s (br 7 28 12 .BLTU) = cpuAdvance c64.s 4 := by
    apply branchPass c64.s 7 28 12 .BLTU
    exact decide_eq_false_iff_not.mpr (fun hc => hbFixed (cond64.mp hc))
  obtain ⟨t64⟩ := transition32 c64 (br 7 28 12 .BLTU) (o' := 68)
    (by decide) (by decide) (by decide) (decode64 _ c64.board) retire64
    (by rw [step64]; exact advanceAt c64.pc 4) (by rw [step64]; exact c64.placed)
  let c68 := t64.next
  have p68 := p64.advance (a := a) t64 rfl rfl (by rw [step64]; exact p64.regs)
  have mem68 : c68.s.mem = e.cpu.mem := by rw [t64.cpu, step64]; exact mem64
  have reg68_7 : c68.s.reg 7 = addr (exactSize slots roots) := by
    rw [t64.cpu, step64]
    exact reg64_7

  have hx : outcome m a = .success := by
    change exitFor slots roots = _
    simp [exitFor, hz, hp, hbRoot, hbSlot, hbParts, hbFixed]
  have hOut68 : c68.s.reg 11 = addr a.size := p68.regs.output.trans hout
  have winSize := ramOfBytes a.size hfSize (fun q h => hm.dataRAM _ (hv.writePerm _ h).1)
  have halSize : (addr a.size).toNat % 8 = 0 := by
    rw [addr_exact (by unfold Fits at hfSize; omega)]
    exact he.2.2.1
  have hstored : Placed e.canRead e.base
      (store64Mem e.cpu.mem (addr a.size) (addr (exactSize slots roots))) := by
    apply keepImage c0.placed
    · rwa [addr_exact (by unfold Fits at hfSize; omega)]
    · intro q hq
      rw [addr_exact (by unfold Fits at hfSize; omega)] at hq
      simpa only [image, hm.size] using hv.dataApart q hq
  have step68 : cpuStep c68.s storeSize = { cpuAdvance c68.s 4 with
      mem := store64Mem e.cpu.mem (addr a.size) (addr (exactSize slots roots)) } := by
    change { cpuAdvance c68.s 4 with
      mem := store64Mem c68.s.mem (c68.s.reg 11 + 0#64) (c68.s.reg 7) } = _
    rw [BitVec.add_zero, mem68, hOut68, reg68_7]
  obtain ⟨t68⟩ := transition32 c68 storeSize (o' := 72)
    (by decide) (by decide) (by decide) (decode68 _ c68.board)
    (retireStore c68.m c68.s c68.agree c68.board (hOut68.symm ▸ winSize) (hOut68.symm ▸ halSize))
    (by rw [step68]; exact advanceAt c68.pc 4) (by rw [step68]; exact hstored)
  let c72 := t68.next
  have ev68 : accesses c68.s storeSize = (atOffset e a 68).accesses := by
    change [DataAccess.mk true (c68.s.reg 11 + 0#64) 8] = _
    rw [BitVec.add_zero, hOut68] <;> rfl
  have p72 := p68.advance t68 rfl ev68 (by rw [step68]; exact p68.regs)
  obtain ⟨t72⟩ := transition16 c72 (cStatus 0) (o' := 74)
    (by decide) (by decide) (by decide) (by decide) (decode72 _ c72.board)
    (retireStatus c72.m c72.s c72.agree c72.board 0 (by decide))
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c72.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c72.placed)
  have p74 := p72.advance (a := a) t72 rfl rfl (p72.regs.put 2 10 0 (by decide))
  apply complete e m a ⟨hm, hv⟩ t72.next _ p74 (Or.inl rfl)
  · rw [hx]; rfl
  · rw [ite_eq_left hx, t72.cpu]
    exact putSelf _ _ _ _ (by decide)
  · rw [ite_eq_left hx, t72.cpu, cpuStep, cpuPut_mem, cpuAdvance_mem, t68.cpu, step68]

end Lantern.Proofs.RISCV64.lantern_db_size
