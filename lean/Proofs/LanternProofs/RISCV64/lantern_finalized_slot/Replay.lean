import LanternProofs.RISCV64.lantern_finalized_slot.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_finalized_slot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.FinalizedSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false


def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.cpu.reg 2, match off with
    | 0 => [⟨false, addr a.epoch, 8⟩]
    | 20 => [⟨true, addr a.out, 8⟩]
    | _ => [], none⟩

def prefixOffsets (m : Lantern.Reference.Memory) (a : Args) : List Nat :=
  [0, 4, 8, 12] ++ (if high m a = 0#64 then [] else [16])

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  (prefixOffsets m a ++ [20, 24, 28]).map (atOffset e a)

theorem eventBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).length ≤ 8 := by
  simp only [events, List.length_map, List.length_append, prefixOffsets]
  split <;> decide

theorem wordIn {a : Nat} {i : Nat} (hf : Fits a 8) (hi : i < 8) : Within a 8 (addr a + addr i) := by
  simpa only [Nat.add_zero] using AppStoreSlot.inside hf (off := 0) (by decide) hi

theorem ramOfBytes (a : Nat) (hf : Fits a 8) (h : ∀ p, Within a 8 p → RAMWindow p 1) :
    RAMWindow (addr a) 8 := by
  have hlo := h _ (by simpa only [BitVec.add_zero] using wordIn hf (i := 0) (by decide))
  have hhi := h _ (wordIn hf (i := 7) (by decide))
  have hh : (addr a + addr 7).toNat = (addr a).toNat + 7 := by
    unfold Fits at hf
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hlo.1, by have h' := hhi.2; rw [hh] at h'; omega⟩

variable {canRead : Addr → Nat → Bool}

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

structure Cursor (p : Preset) (canRead : Addr → Nat → Bool) (base : Addr) (off : Nat) where
  m : SailMachine
  s : CPU
  board : ScalarBoard m
  agree : Agrees canRead m s
  placed : Placed p canRead base s.mem
  pc : s.pc = base + addr off

structure Transition {base : Addr} {off off' : Nat}
    (cur : Cursor p canRead base off) (i : instruction) where
  next : Cursor p canRead base off'
  cpu : next.s = cpuStep cur.s i
  retired : stepScalar.run cur.m = .ok (some i) next.m
  system : SystemRegistersAgree cur.m next.m

theorem transition32 {b : Addr} {o o' : Nat} (cur : Cursor p canRead b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 4 ≤ 32) (wide : isRVC (half p o) = false)
    (hd : Dec32 p cur.m o i) (rt : Retired canRead cur.m cur.s 4 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed p canRead b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step32 cur.agree cur.board cur.placed o he hr cur.pc i wide hd hret, hsys⟩⟩

theorem chain {b : Addr} {o o' : Nat} {c : Cursor p canRead b o} {i : instruction}
    (t : Transition (off' := o') c i) (hn : isRetIns i = false) {mf sf es}
    (hs : SailWalk canRead t.next.m t.next.s mf sf es)
    {ev : Event} (he : ⟨c.s.pc, c.s.reg 2, accesses c.s i, none⟩ = ev) :
    SailWalk canRead c.m c.s mf sf (ev :: es) := by
  rw [← he]
  exact .step hn t.retired t.cpu t.next.agree hs

private def Preserved (e : Env) (s : CPU) : Prop :=
  ∀ r : Reg, r ≠ 12 → r ≠ 13 → r ≠ 10 → s.reg r = e.cpu.reg r

private theorem Preserved.put {e : Env} {s : CPU} (h : Preserved e s) (n : Nat)
    (rd : Reg) (v : Addr) (hm : rd = 12 ∨ rd = 13 ∨ rd = 10) :
    Preserved e (cpuPut (cpuAdvance s n) rd v) := by
  intro r h12 h13 h10
  rw [putOther s n rd r v (by rcases hm with rfl | rfl | rfl <;> assumption)]
  exact h _ h12 h13 h10

private theorem Preserved.sp {e : Env} {s : CPU} (h : Preserved e s) : s.reg 2 = e.cpu.reg 2 :=
  h 2 (by decide) (by decide) (by decide)

private theorem Preserved.ra {e : Env} {s : CPU} (h : Preserved e s) : s.reg 1 = e.cpu.reg 1 :=
  h 1 (by decide) (by decide) (by decide)

private theorem Preserved.output {e : Env} {s : CPU} (h : Preserved e s) : s.reg 11 = e.cpu.reg 11 :=
  h 11 (by decide) (by decide) (by decide)

private structure Prefix (e : Env) {off : Nat} (c : Cursor preset e.canRead e.base off) (es : List Event) : Prop where
  walk : ∀ {mf sf tail}, SailWalk e.canRead c.m c.s mf sf tail →
    SailWalk e.canRead e.sail e.cpu mf sf (es ++ tail)
  sys : SystemRegistersAgree e.sail c.m
  regs : Preserved e c.s

private theorem initial (e : Env) (c : Cursor preset e.canRead e.base 0) (hm : c.m = e.sail)
    (hc : c.s = e.cpu) : Prefix e c [] := by
  refine ⟨?_, ?_, fun r _ _ _ => by rw [hc]⟩
  · intro mf sf tail hw
    simpa only [hm, hc, List.nil_append] using hw
  · rw [hm]
    exact fun _ _ => rfl

private theorem Prefix.advance {e : Env} {off off' : Nat} {c : Cursor preset e.canRead e.base off}
    {es : List Event} {i : instruction} (h : Prefix e c es) (t : Transition (off' := off') c i)
    (hn : isRetIns i = false) (ha : accesses c.s i = (atOffset e a off).accesses)
    (hr : Preserved e (cpuStep c.s i)) : Prefix e t.next (es ++ [atOffset e a off]) := by
  refine ⟨?_, h.sys.trans t.system, t.cpu.symm ▸ hr⟩
  intro mf sf tail hw
  have he : (⟨c.s.pc, c.s.reg 2, accesses c.s i, none⟩ : Event) = atOffset e a off := by
    rw [c.pc, h.regs.sp, ha]
    rfl
  simpa only [List.append_assoc, List.singleton_append] using h.walk (chain t hn hw he)

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  status : final.cpu.reg 10 = 0
  written : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬writable m a q → final.cpu.mem q = m q

private theorem preservedAvoids :
    ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
      let x := BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val]
      x ≠ 12 ∧ x ≠ 13 ∧ x ≠ 10 := by decide

private theorem complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {o : Nat} (c : Cursor a.preset e.canRead e.base o) (es : List Event) (p : Prefix e c es)
    (hret : o = 28) (htrace : events e m a = es ++ [atOffset e a o])
    (hs : c.s.reg 10 = 0)
    (hw : HoldsU64 c.s.mem a.out (slot m a)) (hf : ∀ q, ¬writable m a q → c.s.mem q = m q) :
    Nonempty (Replay e m a) := by
  subst o
  have hwide : isRVC (half a.preset 28) = false := by cases a.preset <;> decide
  have hdec : Dec32 a.preset c.m 28 retInst := decode28 _ _ c.board
  have hal : (c.s.reg 1).toNat % 2 = 0 := p.regs.ra.symm ▸ ha.2.raEven
  obtain ⟨mf, hr, _, ag, hsys⟩ := retireReturn c.m c.s c.agree c.board hal
  have hstep := step32 c.agree c.board c.placed 28 (by decide) (by decide) c.pc
    retInst hwide hdec hr
  let final : Final := ⟨mf, cpuStep c.s retInst⟩
  have hev : (⟨c.s.pc, c.s.reg 2, accesses c.s retInst, none⟩ : Event) = atOffset e a 28 := by
    rw [c.pc, p.regs.sp]
    rfl
  have hcpu : cpuStep c.s retInst = { c.s with pc := c.s.reg 1 } := by
    have haddr : (c.s.reg 1#5 + (0#12).signExtend 64) &&& ~~~(1#64) = c.s.reg 1 := by
      change (c.s.reg 1#5 + 0#64) &&& ~~~(1#64) = c.s.reg 1
      rw [BitVec.add_zero]
      exact lantern_db_size.evenMask _ hal
    simp only [cpuStep, retInst, haddr]
    rfl
  have st : final.cpu.reg 10 = 0 := by
    change (cpuStep c.s retInst).reg 10 = _
    rw [hcpu]
    exact hs
  have me : final.cpu.mem = c.s.mem := by change (cpuStep c.s retInst).mem = _; rw [hcpu]
  refine ⟨⟨final, ?_, ?_, st, ⟨by rw [st]; rfl, me.symm ▸ hw⟩, me.symm ▸ hf⟩⟩
  · rw [htrace, ← hev]
    exact p.walk (.last rfl hstep rfl ag)
  · refine ⟨⟨?_, ?_⟩, p.sys.trans hsys⟩
    · change (cpuStep c.s retInst).pc = _
      rw [hcpu]
      exact p.regs.ra
    · intro r hr
      change (cpuStep c.s retInst).reg _ = _
      rw [hcpu]
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨h12, h13, h10⟩ := preservedAvoids ⟨k, hk⟩
      exact p.regs _ h12 h13 h10

private theorem keepCode (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) {mem mem' : Lantern.Reference.Memory}
    (hs : Placed a.preset e.canRead e.base mem)
    (h : ∀ p, ¬writable m a p → mem' p = mem p) : Placed a.preset e.canRead e.base mem' := by
  refine ⟨hs.window, hs.aligned, ?_, hs.mapped⟩
  intro j hj
  have hi : image e (e.base + addr j) := by
    unfold image Within
    rw [pcNat hs hj, ha.1.size]
    omega
  exact (h _ (fun hw => ha.2.dataApart _ hw hi)).trans (hs.loaded j hj)

private theorem wordAddress (x : Addr) : x + (0#12).signExtend 64 = x := by
  change x + 0#64 = x
  exact BitVec.add_zero x

private theorem shiftAmount (p : Preset) : (BitVec.ofNat 6 (shift p)).toNat = shift p := by
  cases p <;> decide

private theorem limitAmount (p : Preset) : (BitVec.ofNat 6 (64 - shift p)).toNat = 64 - shift p := by
  cases p <;> decide

private theorem zeroReg (s : CPU) : s.reg 0 = 0 := rfl

private theorem wide (p : Preset) (off : Nat) (h : off ∈ [0, 4, 8, 12, 16, 20, 24, 28]) :
    isRVC (half p off) = false := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases p <;> decide

private theorem front (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) :
    ∃ c : Cursor a.preset e.canRead e.base 12,
      Prefix e c ([0, 4, 8].map (atOffset e a)) ∧
      c.s.reg 12 = high m a ∧ c.s.reg 13 = addr (u64At m a.epoch) <<< shift a.preset ∧
      c.s.mem = e.cpu.mem := by
  have hm := ha.1
  have hv := ha.2
  let epoch := addr (u64At m a.epoch)
  have hi : e.cpu.reg 10 = addr a.epoch := hv.argRegs 0 (by simp [argsList])
  have inAlign : (addr a.epoch).toNat % 8 = 0 := by
    have hf := he.epochFits
    change _ + 8 ≤ 2 ^ 64 at hf
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
    exact he.epochAligned
  have winIn := ramOfBytes _ he.epochFits (fun q h => hm.dataRAM _ (hv.readPerm q h))
  have readIn := bytePermissions (fun j hj => hv.readPerm _ (wordIn he.epochFits hj))
  let c0 : Cursor a.preset e.canRead e.base 0 := ⟨e.sail, e.cpu,
    hm.board ▸ hv.board, (by change StateAgrees e.canRead e.sail e.cpu; rw [← hm.view]; exact hv.view),
    hm.placed ▸ hv.placed, by rw [hv.pc, hm.entryOffset]⟩
  have p0 := initial e c0 rfl rfl
  have step0 : cpuStep c0.s load = cpuPut (cpuAdvance c0.s 4) 12 epoch := by
    change cpuPut (cpuAdvance c0.s 4) 12 (read64Mem e.cpu.mem (c0.s.reg 10 + (0#12).signExtend 64)) = _
    rw [wordAddress, show c0.s.reg 10 = addr a.epoch from hi, funext hv.memory,
      read64Mem_eq_ofNat_u64At _ _ he.epochFits]
  obtain ⟨t0⟩ := transition32 c0 load (o' := 4)
    (by decide) (by decide) (wide _ _ (by decide)) (decode0 _ _ c0.board)
    (retireLoad c0.m c0.s c0.agree c0.board (hi.symm ▸ winIn)
      (hi.symm ▸ inAlign) (hi.symm ▸ readIn))
    (by rw [step0, cpuPut_pc]; exact advanceAt c0.pc 4)
    (by rw [step0, cpuPut_mem, cpuAdvance_mem]; exact c0.placed)
  let c4 := t0.next
  have p4 := p0.advance t0 rfl (a := a)
    (by change [DataAccess.mk false (c0.s.reg 10 + (0#12).signExtend 64) 8] = _
        rw [wordAddress, hi]; rfl) (by rw [step0]; exact p0.regs.put 4 12 epoch (by decide))
  have x4 : c4.s.reg 12 = epoch := by
    rw [show c4.s = cpuStep c0.s load from t0.cpu, step0]
    exact putSelf c0.s 4 12 epoch (by decide)
  have step4 : cpuStep c4.s (scale a.preset) =
      cpuPut (cpuAdvance c4.s 4) 13 (epoch <<< shift a.preset) := by
    change cpuPut (cpuAdvance c4.s 4) 13
      (c4.s.reg 12 <<< (BitVec.ofNat 6 (shift a.preset)).toNat) = _
    rw [x4, shiftAmount]
  obtain ⟨t4⟩ := transition32 c4 (scale a.preset) (o' := 8)
    (by decide) (by decide) (wide _ _ (by decide)) (decode4 _ _ c4.board)
    (lantern_db_size.retireSll c4.m c4.s c4.agree c4.board 13 12 _)
    (by rw [step4, cpuPut_pc]; exact advanceAt c4.pc 4)
    (by rw [step4, cpuPut_mem, cpuAdvance_mem]; exact c4.placed)
  let c8 := t4.next
  have p8 := p4.advance t4 rfl (a := a) rfl
    (by rw [step4]; exact p4.regs.put 4 13 _ (by decide))
  have x8 : c8.s.reg 12 = epoch := by
    rw [show c8.s = cpuStep c4.s (scale a.preset) from t4.cpu, step4]
    exact (putOther _ _ _ _ _ (by decide)).trans x4
  have w8 : c8.s.reg 13 = epoch <<< shift a.preset := by
    rw [show c8.s = cpuStep c4.s (scale a.preset) from t4.cpu, step4]
    exact putSelf _ _ _ _ (by decide)
  have step8 : cpuStep c8.s (limit a.preset) = cpuPut (cpuAdvance c8.s 4) 12 (high m a) := by
    change cpuPut (cpuAdvance c8.s 4) 12
      (c8.s.reg 12 >>> (BitVec.ofNat 6 (64 - shift a.preset)).toNat) = _
    rw [x8, limitAmount]
    rfl
  obtain ⟨t8⟩ := transition32 c8 (limit a.preset) (o' := 12)
    (by decide) (by decide) (wide _ _ (by decide)) (decode8 _ _ c8.board)
    (lantern_db_size.retireSrl c8.m c8.s c8.agree c8.board 12 12 _)
    (by rw [step8, cpuPut_pc]; exact advanceAt c8.pc 4)
    (by rw [step8, cpuPut_mem, cpuAdvance_mem]; exact c8.placed)
  let c12 := t8.next
  have p12 := p8.advance t8 rfl (a := a) rfl
    (by rw [step8]; exact p8.regs.put 4 12 _ (by decide))
  have x12 : c12.s.reg 12 = high m a := by
    rw [show c12.s = cpuStep c8.s (limit a.preset) from t8.cpu, step8]
    exact putSelf _ _ _ _ (by decide)
  have w12 : c12.s.reg 13 = epoch <<< shift a.preset := by
    rw [show c12.s = cpuStep c8.s (limit a.preset) from t8.cpu, step8]
    exact (putOther _ _ _ _ _ (by decide)).trans w8
  refine ⟨c12, p12, x12, w12, ?_⟩
  rw [show c12.s = cpuStep c8.s (limit a.preset) from t8.cpu, step8, cpuPut_mem, cpuAdvance_mem,
      show c8.s = cpuStep c4.s (scale a.preset) from t4.cpu, step4, cpuPut_mem, cpuAdvance_mem,
      show c4.s = cpuStep c0.s load from t0.cpu, step0, cpuPut_mem, cpuAdvance_mem]

private theorem joinFits (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (c12 : Cursor a.preset e.canRead e.base 12)
    (p12 : Prefix e c12 ([0, 4, 8].map (atOffset e a)))
    (h : high m a = 0#64)
    (rt : Retired e.canRead c12.m c12.s 4 fits)
    (bran : cpuStep c12.s fits = { c12.s with pc := c12.s.pc + 8 })
    (w12 : c12.s.reg 13 = addr (u64At m a.epoch) <<< shift a.preset)
    (orig : c12.s.mem = e.cpu.mem) :
    ∃ c : Cursor a.preset e.canRead e.base 20,
      Prefix e c ((prefixOffsets m a).map (atOffset e a)) ∧
      c.s.reg 13 = outputWord m a ∧ c.s.mem = e.cpu.mem := by
  obtain ⟨t12⟩ := transition32 c12 fits (o' := 20)
    (by decide) (by decide) (wide _ _ (by decide)) (decode12 _ _ c12.board) rt
    (by rw [bran]; exact advanceAt c12.pc 8)
    (by rw [bran]; exact c12.placed)
  have pf := p12.advance t12 rfl (a := a) rfl (by rw [bran]; exact p12.regs)
  refine ⟨t12.next, ?_, ?_, ?_⟩
  · rw [prefixOffsets, ite_eq_left h]; exact pf
  · rw [t12.cpu, bran, outputWord, ite_eq_left (show high m a = (0 : Addr) from h)]
    exact w12
  · rw [t12.cpu, bran]; exact orig

private theorem maxStep (s : CPU) : cpuStep s setMax = cpuPut (cpuAdvance s 4) 13 (-1) := by
  have imm : ((-1 : BitVec 12).signExtend 64) = (-1 : Addr) := by decide
  simp only [cpuStep, setMax, addi, lantern_db_size.cpuStep, zeroReg, imm, BitVec.zero_add]
  rfl

private theorem writeSentinel (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (c16 : Cursor a.preset e.canRead e.base 16)
    (p16 : Prefix e c16 ([0, 4, 8, 12].map (atOffset e a)))
    (h : high m a ≠ 0#64)
    (orig : c16.s.mem = e.cpu.mem) :
    ∃ c : Cursor a.preset e.canRead e.base 20,
      Prefix e c ((prefixOffsets m a).map (atOffset e a)) ∧
      c.s.reg 13 = outputWord m a ∧ c.s.mem = e.cpu.mem := by
  have mx := maxStep c16.s
  obtain ⟨t16⟩ := transition32 c16 setMax (o' := 20)
    (by decide) (by decide) (wide _ _ (by decide)) (decode16 _ _ c16.board)
    (lantern_db_size.retireAddi c16.m c16.s c16.agree c16.board 13 0 (-1))
    (by rw [mx, cpuPut_pc]; exact advanceAt c16.pc 4)
    (by rw [mx, cpuPut_mem, cpuAdvance_mem]; exact c16.placed)
  have pf := p16.advance t16 rfl (a := a) rfl (by rw [mx]; exact p16.regs.put 4 13 _ (by decide))
  refine ⟨t16.next, ?_, ?_, ?_⟩
  · rw [prefixOffsets, ite_eq_right h]; exact pf
  · rw [t16.cpu, mx, outputWord, ite_eq_right (show high m a ≠ (0 : Addr) from h)]
    exact putSelf _ _ _ _ (by decide)
  · rw [t16.cpu, mx, cpuPut_mem, cpuAdvance_mem]
    exact orig

private theorem joinOverflow (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (c12 : Cursor a.preset e.canRead e.base 12)
    (p12 : Prefix e c12 ([0, 4, 8].map (atOffset e a)))
    (h : high m a ≠ 0#64)
    (rt : Retired e.canRead c12.m c12.s 4 fits)
    (bran : cpuStep c12.s fits = cpuAdvance c12.s 4)
    (orig : c12.s.mem = e.cpu.mem) :
    ∃ c : Cursor a.preset e.canRead e.base 20,
      Prefix e c ((prefixOffsets m a).map (atOffset e a)) ∧
      c.s.reg 13 = outputWord m a ∧ c.s.mem = e.cpu.mem := by
  obtain ⟨t12⟩ := transition32 c12 fits (o' := 16)
    (by decide) (by decide) (wide _ _ (by decide)) (decode12 _ _ c12.board) rt
    (by rw [bran]; exact advanceAt c12.pc 4)
    (by rw [bran, cpuAdvance_mem]; exact c12.placed)
  let c16 := t12.next
  have p16 := p12.advance t12 rfl (a := a) rfl (by rw [bran]; exact p12.regs)
  have orig16 : c16.s.mem = e.cpu.mem := by
    rw [show c16.s = cpuStep c12.s fits from t12.cpu, bran, cpuAdvance_mem]
    exact orig
  exact writeSentinel e m a c16 p16 h orig16

private theorem joinBranch (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (c12 : Cursor a.preset e.canRead e.base 12)
    (p12 : Prefix e c12 ([0, 4, 8].map (atOffset e a)))
    (x12 : c12.s.reg 12 = high m a)
    (w12 : c12.s.reg 13 = addr (u64At m a.epoch) <<< shift a.preset)
    (orig : c12.s.mem = e.cpu.mem) :
    ∃ c : Cursor a.preset e.canRead e.base 20,
      Prefix e c ((prefixOffsets m a).map (atOffset e a)) ∧
      c.s.reg 13 = outputWord m a ∧ c.s.mem = e.cpu.mem := by
  have even12 : c12.s.pc.toNat % 2 = 0 := by
    have h := c12.placed.aligned
    rw [c12.pc, pcNat c12.placed (by decide : 12 < 32)]
    omega
  have rt : Retired e.canRead c12.m c12.s 4 fits :=
    lantern_db_size.retireBeq c12.m c12.s c12.agree c12.board 12 0 8 (by decide) even12
  have branch : cpuStep c12.s fits =
      if high m a = (0 : Addr) then { c12.s with pc := c12.s.pc + 8 } else cpuAdvance c12.s 4 := by
    simp only [fits, br, cpuStep, lantern_db_size.cpuStep, decide_eq_true_eq, x12, zeroReg]
    rfl
  by_cases h : high m a = 0#64
  · exact joinFits e m a c12 p12 h rt
      (branch.trans (ite_eq_left (show high m a = (0 : Addr) from h))) w12 orig
  · exact joinOverflow e m a c12 p12 h rt
      (branch.trans (ite_eq_right (show high m a ≠ (0 : Addr) from h))) orig

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have hm := ha.1
  have hv := ha.2
  have ho : e.cpu.reg 11 = addr a.out := hv.argRegs 1 (by simp [argsList])
  have outAlign : (addr a.out).toNat % 8 = 0 := by
    have hf := he.outFits
    change _ + 8 ≤ 2 ^ 64 at hf
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
    exact he.outAligned
  have winOut := ramOfBytes _ he.outFits (fun q h => hm.dataRAM _ (hv.writePerm q h).1)
  obtain ⟨c12, p12, x12, w12, orig12⟩ := front e m a ha he
  obtain ⟨c20, p20, word, orig⟩ := joinBranch e m a c12 p12 x12 w12 orig12
  have ptr : c20.s.reg 11 = addr a.out := p20.regs.output.trans ho
  let data := store64Mem e.cpu.mem (addr a.out) (outputWord m a)
  have frame (q) (hq : ¬writable m a q) : data q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have step20 : cpuStep c20.s store = { cpuAdvance c20.s 4 with mem := data } := by
    change { cpuAdvance c20.s 4 with
      mem := store64Mem c20.s.mem (c20.s.reg 11 + (0#12).signExtend 64) (c20.s.reg 13) } = _
    rw [wordAddress, ptr, word, orig]
  obtain ⟨t20⟩ := transition32 c20 store (o' := 24)
    (by decide) (by decide) (wide _ _ (by decide)) (decode20 _ _ c20.board)
    (retireStore c20.m c20.s c20.agree c20.board (ptr.symm ▸ winOut) (ptr.symm ▸ outAlign))
    (by rw [step20]; exact advanceAt c20.pc 4)
    (by rw [step20]; exact keepCode e m a ha c20.placed (by rw [orig]; exact frame))
  let c24 := t20.next
  have p24 := p20.advance t20 rfl (a := a)
    (by change [DataAccess.mk true (c20.s.reg 11 + (0#12).signExtend 64) 8] = _
        rw [wordAddress, ptr]; rfl) (by rw [step20]; exact p20.regs)
  have step24 : cpuStep c24.s setOK = cpuPut (cpuAdvance c24.s 4) 10 0 := rfl
  obtain ⟨t24⟩ := transition32 c24 setOK (o' := 28)
    (by decide) (by decide) (wide _ _ (by decide)) (decode24 _ _ c24.board)
    (lantern_db_size.retireAddi c24.m c24.s c24.agree c24.board 10 0 0)
    (by rw [step24, cpuPut_pc]; exact advanceAt c24.pc 4)
    (by rw [step24, cpuPut_mem, cpuAdvance_mem]; exact c24.placed)
  let c28 := t24.next
  have p28 := p24.advance t24 rfl (a := a) rfl (by rw [step24]; exact p24.regs.put 4 10 _ (by decide))
  have status : c28.s.reg 10 = 0 := by
    rw [show c28.s = cpuStep c24.s setOK from t24.cpu, step24]
    exact putSelf _ _ _ _ (by decide)
  have mem : c28.s.mem = data := by
    rw [show c28.s = cpuStep c24.s setOK from t24.cpu, step24, cpuPut_mem, cpuAdvance_mem,
      show c24.s = cpuStep c20.s store from t20.cpu, step20]
  refine complete e m a ha c28 _ p28 rfl ?_ status ?_ ?_
  · simp only [events, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rfl
  · exact ⟨(outputWord_correct m a) ▸ (outputWord m a).isLt,
      (by rw [mem]; exact (u64At_store64Mem _ _ _ he.outFits).trans (outputWord_correct m a))⟩
  · intro q hq
    rw [mem]
    exact (frame q hq).trans (hv.memory q)

end Lantern.Proofs.RISCV64.lantern_finalized_slot
