import LanternProofs.RISCV64.lantern_db_layout.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_db_layout

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbLayout Lantern.Proofs.DbLayout
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

open lantern_db_size (Retired retireAddi retireLoad retireMultiply retireStatus retireReturn evenMask mul_stride)

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false


def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.cpu.reg 2,
    match off with
    | 0 => [⟨false, addr a.room, 8⟩]
    | 8 => [⟨true, addr a.layout, 8⟩]
    | 12 => [⟨true, addr (a.layout + 8), 8⟩]
    | 28 => [⟨true, addr (a.layout + 16), 8⟩]
    | 32 => [⟨false, addr (a.room + 8), 8⟩]
    | 36 => [⟨true, addr (a.layout + 24), 8⟩]
    | _ => [], none⟩

def events (e : Env) (a : Args) : List Event :=
  path.map fun row => atOffset e a row.1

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
    (he : o % 2 = 0) (hr : o + 2 ≤ 44) (hw : o + 4 ≤ 44 ∨ o % 4 = 2)
    (wide : isRVC (half o) = true) (hd : Dec16 cur.m o i) (rt : Retired canRead cur.m cur.s 2 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed canRead b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step16 cur.agree cur.board cur.placed o he hr cur.pc hw i wide hd hret, hsys⟩⟩

theorem transition32 {b : Addr} {o o' : Nat} (cur : Cursor canRead b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 4 ≤ 44) (wide : isRVC (half o) = false)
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

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  status : final.cpu.reg 10 = 0
  written : Writes m final.cpu.mem a (parts (roomSlots m a) (roomRoots m a))

private theorem preservedAvoids :
    ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
      let x := BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val]
      x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 28 ∧ x ≠ 10 := by decide

private theorem complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {o : Nat} (c : Cursor e.canRead e.base o) (es : List Event) (p : Prefix e c es)
    (hret : o = 42) (htrace : events e a = es ++ [atOffset e a o])
    (hs : c.s.reg 10 = 0)
    (hw : Writes m c.s.mem a (parts (roomSlots m a) (roomRoots m a))) :
    Nonempty (Replay e m a) := by
  subst o
  have hwide : isRVC (half 42) = true := by decide
  have hdec : Dec16 c.m 42 returnInst := decode42 _ c.board
  have hal : (c.s.reg 1).toNat % 2 = 0 := p.regs.ra.symm ▸ ha.2.1.raEven
  obtain ⟨mf, hr, _, ag, hsys⟩ := retireReturn c.m c.s c.agree c.board hal
  have hstep := step16 c.agree c.board c.placed 42 (by decide) (by decide) c.pc (by decide)
    returnInst hwide hdec hr
  let final : Final := ⟨mf, cpuStep c.s returnInst⟩
  have hev : (⟨c.s.pc, c.s.reg 2, accesses c.s returnInst, none⟩ : Event) = atOffset e a 42 := by
    rw [c.pc, p.regs.sp]
    rfl
  refine ⟨⟨final, ?_, ?_, hs, hw⟩⟩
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

private def wordStore (mem : Lantern.Reference.Memory) (a : Args) (off value : Nat) :=
  store64Mem mem (addr (a.layout + off)) (addr value)

private theorem wordFrame {m : Lantern.Reference.Memory} {a : Args} (he : entry m a)
    (mem : Lantern.Reference.Memory) {off n : Nat} (ho : off + 8 ≤ layoutBytes) :
    ∀ p, ¬writable m a p → wordStore mem a off n p = mem p := by
  intro p hp
  apply store64Mem_outside _ _ _ (shortWordFits (layoutFits he) ho)
  unfold writable Within at hp
  unfold Within
  omega

private theorem wordWritten {m : Lantern.Reference.Memory} {a : Args} (he : entry m a)
    (mem : Lantern.Reference.Memory) {off n : Nat} (ho : off + 8 ≤ layoutBytes) (hn : n < 2 ^ 64) :
    WordWrite mem (wordStore mem a off n) (a.layout + off) n := by
  have hf := shortWordFits (layoutFits he) ho
  refine ⟨fun p hp => store64Mem_outside _ _ _ hf _ hp, hn, ?_⟩
  rw [wordStore, u64At_store64Mem _ _ _ hf, addr_exact hn]

private theorem keepCode (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) {mem mem' : Lantern.Reference.Memory}
    (hs : Placed e.canRead e.base mem)
    (h : ∀ p, ¬writable m a p → mem' p = mem p) : Placed e.canRead e.base mem' := by
  refine ⟨hs.window, hs.aligned, ?_, hs.mapped⟩
  intro j hj
  have hi : image e (e.base + addr j) := by
    unfold image Within
    rw [pcNat hs hj, ha.1.size]
    omega
  exact (h _ (fun hw => ha.2.1.dataApart _ hw hi)).trans (hs.loaded j hj)

private theorem roomRead (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) {off : Nat} (ho : off + 8 ≤ 16) :
    RAMWindow (addr (a.room + off)) 8 ∧ canReadSpan e.canRead (addr (a.room + off)) 8 = true := by
  have hf := shortWordFits he.2.1 ho
  have hroom (q : Addr) (hq : Within (a.room + off) 8 q) : readable m a q := by
    unfold readable Within at *
    omega
  refine ⟨ramOfBytes _ hf (fun q h => ha.1.dataRAM _ (ha.2.1.readPerm _ (hroom _ h))), ?_⟩
  apply bytePermissions
  exact fun j hj => ha.2.1.readPerm _ (roomByte he (by omega : off + j < 16))

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) : Nonempty (Replay e m a) := by
  have hm := ha.1
  have hv := ha.2.1
  let slots := roomSlots m a
  let roots := roomRoots m a
  let val := parts slots roots
  have hi : e.cpu.reg 10 = addr a.room := hv.argRegs 0 (by simp [argsList])
  have ho : e.cpu.reg 11 = addr a.layout := hv.argRegs 1 (by simp [argsList])
  have hfRoom := he.2.1
  have halRoom (off : Nat) (ho : off + 8 ≤ 16) (hd : off % 8 = 0) :
      (addr (a.room + off)).toNat % 8 = 0 := by
    rw [addr_exact (by unfold Fits at hfRoom; omega)]
    have := he.1
    omega
  have halOut (off : Nat) (h : off + 8 ≤ layoutBytes) (hd : off % 8 = 0) :
      (addr (a.layout + off)).toNat % 8 = 0 := by
    have hf := layoutFits he
    unfold Fits at hf
    rw [addr_exact (by omega)]
    have hdb := he.2.2.1
    change (a.db + 24 + off) % 8 = 0
    omega
  have winOut (off : Nat) (h : off + 8 ≤ layoutBytes) : RAMWindow (addr (a.layout + off)) 8 := by
    unfold Args.layout
    rw [Nat.add_assoc, ← offsetAddr]
    apply ha.2.2.1.offset
    have hx := extent_ge he
    change off + 8 ≤ 32 at h
    change 24 + off + 8 ≤ a.extent
    omega
  obtain ⟨winS, readS⟩ := roomRead e m a ha he (off := 0) (by decide)
  obtain ⟨winR, readR⟩ := roomRead e m a ha he (off := 8) (by decide)
  let m1 := wordStore e.cpu.mem a 0 val.slotsOffset
  let m2 := wordStore m1 a 8 val.slotsCount
  let m3 := wordStore m2 a 16 val.rootsOffset
  let m4 := wordStore m3 a 24 val.rootsCount
  have f1 := wordFrame he e.cpu.mem (off := 0) (n := val.slotsOffset) (by decide)
  have f2 := wordFrame he m1 (off := 8) (n := val.slotsCount) (by decide)
  have f3 := wordFrame he m2 (off := 16) (n := val.rootsOffset) (by decide)
  have f4 := wordFrame he m3 (off := 24) (n := val.rootsCount) (by decide)
  have valS : read64Mem e.cpu.mem (addr (a.room + 0)) = addr slots := by
    have hf : Fits a.room 8 := by unfold Fits at hfRoom ⊢; omega
    rw [Nat.add_zero, funext hv.memory, read64Mem_eq_ofNat_u64At _ _ hf]
    rfl
  have valR : read64Mem m3 (addr (a.room + 8)) = addr roots := by
    have hf := shortWordFits he.2.1 (k := 8) (by decide : 8 + 8 ≤ 16)
    rw [read64Mem_eq_ofNat_u64At _ _ hf]
    congr 1
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    have hr := roomByte he (off := 8) (i := j) (by omega)
    rw [offsetAddr] at hr
    have hw := roomOutsideLayout he hr
    exact (f3 _ hw).trans ((f2 _ hw).trans ((f1 _ hw).trans (hv.memory _)))
  let c0 : Cursor e.canRead e.base 0 := ⟨e.sail, e.cpu,
    hm.board ▸ hv.board, (by change StateAgrees e.canRead e.sail e.cpu; rw [← hm.view]; exact hv.view),
    hm.placed ▸ hv.placed, by rw [hv.pc, hm.entryOffset]⟩
  have p0 := initial e c0 rfl rfl
  have in0 : c0.s.reg 10 = addr a.room := hi
  have mem0 : c0.s.mem = e.cpu.mem := rfl
  have at0 : c0.s.reg 10 + (0#12).signExtend 64 = addr (a.room + 0) := by
    change c0.s.reg 10 + addr 0 = _
    rw [in0, offsetAddr]
  have step0 : cpuStep c0.s (loadRoom 0) = cpuPut (cpuAdvance c0.s 4) 5 (addr slots) := by
    change cpuPut (cpuAdvance c0.s 4) 5 (read64Mem c0.s.mem (c0.s.reg 10 + (0#12).signExtend 64)) = _
    rw [at0, mem0, valS]
  obtain ⟨t0⟩ := transition32 c0 (loadRoom 0) (o' := 4)
    (by decide) (by decide) (by decide) (decode0 _ c0.board)
    (retireLoad c0.m c0.s c0.agree c0.board 0 (at0.symm ▸ winS)
      (at0.symm ▸ halRoom 0 (by decide) (by decide)) (at0.symm ▸ readS))
    (by rw [step0, cpuPut_pc]; exact advanceAt c0.pc 4)
    (by rw [step0, cpuPut_mem, cpuAdvance_mem]; exact c0.placed)
  let c4 := t0.next
  have p4 := p0.advance (a := a) t0 rfl (by change [DataAccess.mk false (c0.s.reg 10 + (0#12).signExtend 64) 8] = _; rw [at0, Nat.add_zero]; rfl)
    (by rw [step0]; exact p0.regs.put 4 _ _ (by decide))
  have mem4 : c4.s.mem = e.cpu.mem := by
    rw [t0.cpu, step0, cpuPut_mem, cpuAdvance_mem]
  have in4 : c4.s.reg 10 = addr a.room := by
    rw [t0.cpu, step0]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5)).trans in0
  have r4_5 : c4.s.reg 5 = addr slots := by
    rw [t0.cpu, step0]
    exact putSelf _ _ _ _ (by decide)
  have step4 : cpuStep c4.s (addi 6 0 64) = cpuPut (cpuAdvance c4.s 4) 6 64#64 := by
    change cpuPut (cpuAdvance c4.s 4) 6 (0#64 + 64#64) = _
    rw [BitVec.zero_add]
  obtain ⟨t4⟩ := transition32 c4 (addi 6 0 64) (o' := 8)
    (by decide) (by decide) (by decide) (decode4 _ c4.board)
    (retireAddi c4.m c4.s c4.agree c4.board 6 0 64)
    (by rw [step4, cpuPut_pc]; exact advanceAt c4.pc 4)
    (by rw [step4, cpuPut_mem, cpuAdvance_mem]; exact c4.placed)
  let c8 := t4.next
  have p8 := p4.advance (a := a) t4 rfl rfl
    (by rw [step4]; exact p4.regs.put 4 _ _ (by decide))
  have mem8 : c8.s.mem = e.cpu.mem := by
    rw [t4.cpu, step4, cpuPut_mem, cpuAdvance_mem]
    exact mem4
  have in8 : c8.s.reg 10 = addr a.room := by
    rw [t4.cpu, step4]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 6)).trans in4
  have r8_5 : c8.s.reg 5 = addr slots := by
    rw [t4.cpu, step4]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans r4_5
  have r8_6 : c8.s.reg 6 = 64 := by
    rw [t4.cpu, step4]
    exact putSelf _ _ _ _ (by decide)
  have at8 : c8.s.reg 11 + (0#12).signExtend 64 = addr (a.layout + 0) := by
    change c8.s.reg 11 + addr 0 = _
    rw [p8.regs.output, ho, offsetAddr]
  have step8 : cpuStep c8.s (storeWord 6 0) = { cpuAdvance c8.s 4 with mem := m1 } := by
    change { cpuAdvance c8.s 4 with mem := store64Mem c8.s.mem (c8.s.reg 11 + (0#12).signExtend 64) (c8.s.reg 6) } = _
    rw [at8, mem8, r8_6]
    rfl
  obtain ⟨t8⟩ := transition32 c8 (storeWord 6 0) (o' := 12)
    (by decide) (by decide) (by decide) (decode8 _ c8.board)
    (retireStore c8.m c8.s c8.agree c8.board 6 0
      (at8.symm ▸ winOut 0 (by decide)) (at8.symm ▸ halOut 0 (by decide) (by decide)))
    (by rw [step8]; exact advanceAt c8.pc 4)
    (by rw [step8]; exact keepCode e m a ha (mem8 ▸ c8.placed) f1)
  let c12 := t8.next
  have p12 := p8.advance (a := a) t8 rfl (by change [DataAccess.mk true (c8.s.reg 11 + (0#12).signExtend 64) 8] = _; rw [at8]; rfl)
    (by rw [step8]; exact p8.regs)
  have mem12 : c12.s.mem = m1 := by rw [t8.cpu, step8]
  have in12 : c12.s.reg 10 = addr a.room := by
    rw [t8.cpu, step8]
    exact in8
  have r12_5 : c12.s.reg 5 = addr slots := by
    rw [t8.cpu, step8]
    exact r8_5
  have at12 : c12.s.reg 11 + (8#12).signExtend 64 = addr (a.layout + 8) := by
    change c12.s.reg 11 + addr 8 = _
    rw [p12.regs.output, ho, offsetAddr]
  have step12 : cpuStep c12.s (storeWord 5 8) = { cpuAdvance c12.s 4 with mem := m2 } := by
    change { cpuAdvance c12.s 4 with mem := store64Mem c12.s.mem (c12.s.reg 11 + (8#12).signExtend 64) (c12.s.reg 5) } = _
    rw [at12, mem12, r12_5]
    rfl
  obtain ⟨t12⟩ := transition32 c12 (storeWord 5 8) (o' := 16)
    (by decide) (by decide) (by decide) (decode12 _ c12.board)
    (retireStore c12.m c12.s c12.agree c12.board 5 8
      (at12.symm ▸ winOut 8 (by decide)) (at12.symm ▸ halOut 8 (by decide) (by decide)))
    (by rw [step12]; exact advanceAt c12.pc 4)
    (by rw [step12]; exact keepCode e m a ha (mem12 ▸ c12.placed) f2)
  let c16 := t12.next
  have p16 := p12.advance (a := a) t12 rfl (by change [DataAccess.mk true (c12.s.reg 11 + (8#12).signExtend 64) 8] = _; rw [at12]; rfl)
    (by rw [step12]; exact p12.regs)
  have mem16 : c16.s.mem = m2 := by rw [t12.cpu, step12]
  have in16 : c16.s.reg 10 = addr a.room := by
    rw [t12.cpu, step12]
    exact in12
  have r16_5 : c16.s.reg 5 = addr slots := by
    rw [t12.cpu, step12]
    exact r12_5
  have step16 : cpuStep c16.s (addi 6 0 104) = cpuPut (cpuAdvance c16.s 4) 6 104#64 := by
    change cpuPut (cpuAdvance c16.s 4) 6 (0#64 + 104#64) = _
    rw [BitVec.zero_add]
  obtain ⟨t16⟩ := transition32 c16 (addi 6 0 104) (o' := 20)
    (by decide) (by decide) (by decide) (decode16 _ c16.board)
    (retireAddi c16.m c16.s c16.agree c16.board 6 0 104)
    (by rw [step16, cpuPut_pc]; exact advanceAt c16.pc 4)
    (by rw [step16, cpuPut_mem, cpuAdvance_mem]; exact c16.placed)
  let c20 := t16.next
  have p20 := p16.advance (a := a) t16 rfl rfl
    (by rw [step16]; exact p16.regs.put 4 _ _ (by decide))
  have mem20 : c20.s.mem = m2 := by
    rw [t16.cpu, step16, cpuPut_mem, cpuAdvance_mem]
    exact mem16
  have in20 : c20.s.reg 10 = addr a.room := by
    rw [t16.cpu, step16]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 6)).trans in16
  have r20_5 : c20.s.reg 5 = addr slots := by
    rw [t16.cpu, step16]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans r16_5
  have r20_6 : c20.s.reg 6 = 104#64 := by
    rw [t16.cpu, step16]
    exact putSelf _ _ _ _ (by decide)
  have step20 : cpuStep c20.s (multiply 5 mulOp) = cpuPut (cpuAdvance c20.s 4) 5 (addr slots * 104#64) := by
    change cpuPut (cpuAdvance c20.s 4) 5 (mult_to_bits_half .Signed .Signed (c20.s.reg 5) (c20.s.reg 6) .Low) = _
    rw [r20_5, r20_6, mul_stride]
    apply congrArg (cpuPut (cpuAdvance c20.s 4) 5)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_mul]
  obtain ⟨t20⟩ := transition32 c20 (multiply 5 mulOp) (o' := 24)
    (by decide) (by decide) (by decide) (decode20 _ c20.board)
    (retireMultiply c20.m c20.s c20.agree c20.board 5 mulOp)
    (by rw [step20, cpuPut_pc]; exact advanceAt c20.pc 4)
    (by rw [step20, cpuPut_mem, cpuAdvance_mem]; exact c20.placed)
  let c24 := t20.next
  have p24 := p20.advance (a := a) t20 rfl rfl
    (by rw [step20]; exact p20.regs.put 4 _ _ (by decide))
  have mem24 : c24.s.mem = m2 := by
    rw [t20.cpu, step20, cpuPut_mem, cpuAdvance_mem]
    exact mem20
  have in24 : c24.s.reg 10 = addr a.room := by
    rw [t20.cpu, step20]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5)).trans in20
  have r24_5 : c24.s.reg 5 = addr slots * 104#64 := by
    rw [t20.cpu, step20]
    exact putSelf _ _ _ _ (by decide)
  have step24 : cpuStep c24.s (addi 5 5 64) = cpuPut (cpuAdvance c24.s 4) 5 (addr val.rootsOffset) := by
    change cpuPut (cpuAdvance c24.s 4) 5 (c24.s.reg 5 + 64#64) = _
    rw [r24_5]
    exact congrArg (cpuPut (cpuAdvance c24.s 4) 5) (rootOffsetWord slots roots)
  obtain ⟨t24⟩ := transition32 c24 (addi 5 5 64) (o' := 28)
    (by decide) (by decide) (by decide) (decode24 _ c24.board)
    (retireAddi c24.m c24.s c24.agree c24.board 5 5 64)
    (by rw [step24, cpuPut_pc]; exact advanceAt c24.pc 4)
    (by rw [step24, cpuPut_mem, cpuAdvance_mem]; exact c24.placed)
  let c28 := t24.next
  have p28 := p24.advance (a := a) t24 rfl rfl
    (by rw [step24]; exact p24.regs.put 4 _ _ (by decide))
  have mem28 : c28.s.mem = m2 := by
    rw [t24.cpu, step24, cpuPut_mem, cpuAdvance_mem]
    exact mem24
  have in28 : c28.s.reg 10 = addr a.room := by
    rw [t24.cpu, step24]
    exact (putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5)).trans in24
  have r28_5 : c28.s.reg 5 = addr val.rootsOffset := by
    rw [t24.cpu, step24]
    exact putSelf _ _ _ _ (by decide)
  have at28 : c28.s.reg 11 + (16#12).signExtend 64 = addr (a.layout + 16) := by
    change c28.s.reg 11 + addr 16 = _
    rw [p28.regs.output, ho, offsetAddr]
  have step28 : cpuStep c28.s (storeWord 5 16) = { cpuAdvance c28.s 4 with mem := m3 } := by
    change { cpuAdvance c28.s 4 with mem := store64Mem c28.s.mem (c28.s.reg 11 + (16#12).signExtend 64) (c28.s.reg 5) } = _
    rw [at28, mem28, r28_5]
    rfl
  obtain ⟨t28⟩ := transition32 c28 (storeWord 5 16) (o' := 32)
    (by decide) (by decide) (by decide) (decode28 _ c28.board)
    (retireStore c28.m c28.s c28.agree c28.board 5 16
      (at28.symm ▸ winOut 16 (by decide)) (at28.symm ▸ halOut 16 (by decide) (by decide)))
    (by rw [step28]; exact advanceAt c28.pc 4)
    (by rw [step28]; exact keepCode e m a ha (mem28 ▸ c28.placed) f3)
  let c32 := t28.next
  have p32 := p28.advance (a := a) t28 rfl (by change [DataAccess.mk true (c28.s.reg 11 + (16#12).signExtend 64) 8] = _; rw [at28]; rfl)
    (by rw [step28]; exact p28.regs)
  have mem32 : c32.s.mem = m3 := by rw [t28.cpu, step28]
  have in32 : c32.s.reg 10 = addr a.room := by
    rw [t28.cpu, step28]
    exact in28
  have at32 : c32.s.reg 10 + (8#12).signExtend 64 = addr (a.room + 8) := by
    change c32.s.reg 10 + addr 8 = _
    rw [in32, offsetAddr]
  have step32 : cpuStep c32.s (loadRoom 8) = cpuPut (cpuAdvance c32.s 4) 5 (addr roots) := by
    change cpuPut (cpuAdvance c32.s 4) 5 (read64Mem c32.s.mem (c32.s.reg 10 + (8#12).signExtend 64)) = _
    rw [at32, mem32, valR]
  obtain ⟨t32⟩ := transition32 c32 (loadRoom 8) (o' := 36)
    (by decide) (by decide) (by decide) (decode32 _ c32.board)
    (retireLoad c32.m c32.s c32.agree c32.board 8 (at32.symm ▸ winR)
      (at32.symm ▸ halRoom 8 (by decide) (by decide)) (at32.symm ▸ readR))
    (by rw [step32, cpuPut_pc]; exact advanceAt c32.pc 4)
    (by rw [step32, cpuPut_mem, cpuAdvance_mem]; exact c32.placed)
  let c36 := t32.next
  have p36 := p32.advance (a := a) t32 rfl (by change [DataAccess.mk false (c32.s.reg 10 + (8#12).signExtend 64) 8] = _; rw [at32]; rfl)
    (by rw [step32]; exact p32.regs.put 4 _ _ (by decide))
  have mem36 : c36.s.mem = m3 := by
    rw [t32.cpu, step32, cpuPut_mem, cpuAdvance_mem]
    exact mem32
  have r36_5 : c36.s.reg 5 = addr roots := by
    rw [t32.cpu, step32]
    exact putSelf _ _ _ _ (by decide)
  have at36 : c36.s.reg 11 + (24#12).signExtend 64 = addr (a.layout + 24) := by
    change c36.s.reg 11 + addr 24 = _
    rw [p36.regs.output, ho, offsetAddr]
  have step36 : cpuStep c36.s (storeWord 5 24) = { cpuAdvance c36.s 4 with mem := m4 } := by
    change { cpuAdvance c36.s 4 with mem := store64Mem c36.s.mem (c36.s.reg 11 + (24#12).signExtend 64) (c36.s.reg 5) } = _
    rw [at36, mem36, r36_5]
    rfl
  obtain ⟨t36⟩ := transition32 c36 (storeWord 5 24) (o' := 40)
    (by decide) (by decide) (by decide) (decode36 _ c36.board)
    (retireStore c36.m c36.s c36.agree c36.board 5 24
      (at36.symm ▸ winOut 24 (by decide)) (at36.symm ▸ halOut 24 (by decide) (by decide)))
    (by rw [step36]; exact advanceAt c36.pc 4)
    (by rw [step36]; exact keepCode e m a ha (mem36 ▸ c36.placed) f4)
  let c40 := t36.next
  have p40 := p36.advance (a := a) t36 rfl (by change [DataAccess.mk true (c36.s.reg 11 + (24#12).signExtend 64) 8] = _; rw [at36]; rfl)
    (by rw [step36]; exact p36.regs)
  have mem40 : c40.s.mem = m4 := by rw [t36.cpu, step36]
  have step40 : cpuStep c40.s (cStatus 0) = cpuPut (cpuAdvance c40.s 2) 10 0 := rfl
  obtain ⟨t40⟩ := transition16 c40 (cStatus 0) (o' := 42)
    (by decide) (by decide) (by decide) (by decide) (decode40 _ c40.board)
    (retireStatus c40.m c40.s c40.agree c40.board 0 (by decide))
    (by rw [step40, cpuPut_pc]; exact advanceAt c40.pc 2)
    (by rw [step40, cpuPut_mem, cpuAdvance_mem]; exact c40.placed)
  have p42 := p40.advance (a := a) t40 rfl rfl (p40.regs.put 2 10 0 (by decide))
  have ww := wordsWritten (p := val) he
    (wordWritten he e.cpu.mem (off := 0) (by decide) (by decide : 64 < 2 ^ 64))
    (wordWritten he m1 (off := 8) (by decide) (DbSize.u64At_lt m _))
    (wordWritten he m2 (off := 16) (by decide) (rootOffset_lt he.2.2.2.2.2.2.1))
    (wordWritten he m3 (off := 24) (by decide) (DbSize.u64At_lt m _))
  apply complete e m a ha t40.next _ p42 rfl rfl
  · rw [t40.cpu]
    exact putSelf _ _ _ _ (by decide)
  · rw [t40.cpu, step40, cpuPut_mem, cpuAdvance_mem, mem40]
    exact {ww with frame := fun q hq => (ww.frame q hq).trans (hv.memory q)}

end Lantern.Proofs.RISCV64.lantern_db_layout
