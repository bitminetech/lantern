import LanternProofs.RISCV64.lantern_seen_bits_room.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_bits_room

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenBitsRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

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

private theorem preservedAvoids :
    ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
      let x := BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val]
      x ≠ 12 ∧ x ≠ 13 ∧ x ≠ 10 := by decide
def atStep (e : Env) (a : Args) (i : Nat) : Event :=
  ⟨e.base + addr i, e.cpu.reg 2, match i with
    | 0 => [⟨false, addr a.view, 8⟩]
    | 2 => [⟨false, addr (a.view + 16), 8⟩]
    | 14 => [⟨false, addr (a.view + 8), 8⟩]
    | 18 => [⟨true, addr a.out, 8⟩]
    | _ => [], none⟩

def footprint (e : Env) (a : Args) := [0,2,4,6,10,14,16,18,20,22].map (atStep e a)

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬spec.writable m a q → final.cpu.mem q = m q

private theorem loadInput {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {s : CPU} {m₀ : SailMachine}
    (ag : StateAgrees e.canRead m₀ s) (bd : ScalarBoard m₀)
    (ix : Fin 8) (imm : BitVec 12) (off : Nat) (d : Reg)
    (shape : expand (atIns ix.val) = .Make_instruction_L (.LOAD (imm, .Regidx 10, .Regidx d, false, 8)))
    (hOff : off + 8 ≤ viewBytes) (al : off % 8 = 0)
    (ptr : s.reg 10 + imm.signExtend 64 = addr (a.view + off)) (mem : s.mem = m) :
    Retired e m₀ s ix ∧ cpuStep s (atIns ix.val) = setReg s d (addr (u64At m (a.view + off))) := by
  have fit := he.viewFit
  unfold Fits viewBytes at fit
  change off + 8 ≤ 24 at hOff
  have room : Fits (a.view + off) 8 := by unfold Fits; omega
  have allowed (q) (hq : Within (a.view + off) 8 q) : e.canRead q 1 = true := by
    apply ha.2.1.readPerm
    change Within a.view 24 q
    unfold Within at *
    omega
  constructor
  · apply retireLd ix imm d ag bd shape
    · rw [ptr]; exact ramOfBytes _ room (fun q h => ha.1.readableRAM _ (allowed q h))
    · rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.view + off < 2^64)]
      have := he.viewAligned
      omega
    · rw [ptr]
      exact lantern_app_store_slot.bytePermissions (fun j hj => allowed _ (wordIn room hj))
  · simp only [cpuStep, shape, ptr, mem, read64Mem_eq_ofNat_u64At m _ room]

private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬spec.writable m a p → mem p = e.cpu.mem p) : Placed e.canRead e.base mem := by
  refine ⟨hs.window, hs.aligned, ?_, hs.mapped⟩
  intro j hj
  have hi : image e (e.base + addr j) := by
    have hw := hs.window.noWrap
    unfold image Within
    rw [ha.1.size, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    omega
  exact (h _ (fun hw => ha.2.1.dataApart _ hw hi)).trans (hs.loaded j hj)

private theorem retireOne {e : Env} {m : SailMachine} {s t : CPU} (i : Fin 8)
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) (hp : Placed e.canRead e.base s.mem)
    (pc : s.pc = pcAt e i.val) (rt : Retired e m s i) (ht : cpuStep s (atIns i.val) = t) :
    ∃ n, stepScalar.run m = .ok (some (atIns i.val)) n ∧ ScalarBoard n ∧
      StateAgrees e.canRead n t ∧ SystemRegistersAgree m n := by
  obtain ⟨n, hr, bd, ag, sys⟩ := rt
  rw [ht] at ag
  exact ⟨n, stepAt ha hb hp pc hr, bd, ag, sys⟩

private theorem toNext {e : Env} {m n : SailMachine} {s t : CPU} {i : instruction}
    (step : stepScalar.run m = .ok (some i) n) (ag : StateAgrees e.canRead n t)
    (ht : cpuStep s i = t) (nr : isRetIns i = false) {ev : Event}
    (obs : (⟨s.pc, s.reg 2, accesses s i, none⟩ : Event) = ev)
    {mf sf es} (rest : SailWalk e.canRead n t mf sf es) :
    SailWalk e.canRead m s mf sf (ev :: es) := by
  rw [← obs]
  exact .step nr step ht.symm ag rest

private theorem afterStore {e : Env} {s : CPU} (h : Preserved e s) (data : Lantern.Reference.Memory) :
    Preserved e { cpuAdvance s 2 with mem := data } := fun r => h r

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have mem0 : e.cpu.mem = m := funext h.memory
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.view := h.argRegs 0 (by simp [argsList])
  have output : s0.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])
  let k := addr (bitsAt m a.view)
  let b := addr (blocksAt m a.view)
  let n := addr (countAt m a.view)
  let v := ((b - k) / 320) - n
  let post := store64Mem e.cpu.mem (addr a.out) v
  let s1 := setReg s0 12 k
  let s2 := setReg s1 13 b
  let s3 := setReg s2 13 (b - k)
  let sd := cpuPut (cpuAdvance s3 4) 12 320
  let s4 := cpuPut (cpuAdvance sd 4) 13 ((b - k) / 320)
  let s5 := setReg s4 12 n
  let s6 := setReg s5 13 v
  let s7 := { cpuAdvance s6 2 with mem := post }
  let s8 := setReg s7 10 0
  have frame (q) (hq : ¬spec.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have save0 : Preserved e s0 := fun _ _ _ _ => rfl
  have save1 : Preserved e s1 := save0.put 2 12 k (by decide)
  have save2 : Preserved e s2 := save1.put 2 13 b (by decide)
  have save3 : Preserved e s3 := save2.put 2 13 (b - k) (by decide)
  have savedD : Preserved e sd := save3.put 4 12 320 (by decide)
  have save4 : Preserved e s4 := savedD.put 4 13 ((b - k) / 320) (by decide)
  have save5 : Preserved e s5 := save4.put 2 12 n (by decide)
  have save6 : Preserved e s6 := save5.put 2 13 v (by decide)
  have save7 : Preserved e s7 := afterStore save6 post
  have save8 : Preserved e s8 := save7.put 2 10 0 (by decide)
  have ptr0 : s0.reg 10 + (0#12).signExtend 64 = addr (a.view + 0) := by
    rw [input]; exact BitVec.add_zero _
  have ptr1 : s1.reg 10 + (16#12).signExtend 64 = addr (a.view + 16) := by
    rw [show s1.reg 10 = s0.reg 10 from putOther s0 2 12 10 k (by decide), input]
    simp only [addr, BitVec.ofNat_add]; rfl
  have ptr4 : s4.reg 10 + (8#12).signExtend 64 = addr (a.view + 8) := by
    simp (config := { decide := true }) only [s4, sd, s3, s2, s1, setReg, putOther, input, BitVec.ofNat_add]
    rfl
  have out6 : s6.reg 11 = addr a.out := save6.output.trans output
  have ptr6 : s6.reg 11 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans out6
  obtain ⟨rt0, h0⟩ := loadInput ha he ag0 bd0 ⟨0, by decide⟩ 0 0 12
    rfl (by decide) (by decide) ptr0 mem0
  have cpu0 : cpuStep s0 (atIns 0) = s1 := h0
  obtain ⟨m1, step0, bd1, ag1, sys0⟩ := retireOne (e := e) ⟨0, by decide⟩ ag0 bd0 code pc0 rt0 cpu0
  have pc1 : s1.pc = pcAt e 1 := advanceAt (s := s0) (i := 0) pc0 2
  obtain ⟨rt1, h1⟩ := loadInput ha he ag1 bd1 ⟨1, by decide⟩ 16 16 13
    rfl (by decide) (by decide) ptr1 mem0
  have cpu1 : cpuStep s1 (atIns 1) = s2 := h1
  obtain ⟨m2, step1, bd2, ag2, sys1⟩ := retireOne (e := e) ⟨1, by decide⟩ ag1 bd1 code pc1 rt1 cpu1
  have pc2 : s2.pc = pcAt e 2 := advanceAt (s := s1) (i := 2) pc1 2
  have rt2 := retireSub (e := e) ⟨2, by decide⟩ ag2 bd2 rfl
  have cpu2 : cpuStep s2 (atIns 2) = s3 := by
    change setReg s2 13 (s2.reg 13 - s2.reg 12) = _
    simp (config := { decide := true }) only [s3, s2, s1, setReg, putSelf, putOther]
  obtain ⟨m3, step2, bd3, ag3, sys2⟩ := retireOne (e := e) ⟨2, by decide⟩ ag2 bd2 code pc2 rt2 cpu2
  have pc3 : s3.pc = e.base + addr 6 := advanceAt (s := s2) (i := 4) pc2 2
  obtain ⟨md, step3, bdD, agD, sys3⟩ := wideDivisor (e := e) ag3 bd3 code pc3
  change StateAgrees e.canRead md sd at agD
  have cpu3 : cpuStep s3 divisor = sd := rfl
  have pcD : sd.pc = e.base + addr 10 := advanceAt (s := s3) (i := 6) pc3 4
  have vd : sd.reg 12 = 320 := putSelf s3 4 12 320 (by decide)
  have vn : sd.reg 13 = b - k := by
    rw [show sd.reg 13 = s3.reg 13 from putOther s3 4 12 13 320 (by decide)]
    exact putSelf s2 2 13 (b - k) (by decide)
  obtain ⟨m4, stepD, bd4, ag4, sysD⟩ := wideDivide (e := e) agD bdD code pcD vd
  rw [vn, vd] at ag4
  change StateAgrees e.canRead m4 s4 at ag4
  have cpuD : cpuStep sd divInst = s4 := by
    change cpuPut (cpuAdvance sd 4) 13 (sd.reg 13 / sd.reg 12) = _
    rw [vn, vd]
  have pc4 : s4.pc = pcAt e 3 := advanceAt (s := sd) (i := 10) pcD 4
  obtain ⟨rt4, h4⟩ := loadInput ha he ag4 bd4 ⟨3, by decide⟩ 8 8 12
    rfl (by decide) (by decide) ptr4 mem0
  have cpu4 : cpuStep s4 (atIns 3) = s5 := h4
  obtain ⟨m5, step4, bd5, ag5, sys4⟩ := retireOne (e := e) ⟨3, by decide⟩ ag4 bd4 code pc4 rt4 cpu4
  have pc5 : s5.pc = pcAt e 4 := advanceAt (s := s4) (i := 14) pc4 2
  have rt5 := retireSub (e := e) ⟨4, by decide⟩ ag5 bd5 rfl
  have cpu5 : cpuStep s5 (atIns 4) = s6 := by
    change setReg s5 13 (s5.reg 13 - s5.reg 12) = _
    simp (config := { decide := true }) only [s6, s5, s4, setReg, putSelf, putOther, v]
  obtain ⟨m6, step5, bd6, ag6, sys5⟩ := retireOne (e := e) ⟨4, by decide⟩ ag5 bd5 code pc5 rt5 cpu5
  have pc6 : s6.pc = pcAt e 5 := advanceAt (s := s5) (i := 16) pc5 2
  have rt6 := retireStore (e := e) ag6 bd6 (by rw [out6]; exact ha.2.2.2.1)
    (by
      have hf := he.outFits
      unfold Fits at hf
      rw [out6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
      exact he.outAligned)
  have cpu6 : cpuStep s6 (atIns 5) = s7 := by
    change { cpuAdvance s6 2 with mem := store64Mem s6.mem (s6.reg 11 + (0#12).signExtend 64) (s6.reg 13) } = _
    rw [ptr6, show s6.reg 13 = v from putSelf s5 2 13 v (by decide)]
    rfl
  obtain ⟨m7, step6, bd7, ag7, sys6⟩ := retireOne (e := e) ⟨5, by decide⟩ ag6 bd6 code pc6 rt6 cpu6
  have pc7 : s7.pc = pcAt e 6 := advanceAt (s := s6) (i := 18) pc6 2
  have rt7 := retireZero (e := e) ag7 bd7
  have cpu7 : cpuStep s7 (atIns 6) = s8 := by
    rfl
  obtain ⟨m8, step7, bd8, ag8, sys7⟩ := retireOne (e := e) ⟨6, by decide⟩ ag7 bd7 updated pc7 rt7 cpu7
  have pc8 : s8.pc = pcAt e 7 := advanceAt (s := s7) (i := 20) pc7 2
  obtain ⟨mf, rt8, _, ag9, sys8⟩ := retireRet (e := e) ag8 bd8 (by rw [save8.ra]; exact h.raEven)
  have step8 := stepAt (i := ⟨7, by decide⟩) ag8 bd8 updated pc8 rt8
  let final : Final := ⟨mf, cpuStep s8 retInst⟩
  have obs0 : (⟨s0.pc, s0.reg 2, accesses s0 (atIns 0), none⟩ : Event) = atStep e a 0 := by
    rw [pc0, save0.sp]
    exact Event.mk.injEq .. |>.mpr ⟨rfl, rfl, congrArg (fun p => [DataAccess.mk false p 8]) ptr0, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (atIns 1), none⟩ : Event) = atStep e a 2 := by
    rw [pc1, save1.sp]
    exact Event.mk.injEq .. |>.mpr ⟨rfl, rfl, congrArg (fun p => [DataAccess.mk false p 8]) ptr1, rfl⟩
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 (atIns 2), none⟩ : Event) = atStep e a 4 := by
    rw [pc2, save2.sp]
    rfl
  have obs3 : (⟨s3.pc, s3.reg 2, accesses s3 divisor, none⟩ : Event) = atStep e a 6 := by
    rw [pc3, save3.sp]
    rfl
  have obsD : (⟨sd.pc, sd.reg 2, accesses sd divInst, none⟩ : Event) = atStep e a 10 := by
    rw [pcD, savedD.sp]
    rfl
  have obs4 : (⟨s4.pc, s4.reg 2, accesses s4 (atIns 3), none⟩ : Event) = atStep e a 14 := by
    rw [pc4, save4.sp]
    exact Event.mk.injEq .. |>.mpr ⟨rfl, rfl, congrArg (fun p => [DataAccess.mk false p 8]) ptr4, rfl⟩
  have obs5 : (⟨s5.pc, s5.reg 2, accesses s5 (atIns 4), none⟩ : Event) = atStep e a 16 := by
    rw [pc5, save5.sp]
    rfl
  have obs6 : (⟨s6.pc, s6.reg 2, accesses s6 (atIns 5), none⟩ : Event) = atStep e a 18 := by
    rw [pc6, save6.sp]
    exact Event.mk.injEq .. |>.mpr ⟨rfl, rfl, congrArg (fun p => [DataAccess.mk true p 8]) ptr6, rfl⟩
  have obs7 : (⟨s7.pc, s7.reg 2, accesses s7 (atIns 6), none⟩ : Event) = atStep e a 20 := by
    rw [pc7, save7.sp]
    rfl
  have obs8 : (⟨s8.pc, s8.reg 2, accesses s8 (atIns 7), none⟩ : Event) = atStep e a 22 := by
    rw [pc8, save8.sp]
    rfl
  have last : SailWalk e.canRead m8 s8 mf final.cpu [atStep e a 22] := by
    rw [← obs8]
    exact .last rfl step8 rfl ag9
  have walk := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1
    (toNext (e := e) step2 ag3 cpu2 rfl obs2
    (toNext (e := e) step3 agD cpu3 rfl obs3
    (toNext (e := e) stepD ag4 cpuD rfl obsD
    (toNext (e := e) step4 ag5 cpu4 rfl obs4
    (toNext (e := e) step5 ag6 cpu5 rfl obs5
    (toNext (e := e) step6 ag7 cpu6 rfl obs6
    (toNext (e := e) step7 ag8 cpu7 rfl obs7 last))))))))
  have hval : v.toNat = room (bitsAt m a.view) (countAt m a.view) (blocksAt m a.view) := by
    have hw (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
      Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)
    unfold v k b n
    rw [room_bv]
    · simp only [blocksAt, bitsAt, countAt, hw]
    · simpa only [blocksAt, bitsAt, countAt, hw] using he.bitsFit
  have zeroStatus : final.cpu.reg 10 = 0 := putSelf s7 2 10 0 (by decide)
  refine ⟨⟨final, walk, ⟨⟨save8.ra, ?_⟩, ?_⟩, (result_iff he).mpr ⟨?_, ?_⟩, ?_⟩⟩
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨h12,h13,h10⟩ := preservedAvoids ⟨i,hi⟩
    exact save8 _ h12 h13 h10
  · exact sys0.trans (sys1.trans (sys2.trans (sys3.trans (sysD.trans (sys4.trans (sys5.trans (sys6.trans (sys7.trans (sys8)))))))))
  · rw [zeroStatus]; rfl
  · rw [← hval]
    exact ⟨v.isLt, u64At_store64Mem _ _ _ he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)

end Lantern.Proofs.RISCV64.lantern_seen_bits_room
