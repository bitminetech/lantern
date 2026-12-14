import LanternProofs.RISCV64.lantern_seen_floors.Loop

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_floors

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def readEvent (e : Env) (i p : Nat) : Event := ⟨pcAt e i, get e.cpu 2, [⟨false, addr p, 8⟩], none⟩
def inputWords (m : Lantern.Reference.Memory) (a : Args) :=
  (addr (timeMs m a), addr (genesisMs m a), addr (durationMs m a))
def startTrace (e : Env) (a : Args) : List Event :=
  [quietEvent e 0, readEvent e 1 a.timeView, readEvent e 2 (a.timeView+8), quietEvent e 3]
def bodyTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  startTrace e a ++ if timeMs m a < genesisMs m a then []
  else [quietEvent e 4, readEvent e 5 (a.timeView + durationOffset), quietEvent e 6] ++
    if durationMs m a = 0 then [] else [quietEvent e 7, quietEvent e 8] ++
      allRounds e (inputWords m a).2.2 ⟨(inputWords m a).1 - (inputWords m a).2.1, 0, 0⟩ 64

theorem initialCore {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    Core a.preset e e.sail e.cpu :=
  ⟨ha.1.board ▸ ha.2.1.board, ha.1.view ▸ ha.2.1.view, fun _ _ => rfl, ha.1.placed ▸ ha.2.1.placed,
    fun _ => rfl, fun _ _ => rfl⟩

theorem alignedWord (base off : Nat) (hfit : Fits (base+off) 8)
    (hal : base % 8 = 0) (hoff : off % 8 = 0) : (addr (base+off)).toNat % 8 = 0 := by
  unfold Fits at hfit
  have hword : base + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hword, Nat.add_mod, hal, hoff]

theorem loadWord {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {m : SailMachine} {s : CPU} {i : Fin 37}
    (pos : At a.preset e m s i.val) (dst off : Nat) (imm : BitVec 12)
    (shown : atIns a.preset i.val = load (BitVec.ofNat 5 dst) imm)
    (encoded : imm.signExtend 64 = addr off)
    (fits : off+8 ≤ viewBytes) (hal : off % 8 = 0)
    (allowed : ∀ j < 8, readable ref a (addr (a.timeView+off) + addr j)) (dead : ¬kept (BitVec.ofNat 5 dst)) :
    ∃ n, At a.preset e n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.timeView+off)))) (i.val+1) ∧
      Fragment e m s n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.timeView+off))))
        [readEvent e i.val (a.timeView+off)] := by
  have view : get s 10 = addr a.timeView :=
    (pos.core.keptReg 10 (Or.inl rfl)).trans (ha.2.1.argRegs 0 (by simp [argsList]))
  have location : s.reg 10 + imm.signExtend 64 = addr (a.timeView+off) := by
    rw [encoded, show s.reg 10 = get s 10 from rfl, view]
    exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 10 + imm.signExtend 64) 8 := by
    rw [location, show addr (a.timeView+off) = addr a.timeView + addr off from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset fits
  have fit : Fits (a.timeView+off) 8 := by
    unfold Fits
    have hf := he.viewFits
    unfold Fits at hf
    omega
  have perm : canReadSpan e.canRead (s.reg 10 + imm.signExtend 64) 8 = true := by
    rw [location]
    exact bytePermissions (fun j hj => ha.2.1.readPerm _ (allowed j hj))
  obtain ⟨n, retired, board, agrees, sys⟩ :=
    retireLoad m s pos.core.agrees pos.core.board _ imm win
      (location.symm ▸ alignedWord _ _ fit he.viewAligned hal) perm
  let t := aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.timeView+off)))
  have sem : cpuStep s (atIns a.preset i.val) = t := by
    rw [shown]
    change aluCpu s _ (read64Mem s.mem (s.reg 10 + imm.signExtend 64)) = t
    rw [location]
    have memory : s.mem = ref := by
      funext q
      exact (pos.core.imageMemory q).trans (ha.2.1.memory q)
    rw [memory, read64Mem_eq_ofNat_u64At ref _ fit]
  have heval : (retireScalar 4 (atIns a.preset i.val)).run m = .ok true n := by rwa [shown]
  have hagrees : StateAgrees e.canRead n t := by rw [← sem, shown]; exact agrees
  have memorySame : t.mem = s.mem := by simp [t, aluCpu]
  have hkept : ∀ r, kept r → t.reg r = s.reg r := by
    intro r hr
    have ne : r ≠ BitVec.ofNat 5 dst := fun eq => dead (eq ▸ hr)
    exact getAluOther s r (BitVec.ofNat 5 dst) _ ne
  refine ⟨n, ⟨⟨board, hagrees, pos.core.sys.trans sys, memorySame.symm ▸ pos.core.placed,
    fun q => (congrFun memorySame q).trans (pos.core.imageMemory q),
    fun r hr => (hkept r hr).trans (pos.core.keptReg r hr)⟩, ?_⟩, ?_⟩
  · rw [aluCpu, cpuPut_pc]
    exact increment pos.pc
  · refine fragmentStep pos heval (by rw [shown]; rfl) sem.symm hagrees ?_
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), ?_, rfl⟩
    rw [shown]
    change [DataAccess.mk false (s.reg 10 + imm.signExtend 64) 8] = _
    rw [location]

private theorem bodyWord {m : Lantern.Reference.Memory} {a : Args}
    (hle : genesisMs m a ≤ timeMs m a) (hd : 0 < durationMs m a) :
    (rounds (inputWords m a).2.2
      ⟨(inputWords m a).1 - (inputWords m a).2.1, 0, 0⟩ 64).quotient = addr (slot m a) := by
  have ht : (inputWords m a).1.toNat = timeMs m a := Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)
  have hg : (inputWords m a).2.1.toNat = genesisMs m a := Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)
  have hdu : (inputWords m a).2.2.toNat = durationMs m a := Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)
  apply BitVec.eq_of_toNat_eq
  rw [quotient _ _ (hdu.symm ▸ hd), BitVec.toNat_sub_of_le (by
    change (inputWords m a).2.1.toNat ≤ (inputWords m a).1.toNat
    rwa [hg, ht]), ht, hg, hdu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slot_fits _ _), slot_eq]

theorem executeBody (e : Env) (ref : Lantern.Reference.Memory) (a : Args)
    (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At a.preset e n t 19 ∧ get t 30 = addr (slot ref a) ∧
      Fragment e e.sail e.cpu n t (bodyTrace e ref a) := by
  let ws := inputWords ref a
  have p0 : At a.preset e e.sail e.cpu 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  let s1 := aluCpu e.cpu 30 0
  obtain ⟨m1, p1, w0⟩ := liftALU (i := ⟨0, by decide⟩) p0
    (retireAddi _ _ p0.core.agrees p0.core.board 30 0 0) rfl rfl 30 _ (by decide)
    (show cpuStep e.cpu (atIns a.preset 0) = s1 from rfl)
  let s2 := aluCpu s1 (5#5) (addr (u64At ref (a.timeView+0)))
  have witnessT : ∀ j < 8, readable ref a (addr (a.timeView+0) + addr j) :=
    fun _ hi => readTime he hi
  obtain ⟨m2, p2, accessT⟩ := loadWord he ha (i := ⟨1, by decide⟩) p1
    5 0 0 rfl (by decide) (by decide) (by decide) witnessT (by decide)
  have p2 : At a.preset e m2 s2 2 := p2
  have w1 : Fragment e m1 s1 m2 s2 [readEvent e 1 a.timeView] := by
    change Fragment e m1 (aluCpu e.cpu 30 0) m2
      (aluCpu (aluCpu e.cpu 30 0) (5#5) (addr (u64At ref a.timeView))) _
    simpa only [Nat.add_zero] using accessT
  let s3 := aluCpu s2 6 ws.2.1
  obtain ⟨m3, p3, w2⟩ := loadWord he ha (i := ⟨2, by decide⟩) p2
    6 8 8 rfl (by decide) (by decide) (by decide) (fun _ hi => readGenesis he hi) (by decide)
  have p3 : At a.preset e m3 s3 3 := p3
  have rt : get s3 5 = ws.1 := by
    simp (discharger := decide) only [s3, s2, getAluOther, getAluSame]
    rfl
  have rg : get s3 6 = ws.2.1 := getAluSame _ _ _ (by decide)
  have qt : get s3 30 = 0 := by
    simp (discharger := decide) only [s3, s2, s1, getAluOther, getAluSame]
  have mid := fragmentAppend w0 (fragmentAppend w1 w2)
  have flag : ((get s3 5).toNat < (get s3 6).toNat) ↔ timeMs ref a < genesisMs ref a := by
    rw [rt, rg, show ws.1.toNat = timeMs ref a from Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _),
      show ws.2.1.toNat = genesisMs ref a from Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)]
  have retired := retireBltu m3 s3 p3.core.agrees p3.core.board 5 6 64
    (evenTarget (i := ⟨3, by decide⟩) p3 (by decide))
  by_cases early : timeMs ref a < genesisMs ref a
  · let t := {s3 with pc := pcAt e 19}
    have sem : cpuStep s3 (atIns a.preset 3) = t := by
      change branchCpu s3 (p := (get s3 5).toNat < (get s3 6).toNat) 64 = _
      unfold branchCpu
      rw [ite_eq_left (flag.mpr early), show (64 : BitVec 13).signExtend 64 = (64 : Word) by decide,
        displace p3.pc 64 (by decide : addr (4*3) + 64 = addr (4*19))]
    obtain ⟨n, pt, w3⟩ := liftJump (i := ⟨3, by decide⟩) p3 retired rfl rfl sem
    have numeric : slot ref a = 0 := by simp [slot_eq, Nat.sub_eq_zero_of_le (Nat.le_of_lt early)]
    refine ⟨n, t, pt, by rw [numeric]; exact qt, ?_⟩
    simpa [bodyTrace, startTrace, early] using fragmentAppend mid w3
  · let s4 := {s3 with pc := pcAt e 4}
    have sem : cpuStep s3 (atIns a.preset 3) = s4 := by
      change branchCpu s3 (p := (get s3 5).toNat < (get s3 6).toNat) 64 = _
      unfold branchCpu
      rw [ite_eq_right (fun hc => early (flag.mp hc)), increment p3.pc]
    obtain ⟨m4, p4, w3⟩ := liftJump (i := ⟨3, by decide⟩) p3 retired rfl rfl sem
    let s5 := aluCpu s4 5 (get s4 5 - get s4 6)
    obtain ⟨m5, p5, w4⟩ := liftALU (i := ⟨4, by decide⟩) p4
      (retireSub _ _ p4.core.agrees p4.core.board 5 5 6) rfl rfl 5 _ (by decide)
      (show cpuStep s4 (atIns a.preset 4) = s5 from rfl)
    let s6 := aluCpu s5 6 ws.2.2
    obtain ⟨m6, p6, w5⟩ := loadWord he ha (i := ⟨5, by decide⟩) p5
      6 durationOffset 408 rfl (by decide) (by decide) (by decide) (fun _ hi => readDuration he hi) (by decide)
    have p6 : At a.preset e m6 s6 6 := p6
    have stem := fragmentAppend mid (fragmentAppend w3 (fragmentAppend w4 w5))
    have rd : get s6 6 = ws.2.2 := getAluSame _ _ _ (by decide)
    have qq : get s6 30 = 0 := by
      simp (discharger := decide) only [s6, s5, s4, getAluOther, getBranch, qt]
    have diff : get s6 5 = ws.1 - ws.2.1 := by
      simp (discharger := decide) only [s6, s5, s4, getAluOther, getAluSame, getBranch, rt, rg]
    have valD : (get s6 6).toNat = durationMs ref a :=
      (congrArg BitVec.toNat rd).trans (Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _))
    have nextBranch := retireBeq m6 s6 p6.core.agrees p6.core.board 6 0 52
      (by decide) (Even (i := ⟨6, by decide⟩) p6)
    by_cases div0 : durationMs ref a = 0
    · let t := {s6 with pc := pcAt e 19}
      have zeroD : get s6 6 = get s6 0 := BitVec.eq_of_toNat_eq (valD.trans div0)
      have jump : cpuStep s6 (atIns a.preset 6) = t := by
        change branchCpu s6 (p := get s6 6 = get s6 0) 52 = _
        unfold branchCpu
        rw [ite_eq_left zeroD, show (52 : BitVec 13).signExtend 64 = (52 : Word) by decide,
        displace p6.pc 52 (by decide : addr (4*6) + 52 = addr (4*19))]
      obtain ⟨n, pt, w6⟩ := liftJump (i := ⟨6, by decide⟩) p6 nextBranch rfl rfl jump
      have numeric : slot ref a = 0 := by simp [slot_eq, div0]
      refine ⟨n, t, pt, by rw [numeric]; exact qq, ?_⟩
      simpa [bodyTrace, startTrace, early, div0] using fragmentAppend stem w6
    · let s7 := {s6 with pc := pcAt e 7}
      have nonzero : get s6 6 ≠ get s6 0 := by
        intro h
        exact div0 (valD.symm.trans (congrArg BitVec.toNat h))
      have jump : cpuStep s6 (atIns a.preset 6) = s7 := by
        change branchCpu s6 (p := get s6 6 = get s6 0) 52 = _
        unfold branchCpu
        rw [ite_eq_right nonzero, increment p6.pc]
      obtain ⟨m7, p7, w6⟩ := liftJump (i := ⟨6, by decide⟩) p6 nextBranch rfl rfl jump
      let s8 := aluCpu s7 7 0
      obtain ⟨m8, p8, w7⟩ := liftALU (i := ⟨7, by decide⟩) p7
        (retireAddi _ _ p7.core.agrees p7.core.board 7 0 0) rfl rfl 7 _ (by decide)
        (show cpuStep s7 (atIns a.preset 7) = s8 from rfl)
      let s9 := aluCpu s8 28 64
      obtain ⟨m9, p9, w8⟩ := liftALU (i := ⟨8, by decide⟩) p8
        (retireAddi _ _ p8.core.agrees p8.core.board 28 0 64) rfl rfl 28 _ (by decide)
        (show cpuStep s8 (atIns a.preset 8) = s9 from rfl)
      have start : loopRegisters s9 = ⟨ws.1 - ws.2.1, 0, 0⟩ := by
        simp (discharger := decide) only [loopRegisters, s9, s8, s7, getAluOther, getAluSame,
          getBranch, diff, qq]
      have d9 : get s9 6 = ws.2.2 := by
        simp (discharger := decide) only [s9, s8, s7, getAluOther, getBranch, rd]
      have c9 : get s9 28 = addr 64 := getAluSame _ _ _ (by decide)
      obtain ⟨n, t, pt, finalRegs, _, _, tail⟩ := executeRounds p9 (by decide : 0 < 64) (by decide) c9
      rw [d9, start] at finalRegs tail
      have value := (congrArg Registers.quotient finalRegs).trans (bodyWord (m := ref) (a := a) (by omega) (by omega))
      refine ⟨n, t, pt, value, ?_⟩
      simpa [bodyTrace, startTrace, early, div0] using
        fragmentAppend stem (fragmentAppend w6 (fragmentAppend w7 (fragmentAppend w8 tail)))

end Lantern.Proofs.RISCV64.lantern_seen_floors
