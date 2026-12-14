import LanternProofs.RISCV64.lantern_node_eth1_snapshot_size.Loop

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_snapshot_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1SnapshotSize Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def readEvent (e : Env) (i p : Nat) : Event := ⟨pcAt e i, get e.cpu 2, [⟨false, addr p, 8⟩], none⟩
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
    (he : Entry ref a) (ha : admitted e ref a) {m : SailMachine} {s : CPU} {i : Fin 31}
    (pos : At a.preset e m s i.val) (view : get s 10 = addr a.view) (dst off : Nat) (imm : BitVec 12)
    (shown : atIns a.preset i.val = load (BitVec.ofNat 5 dst) imm)
    (encoded : imm.signExtend 64 = addr off)
    (fits : off+8 ≤ 1128) (hal : off % 8 = 0)
    (allowed : ∀ j < 8, readable ref a (addr (a.view+off) + addr j)) (dead : ¬kept (BitVec.ofNat 5 dst)) :
    ∃ n, At a.preset e n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off)))) (i.val+1) ∧
      Fragment e m s n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off))))
        [readEvent e i.val (a.view+off)] := by
  have location : s.reg 10 + imm.signExtend 64 = addr (a.view+off) := by
    rw [encoded, show s.reg 10 = get s 10 from rfl, view]
    exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 10 + imm.signExtend 64) 8 := by
    rw [location, show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset fits
  have fit : Fits (a.view+off) 8 := by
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
  let t := aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off)))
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

private theorem toInt_emod_64 (x : BitVec 64) : x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · simp

private theorem mult_signed_low (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low =
      BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((((64 : Nat) : Int) - 1).toNat - 0 + 1) = 64 := rfl
  rw [hn1, hn2, hn3]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hz : (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.emod_emod_of_dvd _ (by decide : (2 ^ 64 : Int) ∣ 2 ^ 129),
      Int.mul_emod, toInt_emod_64 x, toInt_emod_64 y, ← Int.mul_emod, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

theorem retireMul (m : SailMachine) (s : CPU)
    {canRead : Addr → Nat → Bool} (agree : Agrees canRead m s) (board : ScalarBoard m) (x y dst : Reg) :
    Retired canRead m s 4 (mul dst x y) := by
  let next := setNextPC m (cpuAdvance s 4).pc
  let value := BitVec.ofNat 64 (((s.reg x).toNat * (s.reg y).toNat) % 2 ^ 64)
  have hexec : (executeSupported (mul dst x y)).run next =
      .ok (.Retire_Success ()) (writeGpr next dst value) := by
    change (execute_MUL (.Regidx y) (.Regidx x) (.Regidx dst) mulOp).run next = _
    unfold execute_MUL
    simp [run_map, run_readGpr next s (agree.regs.next _), run_writeGpr, Functions.xlen,
      RETIRE_SUCCESS, mult_signed_low, value]
  have eq : value = s.reg x * s.reg y := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul,show value.toNat = _ from BitVec.toNat_ofNat ..,Nat.mod_mod]
  rw [eq] at hexec
  exact retireGpr agree board 4 (mul dst x y) dst _ hexec


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

def subTrace (e : Env) (ref : Lantern.Reference.Memory) (a : Args) :=
  [readEvent e 7 (a.view+1088),readEvent e 8 (a.view+40),readEvent e 9 (a.view+1104),
    quietEvent e 10] ++ if field ref a 1104 < field ref a 40 then [] else [quietEvent e 11]

def capTrace (e : Env) (ref : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 12,quietEvent e 13] ++ (if pending ref a ≤ 16 then [] else [quietEvent e 14]) ++
    [readEvent e 15 (a.view+1120)]

def baseTrace (e : Env) (a : Args) :=
  [quietEvent e 0,quietEvent e 1,quietEvent e 2,quietEvent e 3,readEvent e 4 a.view,
    quietEvent e 5,quietEvent e 6]

def readTrace (e : Env) (ref : Lantern.Reference.Memory) (a : Args) :=
  baseTrace e a ++ if active ref a then subTrace e ref a ++ capTrace e ref a else []


private theorem subtractCount (he : Entry ref a) (ha : admitted e ref a)
    (p7 : At a.preset e b s 7) (ptr : get s 10 = addr a.view) (zero : get s 12 = 0) :
    ∃ n t, At a.preset e n t 12 ∧ get t 10 = addr a.view ∧ get t 15 = addr (field ref a 1088) ∧
      get t 14 = addr (field ref a 40) ∧ get t 12 = addr (pending ref a) ∧
      Fragment e b s n t (subTrace e ref a) := by
  let s7 := s
  let s8 := aluCpu s7 15 (addr (field ref a 1088))
  obtain ⟨b8,p8,w7⟩ := loadWord he ha (i := ⟨7,by decide⟩) p7 (ptr)
    15 1088 1088 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readWord he (d := 1088) (by unfold NodeEth1SnapshotSize.word;decide) hj) (by decide)
  have p8 : At a.preset e b8 s8 8 := p8
  let s9 := aluCpu s8 14 (addr (field ref a 40))
  obtain ⟨b9,p9,w8⟩ := loadWord he ha (i := ⟨8,by decide⟩) p8 (by simp (config := {decide := true}) only [s8,s7,getAluOther,getAluSame,getBranch,wordZero,ptr])
    14 40 40 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readWord he (d := 40) (by unfold NodeEth1SnapshotSize.word;decide) hj) (by decide)
  have p9 : At a.preset e b9 s9 9 := p9
  let s10 := aluCpu s9 5 (addr (field ref a 1104))
  obtain ⟨b10,p10,w9⟩ := loadWord he ha (i := ⟨9,by decide⟩) p9 (by simp (config := {decide := true}) only [s9,s8,s7,getAluOther,getAluSame,getBranch,wordZero,ptr])
    5 1104 1104 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readWord he (d := 1104) (by unfold NodeEth1SnapshotSize.word;decide) hj) (by decide)
  have p10 : At a.preset e b10 s10 10 := p10
  have x : get s10 5 = addr (field ref a 1104) := by simp (config := {decide := true}) only [s10,getAluOther,getAluSame,getBranch,wordZero]
  have y : get s10 14 = addr (field ref a 40) := by simp (config := {decide := true}) only [s10,s9,getAluOther,getAluSame,getBranch,wordZero]
  have xv : (get s10 5).toNat = field ref a 1104 := by rw [x];exact Nat.mod_eq_of_lt (fieldLt ..)
  have yv : (get s10 14).toNat = field ref a 40 := by rw [y];exact Nat.mod_eq_of_lt (fieldLt ..)
  have pre := fragmentAppend w7 (fragmentAppend w8 (w9))
  unfold subTrace pending
  by_cases lt : field ref a 1104 < field ref a 40
  · rw [ite_eq_left lt,Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)]
    let s12 := {s10 with pc := pcAt e 12}
    have take : ((get s10 5).toNat < (get s10 14).toNat) := by rw [xv,yv];exact lt
    have sem : cpuStep s10 (atIns a.preset 10) = s12 := by
      change branchCpu s10 (p := (get s10 5).toNat < (get s10 14).toNat) 8 = _
      unfold branchCpu
      rw [ite_eq_left take,show (8 : BitVec 13).signExtend 64 = (8 : Addr) by decide,
        displace p10.pc 8 (by decide : addr (4*10)+8 = addr (4*12))]
    obtain ⟨b12,p12,w10⟩ := liftJump (i := ⟨10,by decide⟩) (j := 12) p10
      (retireBltu _ _ p10.core.agrees p10.core.board 5 14 8 (evenTarget (i := ⟨10,by decide⟩) p10 (by decide))) rfl rfl sem
    refine ⟨_,s12,p12,?_,?_,?_,?_,by simpa only [List.cons_append,List.nil_append] using fragmentAppend pre w10⟩
    all_goals rw [getBranch];simp (config := {decide := true}) only [s10,s9,s8,s7,getAluOther,getAluSame,getBranch,wordZero,ptr,zero] <;> rfl
  · rw [ite_eq_right lt]
    let s11 := {s10 with pc := pcAt e 11}
    have take : ¬((get s10 5).toNat < (get s10 14).toNat) := by rw [xv,yv];exact lt
    have sem : cpuStep s10 (atIns a.preset 10) = s11 := by
      change branchCpu s10 (p := (get s10 5).toNat < (get s10 14).toNat) 8 = _
      unfold branchCpu
      rw [ite_eq_right take,increment p10.pc]
    obtain ⟨b11,p11,w10⟩ := liftJump (i := ⟨10,by decide⟩) (j := 11) p10
      (retireBltu _ _ p10.core.agrees p10.core.board 5 14 8 (evenTarget (i := ⟨10,by decide⟩) p10 (by decide))) rfl rfl sem
    let s12 := aluCpu s11 12 (get s11 5 - get s11 14)
    obtain ⟨b12,p12,w11⟩ := liftALU (i := ⟨11,by decide⟩) p11
      (retireSub _ _ p11.core.agrees p11.core.board 12 5 14) rfl rfl 12 _ (by decide)
      (show cpuStep s11 (atIns a.preset 11) = s12 from rfl)
    have p12 : At a.preset e b12 s12 12 := p12
    refine ⟨_,s12,p12,?_,?_,?_,?_,fragmentAppend (fragmentAppend pre w10) w11⟩
    · simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,getAluOther,getAluSame,getBranch,wordZero,ptr]
    · simp (config := {decide := true}) only [s12,s11,s10,s9,s8,getAluOther,getAluSame,getBranch,wordZero]
    · simp (config := {decide := true}) only [s12,s11,s10,s9,getAluOther,getAluSame,getBranch,wordZero]
    · simp (config := {decide := true}) only [s12,s11,getAluOther,getAluSame,getBranch,wordZero]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by change (get s10 14).toNat ≤ (get s10 5).toNat;omega),
        xv,yv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := fieldLt ref a 1104;omega)]

private theorem capCount (he : Entry ref a) (ha : admitted e ref a)
    (p12 : At a.preset e b s 12) (ptr : get s 10 = addr a.view) (count : get s 12 = addr (pending ref a)) :
    ∃ n t, At a.preset e n t 16 ∧ get t 15 = get s 15 ∧ get t 14 = get s 14 ∧
      get t 12 = addr (min (pending ref a) (cap a.preset)) ∧ get t 13 = addr (field ref a 1120) ∧
      Fragment e b s n t (capTrace e ref a) := by
  let s12 := s
  let s13 := aluCpu s12 5 (16)
  obtain ⟨b13,p13,w12⟩ := liftALU (i := ⟨12,by decide⟩) p12
    (retireAddi _ _ p12.core.agrees p12.core.board 5 0 16) rfl rfl 5 _ (by decide)
    (show cpuStep s12 (atIns a.preset 12) = s13 from rfl)
  have p13 : At a.preset e b13 s13 13 := p13
  have x : get s13 12 = addr (pending ref a) := by simp (config := {decide := true}) only [s13,s12,getAluOther,getAluSame,getBranch,wordZero,count]
  have y : get s13 5 = 16 := by simp (config := {decide := true}) only [s13,getAluOther,getAluSame,getBranch,wordZero]
  have lt : pending ref a < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) (fieldLt ..)
  have xv : (get s13 12).toNat = pending ref a := by rw [x];exact Nat.mod_eq_of_lt lt
  have yv : (get s13 5).toNat = 16 := by rw [y];rfl
  unfold capTrace
  rw [cap_eq]
  by_cases le : pending ref a ≤ 16
  · rw [ite_eq_left le,Nat.min_eq_left le]
    let s15 := {s13 with pc := pcAt e 15}
    have take : ((get s13 12).toNat ≤ (get s13 5).toNat) := by rw [xv,yv];exact le
    have sem : cpuStep s13 (atIns a.preset 13) = s15 := by
      change branchCpu s13 (p := (get s13 12).toNat ≤ (get s13 5).toNat) 8 = _
      unfold branchCpu
      rw [ite_eq_left take,show (8 : BitVec 13).signExtend 64 = (8 : Addr) by decide,
        displace p13.pc 8 (by decide : addr (4*13)+8 = addr (4*15))]
    obtain ⟨b15,p15,w13⟩ := liftJump (i := ⟨13,by decide⟩) (j := 15) p13
      (retireBgeu _ _ p13.core.agrees p13.core.board 5 12 8 (by decide)
        (Even (i := ⟨13,by decide⟩) p13)) rfl rfl sem
    let s16 := aluCpu s15 13 (addr (field ref a 1120))
    obtain ⟨b16,p16,w15⟩ := loadWord he ha (i := ⟨15,by decide⟩) p15 (by simp (config := {decide := true}) only [s12,s13,s15,getAluOther,getAluSame,getBranch,ptr])
      13 1120 1120 rfl (by decide) (by decide) (by decide)
      (fun _ hj => readWord he (d := 1120) (by unfold NodeEth1SnapshotSize.word;decide) hj) (by decide)
    have p16 : At a.preset e b16 s16 16 := p16
    refine ⟨_,s16,p16,?_,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s12,s13,s15,getAluOther,getAluSame,getBranch,s16]
    · simp (config := {decide := true}) only [s12,s13,s15,getAluOther,getAluSame,getBranch,s16]
    · simp (config := {decide := true}) only [s12,s13,s15,getAluOther,getAluSame,getBranch,s16,count] <;> rfl
    · simp (config := {decide := true}) only [s16,getAluOther,getAluSame,getBranch,wordZero]
    · simp only [List.cons_append,List.nil_append]; exact fragmentAppend w12 (fragmentAppend w13 w15)
  · rw [ite_eq_right le,Nat.min_eq_right (by omega)]
    let s14 := {s13 with pc := pcAt e 14}
    have take : ¬((get s13 12).toNat ≤ (get s13 5).toNat) := by rw [xv,yv];exact le
    have sem : cpuStep s13 (atIns a.preset 13) = s14 := by
      change branchCpu s13 (p := (get s13 12).toNat ≤ (get s13 5).toNat) 8 = _
      unfold branchCpu
      rw [ite_eq_right take,increment p13.pc]
    obtain ⟨b14,p14,w13⟩ := liftJump (i := ⟨13,by decide⟩) (j := 14) p13
      (retireBgeu _ _ p13.core.agrees p13.core.board 5 12 8 (by decide)
        (Even (i := ⟨13,by decide⟩) p13)) rfl rfl sem
    let s15 := aluCpu s14 12 (get s14 5)
    obtain ⟨b15,p15,w14⟩ := liftALU (i := ⟨14,by decide⟩) p14
      (retireAddi _ _ p14.core.agrees p14.core.board 12 5 0) rfl rfl 12 _ (by decide)
      (show cpuStep s14 (atIns a.preset 14) = s15 from by change aluCpu s14 12 (get s14 5 + 0#64) = _; rw [BitVec.add_zero])
    have p15 : At a.preset e b15 s15 15 := p15
    let s16 := aluCpu s15 13 (addr (field ref a 1120))
    obtain ⟨b16,p16,w15⟩ := loadWord he ha (i := ⟨15,by decide⟩) p15 (by simp (config := {decide := true}) only [s12,s13,s14,s15,getAluOther,getAluSame,getBranch,ptr])
      13 1120 1120 rfl (by decide) (by decide) (by decide)
      (fun _ hj => readWord he (d := 1120) (by unfold NodeEth1SnapshotSize.word;decide) hj) (by decide)
    have p16 : At a.preset e b16 s16 16 := p16
    refine ⟨_,s16,p16,?_,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s12,s13,s14,s15,getAluOther,getAluSame,getBranch,s16]
    · simp (config := {decide := true}) only [s12,s13,s14,s15,getAluOther,getAluSame,getBranch,s16]
    · simp (config := {decide := true}) only [s12,s13,s14,s15,getAluOther,getAluSame,getBranch,s16,count] <;> rfl
    · simp (config := {decide := true}) only [s16,getAluOther,getAluSame,getBranch,wordZero]
    · simp only [List.cons_append,List.nil_append]; exact fragmentAppend w12 (fragmentAppend w13 (fragmentAppend w14 (w15)))

theorem counts (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At a.preset e n t 16 ∧ get t 15 = addr (blocks ref a) ∧ get t 12 = addr (deposits ref a) ∧
      get t 13 = addr (leaves ref a) ∧ get t 14 = addr (first ref a) ∧
      Fragment e e.sail e.cpu n t (readTrace e ref a) := by
  let s0 := e.cpu
  have p0 : At a.preset e e.sail s0 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  have ptr : get s0 10 = addr a.view := ha.2.1.argRegs 0 (by simp [argsList])
  let s1 := aluCpu s0 15 (0)
  obtain ⟨b1,p1,w0⟩ := liftALU (i := ⟨0,by decide⟩) p0
    (retireAddi _ _ p0.core.agrees p0.core.board 15 0 0) rfl rfl 15 _ (by decide)
    (show cpuStep s0 (atIns a.preset 0) = s1 from rfl)
  have p1 : At a.preset e b1 s1 1 := p1
  let s2 := aluCpu s1 12 (0)
  obtain ⟨b2,p2,w1⟩ := liftALU (i := ⟨1,by decide⟩) p1
    (retireAddi _ _ p1.core.agrees p1.core.board 12 0 0) rfl rfl 12 _ (by decide)
    (show cpuStep s1 (atIns a.preset 1) = s2 from rfl)
  have p2 : At a.preset e b2 s2 2 := p2
  let s3 := aluCpu s2 13 (0)
  obtain ⟨b3,p3,w2⟩ := liftALU (i := ⟨2,by decide⟩) p2
    (retireAddi _ _ p2.core.agrees p2.core.board 13 0 0) rfl rfl 13 _ (by decide)
    (show cpuStep s2 (atIns a.preset 2) = s3 from rfl)
  have p3 : At a.preset e b3 s3 3 := p3
  let s4 := aluCpu s3 14 (0)
  obtain ⟨b4,p4,w3⟩ := liftALU (i := ⟨3,by decide⟩) p3
    (retireAddi _ _ p3.core.agrees p3.core.board 14 0 0) rfl rfl 14 _ (by decide)
    (show cpuStep s3 (atIns a.preset 3) = s4 from rfl)
  have p4 : At a.preset e b4 s4 4 := p4
  let s5 := aluCpu s4 5 (addr (field ref a 0))
  obtain ⟨b5,p5,w4⟩ := loadWord he ha (i := ⟨4,by decide⟩) p4 (by simp (config := {decide := true}) only [s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero,ptr])
    5 0 0 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readWord he (d := 0) (by unfold NodeEth1SnapshotSize.word;decide) hj) (by decide)
  have p5 : At a.preset e b5 s5 5 := p5
  let s6 := aluCpu s5 6 (1)
  obtain ⟨b6,p6,w5⟩ := liftALU (i := ⟨5,by decide⟩) p5
    (retireAddi _ _ p5.core.agrees p5.core.board 6 0 1) rfl rfl 6 _ (by decide)
    (show cpuStep s5 (atIns a.preset 5) = s6 from rfl)
  have p6 : At a.preset e b6 s6 6 := p6
  have eq : get s6 5 = get s6 6 ↔ active ref a := by
    simp (config := {decide := true}) only [s6,s5,getAluOther,getAluSame,getBranch,wordZero]
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fieldLt ..)]
    rfl
  have pre := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (w5)))))
  unfold readTrace blocks deposits leaves first
  by_cases h : active ref a
  · simp only [ite_eq_left h]
    let s7 := {s6 with pc := pcAt e 7}
    have take : ¬(get s6 5 ≠ get s6 6) := fun bad => bad (eq.mpr h)
    have sem : cpuStep s6 (atIns a.preset 6) = s7 := by
      change branchCpu s6 (p := get s6 5 ≠ get s6 6) 40 = _
      unfold branchCpu
      rw [ite_eq_right take,increment p6.pc]
    obtain ⟨b7,p7,w6⟩ := liftJump (i := ⟨6,by decide⟩) (j := 7) p6
      (retireBne _ _ p6.core.agrees p6.core.board 5 6 40 (by decide)
        (Even (i := ⟨6,by decide⟩) p6)) rfl rfl sem
    obtain ⟨b12,s12,p12,p,b,f,pendingEq,w⟩ := subtractCount he ha p7
      (by simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero,ptr]) (by simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero])
    obtain ⟨n,t,P,k,l,d,y,tail⟩ := capCount he ha p12 p pendingEq
    refine ⟨n,t,P,k.trans b,d,y,l.trans f,?_⟩
    simpa only [baseTrace,List.cons_append,List.nil_append,Nat.add_zero] using
      fragmentAppend (fragmentAppend pre w6) (fragmentAppend w tail)
  · simp only [ite_eq_right h,List.append_nil]
    let s16 := {s6 with pc := pcAt e 16}
    have take : (get s6 5 ≠ get s6 6) := fun same => h (eq.mp same)
    have sem : cpuStep s6 (atIns a.preset 6) = s16 := by
      change branchCpu s6 (p := get s6 5 ≠ get s6 6) 40 = _
      unfold branchCpu
      rw [ite_eq_left take,show (40 : BitVec 13).signExtend 64 = (40 : Addr) by decide,
        displace p6.pc 40 (by decide : addr (4*6)+40 = addr (4*16))]
    obtain ⟨b16,p16,w6⟩ := liftJump (i := ⟨6,by decide⟩) (j := 16) p6
      (retireBne _ _ p6.core.agrees p6.core.board 5 6 40 (by decide)
        (Even (i := ⟨6,by decide⟩) p6)) rfl rfl sem
    refine ⟨_,s16,p16,?_,?_,?_,?_,?_⟩
    · rw [getBranch];simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero]
    · rw [getBranch];simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero]
    · rw [getBranch];simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero]
    · rw [getBranch];simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero]
    · simpa only [baseTrace,List.cons_append,List.nil_append,Nat.add_zero] using fragmentAppend pre w6

def mathTrace (e : Env) := [quietEvent e 16,quietEvent e 17,quietEvent e 18,quietEvent e 19,
    quietEvent e 20,quietEvent e 21,quietEvent e 22,quietEvent e 23]

def prefixTrace (e : Env) (ref : Lantern.Reference.Memory) (a : Args) :=
  readTrace e ref a ++ mathTrace e

theorem prepare (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At a.preset e n t 24 ∧ get t 10 = addr (length ref a) ∧ get t 15 = addr (blocks ref a) ∧
      get t 12 = addr (deposits ref a) ∧ get t 13 = addr (leaves ref a) ∧ get t 14 = addr (first ref a) ∧
      Fragment e e.sail e.cpu n t (prefixTrace e ref a) := by
  obtain ⟨b16,s16,p16,x,y,z,h,pre⟩ := counts he ha
  let s17 := aluCpu s16 5 (88)
  obtain ⟨b17,p17,w16⟩ := liftALU (i := ⟨16,by decide⟩) p16
    (retireAddi _ _ p16.core.agrees p16.core.board 5 0 88) rfl rfl 5 _ (by decide)
    (show cpuStep s16 (atIns a.preset 16) = s17 from rfl)
  have p17 : At a.preset e b17 s17 17 := p17
  let s18 := aluCpu s17 10 (get s17 15 * get s17 5)
  obtain ⟨b18,p18,w17⟩ := liftALU (i := ⟨17,by decide⟩) p17
    (retireMul _ _ p17.core.agrees p17.core.board 15 5 10) rfl rfl 10 _ (by decide)
    (show cpuStep s17 (atIns a.preset 17) = s18 from rfl)
  have p18 : At a.preset e b18 s18 18 := p18
  let s19 := aluCpu s18 10 (get s18 10 + 24)
  obtain ⟨b19,p19,w18⟩ := liftALU (i := ⟨18,by decide⟩) p18
    (retireAddi _ _ p18.core.agrees p18.core.board 10 10 24) rfl rfl 10 _ (by decide)
    (show cpuStep s18 (atIns a.preset 18) = s19 from rfl)
  have p19 : At a.preset e b19 s19 19 := p19
  let s20 := aluCpu s19 5 (200)
  obtain ⟨b20,p20,w19⟩ := liftALU (i := ⟨19,by decide⟩) p19
    (retireAddi _ _ p19.core.agrees p19.core.board 5 0 200) rfl rfl 5 _ (by decide)
    (show cpuStep s19 (atIns a.preset 19) = s20 from rfl)
  have p20 : At a.preset e b20 s20 20 := p20
  let s21 := aluCpu s20 6 (get s20 12 * get s20 5)
  obtain ⟨b21,p21,w20⟩ := liftALU (i := ⟨20,by decide⟩) p20
    (retireMul _ _ p20.core.agrees p20.core.board 12 5 6) rfl rfl 6 _ (by decide)
    (show cpuStep s20 (atIns a.preset 20) = s21 from rfl)
  have p21 : At a.preset e b21 s21 21 := p21
  let s22 := aluCpu s21 10 (get s21 10 + get s21 6)
  obtain ⟨b22,p22,w21⟩ := liftALU (i := ⟨21,by decide⟩) p21
    (retireAdd _ _ p21.core.agrees p21.core.board 10 10 6) rfl rfl 10 _ (by decide)
    (show cpuStep s21 (atIns a.preset 21) = s22 from rfl)
  have p22 : At a.preset e b22 s22 22 := p22
  let s23 := aluCpu s22 6 (get s22 13 <<< (5:Nat))
  obtain ⟨b23,p23,w22⟩ := liftALU (i := ⟨22,by decide⟩) p22
    (retireSll _ _ p22.core.agrees p22.core.board 6 13 5) rfl rfl 6 _ (by decide)
    (show cpuStep s22 (atIns a.preset 22) = s23 from rfl)
  have p23 : At a.preset e b23 s23 23 := p23
  let s24 := aluCpu s23 10 (get s23 10 + get s23 6)
  obtain ⟨b24,p24,w23⟩ := liftALU (i := ⟨23,by decide⟩) p23
    (retireAdd _ _ p23.core.agrees p23.core.board 10 10 6) rfl rfl 10 _ (by decide)
    (show cpuStep s23 (atIns a.preset 23) = s24 from rfl)
  have p24 : At a.preset e b24 s24 24 := p24
  refine ⟨_,s24,p24,?_,?_,?_,?_,?_,fragmentAppend pre (fragmentAppend w16 (fragmentAppend w17 (fragmentAppend w18 (fragmentAppend w19 (fragmentAppend w20 (fragmentAppend w21 (fragmentAppend w22 (w23))))))))⟩
  · rw [← lengthWord]
    simp (config := {decide := true}) only [s24,s23,s22,s21,s20,s19,s18,s17,getAluOther,getAluSame,getBranch,wordZero,x,y,z]
  all_goals simp (config := {decide := true}) only [s24,s23,s22,s21,s20,s19,s18,s17,getAluOther,getAluSame,getBranch,wordZero,x,y,z,h]

end Lantern.Proofs.RISCV64.lantern_node_eth1_snapshot_size
