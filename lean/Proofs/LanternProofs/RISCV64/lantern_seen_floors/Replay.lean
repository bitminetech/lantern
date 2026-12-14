import LanternProofs.SeenFloorsStores
import LanternProofs.RISCV64.lantern_seen_floors.Body

namespace Lantern.Proofs.RISCV64.lantern_seen_floors

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

private theorem diff {x k : Nat} (lt : x < 2^64) (ge : k ≤ x) :
    addr x - addr k = addr (x-k) := by
  apply BitVec.eq_of_toNat_eq
  have h : (addr k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have g : (addr x).toNat = x := Nat.mod_eq_of_lt lt
  rw [BitVec.toNat_sub_of_le (by change (addr k).toNat ≤ (addr x).toNat;rw [h,g];exact ge),g,h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]


def syncTrace (e : Env) (ref : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 19, quietEvent e 20] ++ if slot ref a = 0 then [] else [quietEvent e 21]

theorem syncPart (p19 : At a.preset e b s 19) (val : get s 30 = addr (slot ref a)) :
    ∃ n t, At a.preset e n t 22 ∧ get t 30 = addr (slot ref a) ∧
      get t 7 = addr (firstSync ref a) ∧ Fragment e b s n t (syncTrace e ref a) := by
  let s19 := s
  let s20 := aluCpu s19 7 (0)
  obtain ⟨b20,p20,w19⟩ := liftALU (i := ⟨19,by decide⟩) p19
    (retireAddi _ _ p19.core.agrees p19.core.board 7 0 0) rfl rfl 7 _ (by decide)
    (show cpuStep s19 (atIns a.preset 19) = s20 from rfl)
  have saved : get s20 30 = addr (slot ref a) :=
    (getAluOther _ _ _ _ (by decide)).trans val
  have eq : get s20 30 = get s20 0 ↔ slot ref a = 0 := by
    rw [saved,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (slot_fits _ _)]
    rfl
  unfold syncTrace firstSync
  by_cases z : slot ref a = 0
  · rw [ite_eq_left z,z]
    let s22 := {s20 with pc := pcAt e 22}
    have taken : (get s20 30 = get s20 0) := by exact eq.mpr z
    have sem : cpuStep s20 (atIns a.preset 20) = s22 := by
      change branchCpu s20 (p := get s20 30 = get s20 0) 8 = _
      unfold branchCpu
      rw [ite_eq_left taken,show (8 : BitVec 13).signExtend 64 = (8 : Addr) by decide,
        displace p20.pc 8 (by decide : addr (4*20) + 8 = addr (4*22))]
    obtain ⟨b22,p22,w20⟩ := liftJump (i := ⟨20,by decide⟩) p20
      (retireBeq _ _ p20.core.agrees p20.core.board 30 0 8 (by decide)
        (Even (i := ⟨20,by decide⟩) p20)) rfl rfl sem
    exact ⟨_,s22,p22,by rw [getBranch,saved,z],getAluSame s19 7 0 (by decide),by simpa only [List.cons_append,List.nil_append] using fragmentAppend w19 w20⟩
  · rw [ite_eq_right z]
    let s21 := {s20 with pc := pcAt e 21}
    have taken : ¬(get s20 30 = get s20 0) := by exact fun h => z (eq.mp h)
    have sem : cpuStep s20 (atIns a.preset 20) = s21 := by
      change branchCpu s20 (p := get s20 30 = get s20 0) 8 = _
      unfold branchCpu
      rw [ite_eq_right taken,increment p20.pc]
    obtain ⟨b21,p21,w20⟩ := liftJump (i := ⟨20,by decide⟩) p20
      (retireBeq _ _ p20.core.agrees p20.core.board 30 0 8 (by decide)
        (Even (i := ⟨20,by decide⟩) p20)) rfl rfl sem
    let s22 := aluCpu s21 7 (get s21 30 - 1)
    obtain ⟨b22,p22,w21⟩ := liftALU (i := ⟨21,by decide⟩) p21
      (retireAddi _ _ p21.core.agrees p21.core.board 7 30 (-1)) rfl rfl 7 _ (by decide)
      (show cpuStep s21 (atIns a.preset 21) = s22 from by change aluCpu s21 7 (get s21 30 + (-1)) = _;rw [← BitVec.sub_eq_add_neg])
    exact ⟨_,s22,p22,(getAluOther _ _ _ _ (by decide)).trans saved,
      by rw [getAluSame _ _ _ (by decide),getBranch,saved];exact diff (k:=1) (slot_fits ref a) (Nat.one_le_iff_ne_zero.mpr z),
      by simpa only [List.cons_append,List.nil_append] using fragmentAppend w19 (fragmentAppend w20 w21)⟩

def epochTrace (e : Env) (ref : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 22, quietEvent e 23, quietEvent e 24] ++ (if 3 ≤ epoch ref a then [] else [quietEvent e 25]) ++ [quietEvent e 26]

theorem epochPart (p22 : At a.preset e b s 22) (val : get s 30 = addr (slot ref a)) :
    ∃ n t, At a.preset e n t 27 ∧ get t 28 = addr (firstEpoch ref a) ∧
      get t 7 = get s 7 ∧ Fragment e b s n t (epochTrace e ref a) := by
  let s22 := s
  have shiftRet : Retired e.canRead b s 4 (atIns a.preset 22) := by
    cases h : a.preset
    · exact retireSrl _ _ p22.core.agrees p22.core.board 28 30 5
    · exact retireSrl _ _ p22.core.agrees p22.core.board 28 30 3
  let s23 := aluCpu s22 28 (addr (epoch ref a))
  have sem : cpuStep s22 (atIns a.preset 22) = s23 := by
    unfold s23
    rw [← epochWord,← val]
    cases a.preset <;> rfl
  obtain ⟨b23,p23,w22⟩ := liftALU (i := ⟨22,by decide⟩) p22 shiftRet (by cases a.preset <;> rfl) (by cases a.preset <;> rfl) 28 _ (by decide) sem
  let s24 := aluCpu s23 29 (3)
  obtain ⟨b24,p24,w23⟩ := liftALU (i := ⟨23,by decide⟩) p23
    (retireAddi _ _ p23.core.agrees p23.core.board 29 0 3) rfl rfl 29 _ (by decide)
    (show cpuStep s23 (atIns a.preset 23) = s24 from rfl)
  have ep : get s24 28 = addr (epoch ref a) :=
    (getAluOther _ _ _ _ (by decide)).trans (getAluSame _ _ _ (by decide))
  have k : get s24 29 = 3 := getAluSame _ _ _ (by decide)
  have eq : (get s24 29).toNat ≤ (get s24 28).toNat ↔ 3 ≤ epoch ref a := by
    rw [ep,k,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (epochLt _ _)]
    rfl
  have base : get s24 7 = get s 7 :=
    (getAluOther _ _ _ _ (by decide)).trans (getAluOther _ _ _ _ (by decide))
  unfold epochTrace firstEpoch
  by_cases ge : 3 ≤ epoch ref a
  · rw [ite_eq_left ge]
    let s26 := {s24 with pc := pcAt e 26}
    have taken : ((get s24 29).toNat ≤ (get s24 28).toNat) := by exact eq.mpr ge
    have sem : cpuStep s24 (atIns a.preset 24) = s26 := by
      change branchCpu s24 (p := (get s24 29).toNat ≤ (get s24 28).toNat) 8 = _
      unfold branchCpu
      rw [ite_eq_left taken,show (8 : BitVec 13).signExtend 64 = (8 : Addr) by decide,
        displace p24.pc 8 (by decide : addr (4*24) + 8 = addr (4*26))]
    obtain ⟨b26,p26,w24⟩ := liftJump (i := ⟨24,by decide⟩) p24
      (retireBgeu _ _ p24.core.agrees p24.core.board 28 29 8 (by decide)
        (Even (i := ⟨24,by decide⟩) p24)) rfl rfl sem
    let s27 := aluCpu s26 28 (get s26 28 - get s26 29)
    obtain ⟨b27,p27,w26⟩ := liftALU (i := ⟨26,by decide⟩) p26
      (retireSub _ _ p26.core.agrees p26.core.board 28 28 29) rfl rfl 28 _ (by decide)
      (show cpuStep s26 (atIns a.preset 26) = s27 from rfl)
    refine ⟨_,s27,p27,?_,(getAluOther _ _ _ _ (by decide)).trans base,
      by simpa only [List.cons_append,List.nil_append] using fragmentAppend w22 (fragmentAppend w23 (fragmentAppend w24 w26))⟩
    rw [getAluSame _ _ _ (by decide),getBranch s24 28,getBranch s24 29,ep,k]
    exact diff (epochLt _ _) ge
  · rw [ite_eq_right ge,Nat.sub_eq_zero_of_le (by omega : epoch ref a ≤ 3)]
    let s25 := {s24 with pc := pcAt e 25}
    have taken : ¬((get s24 29).toNat ≤ (get s24 28).toNat) := by exact fun h => ge (eq.mp h)
    have sem : cpuStep s24 (atIns a.preset 24) = s25 := by
      change branchCpu s24 (p := (get s24 29).toNat ≤ (get s24 28).toNat) 8 = _
      unfold branchCpu
      rw [ite_eq_right taken,increment p24.pc]
    obtain ⟨b25,p25,w24⟩ := liftJump (i := ⟨24,by decide⟩) p24
      (retireBgeu _ _ p24.core.agrees p24.core.board 28 29 8 (by decide)
        (Even (i := ⟨24,by decide⟩) p24)) rfl rfl sem
    let s26 := aluCpu s25 28 (3)
    obtain ⟨b26,p26,w25⟩ := liftALU (i := ⟨25,by decide⟩) p25
      (retireAddi _ _ p25.core.agrees p25.core.board 28 0 3) rfl rfl 28 _ (by decide)
      (show cpuStep s25 (atIns a.preset 25) = s26 from rfl)
    let s27 := aluCpu s26 28 (get s26 28 - get s26 29)
    obtain ⟨b27,p27,w26⟩ := liftALU (i := ⟨26,by decide⟩) p26
      (retireSub _ _ p26.core.agrees p26.core.board 28 28 29) rfl rfl 28 _ (by decide)
      (show cpuStep s26 (atIns a.preset 26) = s27 from rfl)
    refine ⟨_,s27,p27,?_,?_,by simpa only [List.cons_append,List.nil_append] using (by simpa only [List.cons_append,List.nil_append] using fragmentAppend w22 (fragmentAppend w23 (fragmentAppend w24 (fragmentAppend w25 w26))))⟩
    · rw [getAluSame _ _ _ (by decide),getAluSame _ _ _ (by decide),
        getAluOther _ _ _ _ (by decide),getBranch,k];rfl
    · exact (getAluOther _ _ _ _ (by decide)).trans ((getAluOther _ _ _ _ (by decide)).trans base)


def finalTrace (e : Env) (ref : Lantern.Reference.Memory) (a : Args) :=
  [readEvent e 27 (a.timeView+56), quietEvent e 28, quietEvent e 29, quietEvent e 30] ++
    if high ref a = 0 then [] else [quietEvent e 31]

theorem shifted (he : Entry ref a) (ha : admitted e ref a) (p27 : At a.preset e b s 27) :
    ∃ n t, At a.preset e n t 30 ∧ get t 5 = high ref a ∧
      get t 6 = finalWord ref a <<< SeenFloors.shift a.preset ∧ get t 28 = get s 28 ∧
      get t 7 = get s 7 ∧ Fragment e b s n t
        [readEvent e 27 (a.timeView+56),quietEvent e 28,quietEvent e 29] := by
  let s28 := aluCpu s (BitVec.ofNat 5 5) (addr (u64At ref (a.timeView+56)))
  obtain ⟨b28,p28,w27⟩ := loadWord he ha (i := ⟨27,by decide⟩) p27 5 56 56 rfl rfl
    (by decide) (by decide) (fun _ => readFinal he) (by decide)
  have word28 : get s28 5 = finalWord ref a := getAluSame _ _ _ (by decide)
  have r28 : Retired e.canRead b28 s28 4 (atIns a.preset 28) := by
    cases a.preset
    · exact retireSll _ _ p28.core.agrees p28.core.board 6 5 5
    · exact retireSll _ _ p28.core.agrees p28.core.board 6 5 3
  let s29 := aluCpu s28 6 (finalWord ref a <<< SeenFloors.shift a.preset)
  have sem28 : cpuStep s28 (atIns a.preset 28) = s29 := by
    unfold s29
    rw [← word28]
    cases a.preset <;> rfl
  obtain ⟨b29,p29,w28⟩ := liftALU (i := ⟨28,by decide⟩) p28 r28
    (by cases a.preset <;> rfl) (by cases a.preset <;> rfl) 6 _ (by decide) sem28
  have word29 : get s29 5 = finalWord ref a :=
    (getAluOther _ _ _ _ (by decide)).trans word28
  have r29 : Retired e.canRead b29 s29 4 (atIns a.preset 29) := by
    cases a.preset
    · exact retireSrl _ _ p29.core.agrees p29.core.board 5 5 59
    · exact retireSrl _ _ p29.core.agrees p29.core.board 5 5 61
  let s30 := aluCpu s29 5 (high ref a)
  have sem29 : cpuStep s29 (atIns a.preset 29) = s30 := by
    unfold s30
    unfold high;rw [← word29]
    cases a.preset <;> rfl
  obtain ⟨b30,p30,w29⟩ := liftALU (i := ⟨29,by decide⟩) p29 r29
    (by cases a.preset <;> rfl) (by cases a.preset <;> rfl) 5 _ (by decide) sem29
  change At a.preset e b30 s30 30 at p30
  have keep (r : Reg) (x : r ≠ 5) (y : r ≠ 6) : get s30 r = get s r :=
    (getAluOther _ _ _ _ x).trans ((getAluOther _ _ _ _ y).trans (getAluOther _ _ _ _ x))
  refine ⟨_,s30,p30,getAluSame s29 5 (high ref a) (by decide),?_,
    keep _ (by decide) (by decide),keep _ (by decide) (by decide),?_⟩
  · exact (getAluOther s29 6 5 (high ref a) (by decide)).trans (getAluSame s28 6 _ (by decide))
  · exact fragmentAppend w27 (fragmentAppend w28 w29)

private theorem saturate {p : Preset} {b30 : SailMachine} {s30 : CPU}
    (p30 : At p e b30 s30 30) (hiWord lowWord : Addr)
    (eq : get s30 5 = get s30 0 ↔ hiWord = 0) (low : get s30 6 = lowWord) :
    ∃ n t, At p e n t 32 ∧ get t 6 = (if hiWord = 0 then lowWord else -1) ∧
      get t 28 = get s30 28 ∧ get t 7 = get s30 7 ∧ Fragment e b30 s30 n t
        ([quietEvent e 30] ++ if hiWord = 0 then [] else [quietEvent e 31]) := by
  by_cases z : hiWord = 0
  · rw [ite_eq_left z,ite_eq_left z]
    let s32 := {s30 with pc := pcAt e 32}
    have taken : (get s30 5 = get s30 0) := by exact eq.mpr z
    have sem : cpuStep s30 (atIns p 30) = s32 := by
      change branchCpu s30 (p := get s30 5 = get s30 0) 8 = _
      unfold branchCpu
      rw [ite_eq_left taken,show (8 : BitVec 13).signExtend 64 = (8 : Addr) by decide,
        displace p30.pc 8 (by decide : addr (4*30) + 8 = addr (4*32))]
    obtain ⟨b32,p32,w30⟩ := liftJump (i := ⟨30,by decide⟩) p30
      (retireBeq _ _ p30.core.agrees p30.core.board 5 0 8 (by decide)
        (Even (i := ⟨30,by decide⟩) p30)) rfl rfl sem
    refine ⟨_,s32,p32,?_,rfl,rfl,?_⟩
    · exact low
    · simpa only [List.cons_append,List.nil_append] using (w30)
  · rw [ite_eq_right z,ite_eq_right z]
    let s31 := {s30 with pc := pcAt e 31}
    have taken : ¬(get s30 5 = get s30 0) := by exact fun h => z (eq.mp h)
    have sem : cpuStep s30 (atIns p 30) = s31 := by
      change branchCpu s30 (p := get s30 5 = get s30 0) 8 = _
      unfold branchCpu
      rw [ite_eq_right taken,increment p30.pc]
    obtain ⟨b31,p31,w30⟩ := liftJump (i := ⟨30,by decide⟩) p30
      (retireBeq _ _ p30.core.agrees p30.core.board 5 0 8 (by decide)
        (Even (i := ⟨30,by decide⟩) p30)) rfl rfl sem
    let s32 := aluCpu s31 6 (-1)
    obtain ⟨b32,p32,w31⟩ := liftALU (i := ⟨31,by decide⟩) p31
      (retireAddi _ _ p31.core.agrees p31.core.board 6 0 (-1)) rfl rfl 6 _ (by decide)
      (show cpuStep s31 (atIns p 31) = s32 from by
        change aluCpu s31 6 (0 + (-1 : BitVec 12).signExtend 64) = _
        rw [show (0 : Addr) + (-1 : BitVec 12).signExtend 64 = (-1 : Addr) by decide])
    refine ⟨_,s32,p32,getAluSame _ _ _ (by decide),?_,?_,?_⟩
    · exact getAluOther s31 28 6 (-1) (by decide)
    · exact getAluOther s31 7 6 (-1) (by decide)
    · simpa only [List.cons_append,List.nil_append] using (fragmentAppend w30 w31)

theorem finalPart (he : Entry ref a) (ha : admitted e ref a) (p27 : At a.preset e b s 27) :
    ∃ n t, At a.preset e n t 32 ∧ get t 6 = addr (finalized ref a) ∧
      get t 28 = get s 28 ∧ get t 7 = get s 7 ∧ Fragment e b s n t (finalTrace e ref a) := by
  obtain ⟨b30,s30,p30,hi,low,k28,k7,pre⟩ := shifted he ha p27
  have eq : get s30 5 = get s30 0 ↔ high ref a = 0 := by rw [hi];rfl
  unfold finalTrace
  rw [← finalEq]
  obtain ⟨n,t,pos,f,k,l,w⟩ := saturate p30 _ _ eq low
  refine ⟨n,t,pos,f,k.trans k28,l.trans k7,?_⟩
  simpa only [List.cons_append,List.nil_append] using fragmentAppend pre w

def prefixTrace (e : Env) (ref : Lantern.Reference.Memory) (a : Args) :=
  bodyTrace e ref a ++ syncTrace e ref a ++ epochTrace e ref a ++ finalTrace e ref a

theorem prepare (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At a.preset e n t 32 ∧ get t 28 = addr (firstEpoch ref a) ∧
      get t 7 = addr (firstSync ref a) ∧ get t 6 = addr (finalized ref a) ∧
      Fragment e e.sail e.cpu n t (prefixTrace e ref a) := by
  obtain ⟨_,_,p,val,pre⟩ := executeBody e ref a he ha
  obtain ⟨_,_,q,sl,sync,w⟩ := syncPart p val
  obtain ⟨_,_,r,ep,k,u⟩ := epochPart q sl
  obtain ⟨n,t,h,f,k1,k2,z⟩ := finalPart he ha r
  exact ⟨n,t,h,k1.trans ep,k2.trans (k.trans sync),f,fragmentAppend (fragmentAppend (fragmentAppend pre w) u) z⟩


open Lantern.Proofs.SeenFloors

private structure Post (a : Args) (e : Env) (m : SailMachine) (s : CPU) (i : Nat) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  sys : SystemRegistersAgree e.sail m
  placed : Placed a.preset e.canRead e.base s.mem
  keptReg : ∀ r, kept r → s.reg r = e.cpu.reg r
  pc : s.pc = pcAt e i

def written (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, get e.cpu 2, [⟨true, addr p, 8⟩], none⟩

private theorem saveWord (he : Entry ref a) (ha : admitted e ref a) {i : Fin 37}
    (pos : Post a e b s i.val) (src : Reg) (d : Nat) (imm : BitVec 12)
    (op : atIns a.preset i.val = store src imm) (eq : imm.signExtend 64 = addr d)
    (le : d + 8 ≤ 24) (al : d % 8 = 0) (value : Nat) (lt : value < 2^64)
    (val : get s src = addr value) :
    ∃ n t, Post a e n t (i.val+1) ∧ t.reg = s.reg ∧ Store s.mem t.mem (a.out+d) value ∧
      Fragment e b s n t [written e i.val (a.out+d)] := by
  have fit := outFit he le
  have pointer : s.reg 11 = addr a.out :=
    (pos.keptReg 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))
  have loc : s.reg 11 + imm.signExtend 64 = addr (a.out+d) := by
    rw [eq,pointer];exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 11 + imm.signExtend 64) 8 := by
    rw [eq,pointer];exact ha.2.2.2.offset le
  have hal : (s.reg 11 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [loc];exact alignedWord _ _ fit he.outAligned al
  have retired : Retired e.canRead b s 4 (atIns a.preset i.val) := by
    rw [op];exact retire_store_8 b s pos.agrees pos.board 4 src 11 imm win hal
  obtain ⟨n,run,board,ag,sys⟩ := retired
  have step := stepAtState (i := i) pos.agrees pos.board pos.placed pos.pc run
  let t := {cpuAdvance s 4 with mem := store64Mem s.mem (addr (a.out+d)) (addr value)}
  have sem : cpuStep s (atIns a.preset i.val) = t := by
    rw [op]
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11 + imm.signExtend 64) (get s src)} = _
    rw [loc,val]
  rw [sem] at ag
  have st : Store s.mem t.mem (a.out+d) value :=
    ⟨⟨lt,(u64At_store64Mem _ _ _ fit).trans (Nat.mod_eq_of_lt lt)⟩,store64Mem_outside _ _ _ fit⟩
  have placed : Placed a.preset e.canRead e.base t.mem := by
    refine ⟨pos.placed.window,pos.placed.aligned,?_,pos.placed.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      unfold image Within
      rw [pcNat pos.placed hj,ha.1.size];omega
    exact (st.outside _ (fun hw => ha.2.1.dataApart _ (inOut le _ hw) hi)).trans (pos.placed.loaded j hj)
  refine ⟨n,t,⟨board,ag,pos.sys.trans sys,placed,pos.keptReg,increment pos.pc⟩,rfl,st,?_⟩
  have ev : (⟨s.pc,s.reg 2,accesses s (atIns a.preset i.val),none⟩ : Event) = written e i.val (a.out+d) := by
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc,pos.keptReg _ (by decide),?_,rfl⟩
    rw [op];change [DataAccess.mk true (s.reg 11 + imm.signExtend 64) 8] = _
    rw [loc]
  intro f out tail walk
  rw [← ev]
  exact .step (by rw [op];rfl) step sem.symm ag walk

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e m a ++ [written e 32 a.out,written e 33 (a.out+8),written e 34 (a.out+16),
    quietEvent e 35,quietEvent e 36]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : machine.returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨b32,s32,pos,ep,sy,fin,pre⟩ := prepare he ha
  have p32 : Post a e b32 s32 32 :=
    ⟨pos.core.board,pos.core.agrees,pos.core.sys,pos.core.placed,pos.core.keptReg,pos.pc⟩
  obtain ⟨l,g,h⟩ := floorBounds m a
  obtain ⟨b33,s33,p33,k33,x,w32⟩ := saveWord he ha (i := ⟨32,by decide⟩) p32
    28 0 0 rfl rfl (by decide) (by decide) _ l ep
  obtain ⟨b34,s34,p34,k34,y,w33⟩ := saveWord he ha (i := ⟨33,by decide⟩) p33
    7 8 8 rfl rfl (by decide) (by decide) _ g (by unfold get;rw [k33];exact sy)
  obtain ⟨b35,s35,p35,k35,z,w34⟩ := saveWord he ha (i := ⟨34,by decide⟩) p34
    6 16 16 rfl rfl (by decide) (by decide) _ h (by unfold get;rw [k34,k33];exact fin)
  have ok := publishAll he (fun q _ => (pos.core.imageMemory q).trans (ha.2.1.memory q)) x y z
  have storeWalk := fragmentAppend w32 (fragmentAppend w33 w34)
  obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
    retireAddi b35 s35 p35.agrees p35.board 10 0 0
  let before := aluCpu s35 10 0
  have statusCPU : cpuStep s35 (atIns a.preset 35) = before := rfl
  have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
  have statusWalk := stepAtState (i := ⟨35, by decide⟩) p35.agrees p35.board p35.placed p35.pc beforeRetire
  have p36 : before.pc = pcAt e 36 := by
    change (cpuPut (cpuAdvance s35 4) 10 0).pc = _
    rw [cpuPut_pc]
    exact increment p35.pc
  have nextPlaced : Placed a.preset e.canRead e.base before.mem := by
    simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p35.placed
  have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
    have different : r ≠ 10 := by
      intro h
      subst r
      exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
    exact (getAluOther s35 r 10 0 different).trans (p35.keptReg r (Or.inr (Or.inr (Or.inl hr))))
  have link : before.reg 1 = e.cpu.reg 1 :=
    (getAluOther s35 1 10 0 (by decide)).trans (p35.keptReg 1 (by decide))
  have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
  obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
    retireReturn beforeSail before nextAgree beforeBoard aligned
  have lastWalk := stepAtState (i := ⟨36, by decide⟩) nextAgree beforeBoard nextPlaced p36 lastRetire
  let final : Final := ⟨lastSail, cpuStep before returnInst⟩

  have ev35 : (⟨s35.pc,s35.reg 2,accesses s35 (atIns a.preset 35),none⟩ : Event) =
      quietEvent e 35 := Event.mk.injEq .. |>.mpr ⟨p35.pc,p35.keptReg _ (by decide),rfl,rfl⟩
  have ev36 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
      quietEvent e 36 := Event.mk.injEq .. |>.mpr ⟨p36,kept 2 (by decide),rfl,rfl⟩
  have last : SailWalk e.canRead b35 s35 final.sail final.cpu [quietEvent e 35,quietEvent e 36] := by
    rw [← ev35,← ev36]
    exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
  have status : final.cpu.reg 10 = 0 := getAluSame s35 10 0 (by decide)
  have mem : final.cpu.mem = s35.mem := by
    change (cpuPut (cpuAdvance s35 4) 10 0).mem = _
    rw [cpuPut_mem,cpuAdvance_mem]
  refine ⟨⟨final,pre _ _ _ (storeWalk _ _ _ last),?_,by rw [status,mem];exact ok.1,mem.symm ▸ ok.2⟩⟩
  refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
      have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
        intro n hn
        simp [lp64dPreservedRegs] at hn
        omega
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p35.sys.trans (statusSys.trans lastSys)⟩
  change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
  rw [lantern_db_size.evenMask _ aligned, link]
end Lantern.Proofs.RISCV64.lantern_seen_floors
