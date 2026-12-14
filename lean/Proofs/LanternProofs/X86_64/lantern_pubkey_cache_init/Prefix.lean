import LanternProofs.X86_64.lantern_pubkey_cache_init.Replay

namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def firstTrace (e : Env) (p : Preset) : List (Val × Instr) :=
  [(e.base, countLoad), (e.base + addr 3, limitLoad p),
   (e.base + addr 13, cmpLimit), (e.base + addr 16, jumpOverflow)]

def extentTrace (e : Env) (p : Preset) : List (Val × Instr) :=
  [(e.base + addr 18, multiply), (e.base + addr 25, addFixed p), (e.base + addr 31, extentLoad),
   (e.base + addr 34, cmpExtent), (e.base + addr 37, jumpShort)]

def readAccess (base : Nat) : DataAccess := ⟨false, addr base, 8⟩

structure PrefixState (e : Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  mem : s.mem = e.cpu.mem
  frame : Frame e s
  validators : s.regs.get .rcx = addr (u64At m a.validators)
  cache : s.regs.get .rsi = addr a.cache

theorem Frame.savedRax {g : GPR} (hg : g ∈ sysvCalleeSaved) : .rax ≠ g := by
  intro he
  subst g
  simp [sysvCalleeSaved] at hg

theorem Frame.savedRcx {g : GPR} (hg : g ∈ sysvCalleeSaved) : .rcx ≠ g := by
  intro he
  subst g
  simp [sysvCalleeSaved] at hg

theorem Frame.savedRdx {g : GPR} (hg : g ∈ sysvCalleeSaved) : .rdx ≠ g := by
  intro he
  subst g
  simp [sysvCalleeSaved] at hg

theorem toNatAddr {n : Nat} (hn : n < 2 ^ 64) : (addr n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem firstPrefix {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : Entry m a) :
    ∃ t, Run e.fetch e.cpu (firstTrace e a.preset) t ∧ PrefixState e m a t ∧
      t.rip = e.base + (if maxValidators a.preset < u64At m a.validators then 121 else 18) ∧
      accessList (observe e.cpu ((firstTrace e a.preset).map Prod.snd)) = [readAccess a.validators] ∧
      ∀ y ∈ observe e.cpu ((firstTrace e a.preset).map Prod.snd),
        y.1.regs.get .rsp = e.cpu.regs.get .rsp := by
  let cpu := e.cpu
  let n := u64At m a.validators
  let maximum := maxValidators a.preset
  let t1 := next (put cpu .rcx (addr n)) 3
  let t2 := next (put t1 .rdx (addr maximum)) 10
  let t3 := next {t2 with flags := Flags.sub .q (addr n) (addr maximum) t2.flags} 3
  let t := next t3 (if maximum < n then 105 else 2)
  have hrdi : cpu.regs.get .rdi = addr a.validators := ha.2.argValues 0 (by change 0 < 2; decide)
  have hrsi : cpu.regs.get .rsi = addr a.cache := ha.2.argValues 1 (by change 1 < 2; decide)
  have readCount := readSize_q_eq_ofNat_u64At cpu.mem m a.validators ha.2.memory he.validatorsFit
  have hcode := ha.2.loaded
  rw [ha.1.loaded] at hcode
  have hp0 : cpu.rip = e.base + addr 0 := by rw [ha.2.pc, ha.1.entryOffset]
  have hp1 : t1.rip = e.base + addr 3 := by change cpu.rip + 3 = _; rw [hp0, BitVec.add_assoc]; rfl
  have hp2 : t2.rip = e.base + addr 13 := by change t1.rip + 10 = _; rw [hp1, BitVec.add_assoc]; rfl
  have hp3 : t3.rip = e.base + addr 16 := by change t2.rip + 3 = _; rw [hp2, BitVec.add_assoc]; rfl
  have he1 : step countLoad cpu = t1 := by
    rw [stepRead cpu ha.2.live .rcx .rdi 3, hrdi, readCount]
    rfl
  have he2 : step (limitLoad a.preset) t1 = t2 :=
    stepImm t1 (show Live t1 from ha.2.live) .rdx (addr maximum) 10
  have he3 : step cmpLimit t2 = t3 := by
    rw [stepCmp t2 (show Live t2 from ha.2.live) .rcx .rdx]
    change next {t2 with flags := Flags.sub .q ((cpu.regs.set .rcx (addr n)).set .rdx
      (addr maximum) |>.get .rcx) ((cpu.regs.set .rcx (addr n)).set .rdx
      (addr maximum) |>.get .rdx) t2.flags} 3 = _
    rw [regs_set_ne _ _ _ (by intro h; cases h) _, regs_set_same, regs_set_same]
  have hpc : canonical (t3.rip + 2 + 103) = true := by
    rw [hp3, BitVec.add_assoc, BitVec.add_assoc]
    exact bytesLoaded_canonical_at hcode 121 (by rw [imageSize]; decide)
  have he4 : step jumpOverflow t3 = t := by
    rw [stepJump t3 (show Live t3 from ha.2.live) .a 103 hpc]
    change next t3 (if Cc.a.eval (Flags.sub .q (addr n) (addr maximum) t2.flags)
      then 2 + 103 else 2) = _
    rw [lantern_pubkey_cache_size.above, toNatAddr (PubkeyCacheSize.u64At_lt _ _),
      toNatAddr (lantern_pubkey_cache_size.max_lt_word _)]
    rw [show (2 : Val) + 103 = 105 by decide]
    change next t3 (if decide (maximum < n) = true then 105 else 2) = _
    by_cases h : maximum < n <;> simp only [t, h, decide_true, decide_false, Bool.false_eq_true,
      ite_true, ite_false]
  have hrun : Run e.fetch cpu (firstTrace e a.preset) t := by
    have first : Run e.fetch cpu
        [(e.base + addr 0, countLoad), (e.base + addr 3, limitLoad a.preset),
         (e.base + addr 13, cmpLimit), (e.base + addr 16, jumpOverflow)] t := by
      refine runAt ha.1 ha.2.live hcode hp0 (by cases a.preset <;> rfl) (by decide) he1 ?_
      refine runAt ha.1 ha.2.live hcode hp1 (by cases a.preset <;> rfl) (by change 3 + 10 ≤ 133; decide) he2 ?_
      refine runAt ha.1 ha.2.live hcode hp2 (by cases a.preset <;> rfl) (by decide) he3 ?_
      exact runAt ha.1 ha.2.live hcode hp3 (by cases a.preset <;> rfl) (by decide) he4 (.nil t)
    simpa only [firstTrace, show addr 0 = 0#64 by rfl, BitVec.add_zero] using first
  refine ⟨t, hrun, ⟨rfl, ⟨ha.2.live, rfl, ha.2.direction, ?_, rfl⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg
    change ((cpu.regs.set .rcx (addr n)).set .rdx (addr maximum)).get g = _
    rw [regs_set_ne _ _ _ (Frame.savedRdx hg) _, regs_set_ne _ _ _ (Frame.savedRcx hg) _]
  · change ((cpu.regs.set .rcx (addr n)).set .rdx (addr maximum)).get .rcx = _
    rw [regs_set_ne _ _ _ (by intro h; cases h) _, regs_set_same]
  · exact hrsi
  · change t3.rip + (if maximum < n then 105 else 2) = _
    rw [hp3]
    by_cases h : maximum < n
    · rw [ite_eq_left h, ite_eq_left h, BitVec.add_assoc]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, BitVec.add_assoc]
      rfl
  · change accessList (observe cpu ((firstTrace e a.preset).map Prod.snd)) = _
    simp only [firstTrace, List.map_cons, List.map_nil, observe, he1, he2, he3, he4]
    simp [accessList, accessOf, dataAccesses, operandAccess, countLoad, limitLoad, cmpLimit,
      jumpOverflow, atReg, Ea.addr, Ea.offset, hrdi, readAccess, Size.bytes, Size.bits]
  · intro y hy
    change y ∈ observe cpu ((firstTrace e a.preset).map Prod.snd) at hy
    simp only [firstTrace, List.map_cons, List.map_nil, observe, he1, he2, he3, he4,
      List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> rfl

theorem extentPrefix {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (he : Entry m a) (hs : PrefixState e m a s)
    (hn : u64At m a.validators ≤ maxValidators a.preset) (hstart : s.rip = e.base + addr 18) :
    ∃ t, Run e.fetch s (extentTrace e a.preset) t ∧ PrefixState e m a t ∧
      t.rip = e.base + (if a.extent < exactSize a.preset (u64At m a.validators) then 127 else 39) ∧
      accessList (observe s ((extentTrace e a.preset).map Prod.snd)) = [readAccess a.cache] ∧
      ∀ y ∈ observe s ((extentTrace e a.preset).map Prod.snd),
        y.1.regs.get .rsp = e.cpu.regs.get .rsp := by
  let n := u64At m a.validators
  let exactBytes := exactSize a.preset n
  let t1 := next {put s .rax (addr (n * 152)) with
    flags := Flags.mulFlags (Value.imulOverflow .q (addr n) 152)
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 4}} 7
  let t2 := next {put t1 .rax (addr exactBytes) with
    flags := Flags.add .q (addr (n * 152)) (addr (fixedBytes a.preset)) t1.flags} 6
  let t3 := next (put t2 .rdx (addr a.extent)) 3
  let t4 := next {t3 with flags := Flags.sub .q (addr a.extent) (addr exactBytes) t3.flags} 3
  let t := next t4 (if a.extent < exactBytes then 90 else 2)
  have hcode := ha.2.loaded
  rw [ha.1.loaded] at hcode
  have hload : bytesLoaded (presetBytes a.preset) e.base s.mem := hs.mem.symm ▸ hcode
  have hfit : Fits a.cache 8 := by
    have fc := he.cacheFit
    have hc := he.headerFit
    unfold Fits at *
    omega
  have hread := readSize_q_eq_ofNat_u64At e.cpu.mem m a.cache ha.2.memory hfit
  rw [he.extentWord] at hread
  have hsize := (PubkeyCacheSize.exactSize_lt_iff a.preset n).2 hn
  have hcap : a.extent < 2 ^ 64 := by
    rw [← he.extentWord]
    exact PubkeyCacheSize.u64At_lt _ _
  have he1 : step multiply s = t1 :=
    stepMultiply s n hs.frame.live hs.validators
      (Nat.lt_of_le_of_lt hn (lantern_pubkey_cache_size.max_lt_sign _))
  have hr1 : t1.regs.get .rax = addr (n * 152) := by
    change (s.regs.set .rax (addr (n * 152))).get .rax = _
    exact regs_set_same _ _ _
  have he2 : step (addFixed a.preset) t1 = t2 := by
    rw [addFixed, lantern_pubkey_cache_size.stepAdd t1 .rax _ 6 (show Live t1 from hs.frame.live), hr1]
    have hsum : addr (n * 152) + addr (fixedBytes a.preset) = addr exactBytes := by
      rw [← BitVec.ofNat_add]
      congr 1
      unfold exactBytes exactSize
      change n * 152 + fixedBytes a.preset = fixedBytes a.preset + 152 * n
      rw [Nat.add_comm, Nat.mul_comm n]
    rw [hsum]
    rfl
  have he3 : step extentLoad t2 = t3 := by
    have htmem : t2.mem = e.cpu.mem := hs.mem
    have htrsi : t2.regs.get .rsi = addr a.cache := by
      change ((s.regs.set .rax (addr (n * 152))).set .rax (addr exactBytes)).get .rsi = _
      rw [regs_set_ne _ _ _ (by intro h; cases h) _, regs_set_ne _ _ _ (by intro h; cases h) _]
      exact hs.cache
    rw [stepRead t2 (show Live t2 from hs.frame.live) .rdx .rsi 3, htrsi, htmem, hread,
      show addr 3 = 3#64 by rfl]
    rfl
  have he4 : step cmpExtent t3 = t4 := by
    rw [stepCmp t3 (show Live t3 from hs.frame.live) .rdx .rax]
    have hdx : t3.regs.get .rdx = addr a.extent := by
      change (t2.regs.set .rdx (addr a.extent)).get .rdx = _
      exact regs_set_same _ _ _
    have hax : t3.regs.get .rax = addr exactBytes := by
      change ((t1.regs.set .rax (addr exactBytes)).set .rdx (addr a.extent)).get .rax = _
      rw [regs_set_ne _ _ _ (by intro h; cases h) _, regs_set_same]
    rw [hdx, hax]
  have hp1 : t1.rip = e.base + addr 25 := by change s.rip + 7 = _; rw [hstart, BitVec.add_assoc]; rfl
  have hp2 : t2.rip = e.base + addr 31 := by change t1.rip + 6 = _; rw [hp1, BitVec.add_assoc]; rfl
  have hp3 : t3.rip = e.base + addr 34 := by change t2.rip + 3 = _; rw [hp2, BitVec.add_assoc]; rfl
  have hp4 : t4.rip = e.base + addr 37 := by change t3.rip + 3 = _; rw [hp3, BitVec.add_assoc]; rfl
  have hcanonical : canonical (t4.rip + 2 + 88) = true := by
    rw [hp4, BitVec.add_assoc, BitVec.add_assoc]
    exact bytesLoaded_canonical_at hload 127 (by rw [imageSize]; decide)
  have he5 : step jumpShort t4 = t := by
    rw [stepJump t4 (show Live t4 from hs.frame.live) .b 88 hcanonical]
    change next t4 (if Cc.b.eval (Flags.sub .q (addr a.extent) (addr exactBytes) t3.flags)
      then 2 + 88 else 2) = _
    rw [below, toNatAddr hcap, toNatAddr hsize, show (2 : Val) + 88 = 90 by decide]
    change next t4 (if decide (a.extent < exactBytes) = true then 90 else 2) = _
    by_cases h : a.extent < exactBytes <;> simp only [t, h, decide_true, decide_false,
      Bool.false_eq_true, ite_true, ite_false]
  have hrun : Run e.fetch s (extentTrace e a.preset) t := by
    refine runAt ha.1 hs.frame.live hload hstart (by cases a.preset <;> rfl) (by decide) he1 ?_
    refine runAt ha.1 hs.frame.live hload hp1 (by cases a.preset <;> rfl) (by change 25 + 6 ≤ 133; decide) he2 ?_
    refine runAt ha.1 hs.frame.live hload hp2 (by cases a.preset <;> rfl) (by decide) he3 ?_
    refine runAt ha.1 hs.frame.live hload hp3 (by cases a.preset <;> rfl) (by decide) he4 ?_
    exact runAt ha.1 hs.frame.live hload hp4 (by cases a.preset <;> rfl) (by decide) he5 (.nil t)
  have noWritten {g : GPR} (hx : .rax ≠ g) (hy : .rdx ≠ g) :
      t.regs.get g = s.regs.get g := by
    change (((s.regs.set .rax (addr (n * 152))).set .rax (addr exactBytes)).set
      .rdx (addr a.extent)).get g = _
    rw [regs_set_ne _ _ _ hy _, regs_set_ne _ _ _ hx _, regs_set_ne _ _ _ hx _]
  have hrsp : t.regs.get .rsp = e.cpu.regs.get .rsp :=
    (noWritten (by intro h; cases h) (by intro h; cases h)).trans hs.frame.rsp
  have hrcx : t.regs.get .rcx = addr n :=
    (noWritten (by intro h; cases h) (by intro h; cases h)).trans hs.validators
  have hrsi : t.regs.get .rsi = addr a.cache :=
    (noWritten (by intro h; cases h) (by intro h; cases h)).trans hs.cache
  refine ⟨t, hrun, ⟨hs.mem, ⟨hs.frame.live, hrsp, hs.frame.df, ?_, hs.frame.floating⟩,
    hrcx, hrsi⟩, ?_, ?_, ?_⟩
  · intro g hg
    change (((s.regs.set .rax (addr (n * 152))).set .rax (addr exactBytes)).set
      .rdx (addr a.extent)).get g = _
    rw [regs_set_ne _ _ _ (Frame.savedRdx hg) _, regs_set_ne _ _ _ (Frame.savedRax hg) _,
      regs_set_ne _ _ _ (Frame.savedRax hg) _]
    exact hs.frame.saved _ hg
  · change t4.rip + (if a.extent < exactBytes then 90 else 2) = _
    rw [hp4]
    by_cases h : a.extent < exactBytes
    · rw [ite_eq_left h, ite_eq_left h, BitVec.add_assoc]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, BitVec.add_assoc]
      rfl
  · have hrsi' : t2.regs.get .rsi = addr a.cache := by
      change ((s.regs.set .rax (addr (n * 152))).set .rax (addr exactBytes)).get .rsi = _
      rw [regs_set_ne _ _ _ (by intro h; cases h) _, regs_set_ne _ _ _ (by intro h; cases h) _]
      exact hs.cache
    simp only [extentTrace, List.map_cons, List.map_nil, observe, he1, he2, he3, he4, he5]
    simp [accessList, accessOf, dataAccesses, operandAccess, multiply, addFixed, extentLoad,
      cmpExtent, jumpShort, atReg, Ea.addr, Ea.offset, hrsi', readAccess, Size.bytes, Size.bits]
  · intro y hy
    simp only [extentTrace, List.map_cons, List.map_nil, observe, he1, he2, he3, he4, he5,
      List.mem_cons, List.not_mem_nil, or_false] at hy
    have raxNotSP : GPR.rax ≠ .rsp := by intro h; cases h
    have rdxNotSP : GPR.rdx ≠ .rsp := by intro h; cases h
    have hold1 : t1.regs.get .rsp = e.cpu.regs.get .rsp := by
      change (s.regs.set .rax (addr (n * 152))).get .rsp = _
      rw [regs_set_ne _ _ _ raxNotSP _, hs.frame.rsp]
    have hold2 : t2.regs.get .rsp = e.cpu.regs.get .rsp := by
      change (t1.regs.set .rax (addr exactBytes)).get .rsp = _
      rw [regs_set_ne _ _ _ raxNotSP _, hold1]
    have hold3 : t3.regs.get .rsp = e.cpu.regs.get .rsp := by
      change (t2.regs.set .rdx (addr a.extent)).get .rsp = _
      rw [regs_set_ne _ _ _ rdxNotSP _, hold2]
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hs.frame.rsp
    · exact hold1
    · exact hold2
    · exact hold3
    · exact (show t4.regs.get .rsp = _ from hold3)

end Lantern.Proofs.X86_64.lantern_pubkey_cache_init
