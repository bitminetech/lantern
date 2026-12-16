import LanternProofs.X86_64.ValidatorReward.RootRun

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

theorem step_mov_reg_mem_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hea : ea.lock = false := by rfl) :
    let s' := X86.step ⟨.mov .q (.reg r) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_mem .q r ea (s := s) (len := len) (by simp [Live, hlive]) hea
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ r g hg.symm]

theorem step_mov_reg_imm_q (r : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = v ∧ (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .q r v (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ r g hg.symm]

theorem step_add_reg_reg_q (r r' : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_reg .q r r' (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, by simp [Flags.add, Flags.fromResult], ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ r g hg.symm]

theorem step_shl_reg_7_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.shift .shl .q (.reg r) (.imm8 7#8), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = (s.regs.get r) <<< 7 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hc : Flags.shiftCount .q 7#8 = 7 := by decide
  have hne : Flags.shiftCount .q 7#8 ≠ 0 := by rw [hc]; decide
  have hstep := step_shift_reg_nonzero .shl .q r 7#8 (s := s) (len := len) (by simp [Live, hlive]) hne
  rw [hstep]
  dsimp only
  rw [hc]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · unfold Flags.shiftFlags; simp [Flags.fromResult]
  · simp [Value.writeView_q, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

theorem c_step_shr_q_nz (s : Cpu) (r : GPR) (c : BitVec 8) (len : Nat)
    (hlive : s.ms = none) (hc_nz : c.toNat % 64 ≠ 0) :
    let s' := X86.step ⟨.shift .shr .q (.reg r) (.imm8 c), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r >>> (c.toNat % 64) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hcnt : Flags.shiftCount .q c ≠ 0 := by
    simpa [Flags.shiftCount, Size.bits] using hc_nz
  have hstep := step_shift_reg_nonzero .shr .q r c (s := s) (len := len) (by simp [Live, hlive]) hcnt
  rw [hstep]
  dsimp only
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, getReg_q, Flags.shiftCount]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]
theorem step_div_rcx (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let s' := X86.step divide s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .rcx) = s.regs.get .rcx := by
    simp [Cpu.readOperand, getReg_q]
  have hcnz : (s.regs.get .rcx).toNat ≠ 0 := by
    intro h0; apply hrcx; apply BitVec.eq_of_toNat_eq; simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .rcx).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step divide s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, hstop, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

theorem imulPair_q_of_small (k c : Nat) (hk : k < 2 ^ 63) (hc : c < 2 ^ 63) :
    (Value.imulPair .q (BitVec.ofNat 64 k) (BitVec.ofNat 64 c)).1 = BitVec.ofNat 64 (k * c) := by
  have hklt : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hclt : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmk : Value.msb .q (BitVec.ofNat 64 k) = false := by
    unfold Value.msb Size.signBit
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat, hklt]
    exact Nat.testBit_lt_two_pow hk
  have hmc : Value.msb .q (BitVec.ofNat 64 c) = false := by
    unfold Value.msb Size.signBit
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat, hclt]
    exact Nat.testBit_lt_two_pow hc
  simp only [Value.imulPair, Value.sval, uval_q, hmk, hmc, hklt, hclt, Size.bits, Bool.false_eq_true,
    ↓reduceIte]
  have hmul : (k : Int) * (c : Int) = ((k * c : Nat) : Int) := by simp [Int.natCast_mul]
  rw [hmul, show (2 : Int) ^ (2 * 64) = ((2 ^ 128 : Nat) : Int) from by decide,
    ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]


theorem step_factor (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step factor s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (Value.imulPair .q (s.regs.get .rax) 64#64).1 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .rax (.reg .rax) (some 64) (len := 4) hlive rfl rfl
  dsimp only [factor]
  rw [h]
  refine ⟨hlive, rfl, rfl, by simp [Flags.mulFlags], ?_, ?_⟩
  · simp [Cpu.readOperand, getReg_q, Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

theorem step_product (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step multiply s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 6#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (Value.imulPair .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsp + 24#64))).1 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .rax (.mem {base:=some .rsp,disp:=24}) none (len := 6) hlive rfl rfl
  dsimp only [multiply]
  rw [h]
  refine ⟨hlive, rfl, rfl, by simp [Flags.mulFlags], ?_, ?_⟩
  · simp [Cpu.readOperand,Ea.addr,Ea.offset,Cpu.readMem,getReg_q, Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]


def word (e : Contract.Env) (i : Nat) (x : Instr) := (e.base + addr i,x)

theorem advance (h : Layout e a l) (v : Valid e m a) {i : Nat} (r : Ready e l s i)
    {x : Instr} {d : GPR} {z : Val} {rd : List Val}
    (hd : instrAt l.k l.preset (disp e l) (rootDisp e l) i = some x)
    (fit : i+x.len ≤ len l.k) (dest : d ∉ sysvCalleeSaved) (sp : GPR.rsp ≠ d)
    (read : dataBytes viewer false [(s,x)] = rd)
    (write : dataBytes viewer true [(s,x)] = [])
    (noCall : calls e [(s,x)] = [])
    (step : let t := X86.step x s
            t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + addr x.len ∧ t.flags.df = s.flags.df ∧
            t.regs.get d = z ∧ (∀ g, g ≠ d → t.regs.get g = s.regs.get g)) :
    ∃ t, Ready e l t (i+x.len) ∧ Chunk e viewer s t [word e i x] rd [] [] ∧
      t.mem = s.mem ∧ t.regs.get d = z ∧ ∀ g, g ≠ d → t.regs.get g = s.regs.get g := by
  obtain ⟨live,mem,pc,df,val,reg⟩ := step
  refine ⟨_,⟨live,?_,(reg _ sp).trans r.sp,df.trans r.df,keep dest r.saved reg,mem.symm ▸ r.clean⟩,
    single h v r.clean r.ip hd fit r.live rfl (depthLocal h r.sp) rd [] [] read write noCall,mem,val,reg⟩
  rw [pc,r.ip,BitVec.add_assoc,BitVec.ofNat_add]

theorem memRead (h : Layout e a l) (v : Valid e m a) {i : Nat} (r : Ready e l s i)
    {ea : Ea} {d : GPR} {k : Nat} {b : Val}
    (hd : instrAt l.k l.preset (disp e l) (rootDisp e l) i =
      some ⟨.mov .q (.reg d) (.mem ea),k⟩)
    (fit : i+k ≤ len l.k) (dest : d ∉ sysvCalleeSaved) (sp : GPR.rsp ≠ d)
    (lock : ea.lock = false) (ad : ea.addr s (s.rip + addr k) = b) :
    ∃ t, Ready e l t (i+k) ∧ Chunk e viewer s t [word e i ⟨.mov .q (.reg d) (.mem ea),k⟩]
      (visible viewer b) [] [] ∧ t.mem = s.mem ∧ t.regs.get d = s.mem.readSize .q b ∧
      ∀ g, g ≠ d → t.regs.get g = s.regs.get g := by
  have step := step_mov_reg_mem_q d ea k s r.live lock
  rw [ad] at step
  refine advance h v r hd fit dest sp ?_ ?_ rfl step
  · apply visibleOne
    simp only [accessOf,dataAccesses,operandAccess]
    rw [← ad];rfl
  · rfl

end Lantern.Proofs.X86_64.ValidatorReward
