import LanternProofs.RISCV64.lantern_pubkey_cache_init.Prefix

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Reference.PubkeyCacheSize (fixedBytes exactSize maxValidators)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open lantern_pubkey_cache_size (advanceAt sizeWord)

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def shortPC (p : Preset) (n extent : Nat) : Nat := if extent < exactSize p n then 160 else 68

def extentEvents (e : Env) (a : Args) : List Event :=
  [plain e 40, plain e 44, plain e 48, plain e 52, plain e 56, plain e 60 [⟨false, addr a.cache, 8⟩],
    plain e 64]

structure Extent (e : Env) (m : Reference.Memory) (a : Args) (p : Prefix e m a) where
  cur : Cursor e.canRead a.preset e.base (shortPC a.preset (u64At m a.validators) a.extent)
  unchanged : Unchanged e m cur.s
  count : cur.s.reg 5 = addr (u64At m a.validators)
  fixed : cur.s.reg 28 = addr (fixedBytes a.preset)
  steps : Segment p.cur cur (extentEvents e a)

theorem fixedEncoding (p : Preset) :
    ((fixedHi p ++ 0#12).signExtend 64 : Addr) + (fixedLo p).signExtend 64 = addr (fixedBytes p) := by
  cases p <;> decide

theorem replayExtent {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : Entry m a) (p : Prefix e m a) (bound : u64At m a.validators ≤ maxValidators a.preset) :
    Nonempty (Extent e m a p) := by
  let n := u64At m a.validators
  let f := fixedBytes a.preset
  let sz := exactSize a.preset n
  have hpc0 : overflowPC a.preset n = 40 := ite_eq_right (Nat.not_lt_of_ge bound)
  let c0 : Cursor e.canRead a.preset e.base 40 := p.cur.atIndex hpc0
  have eq0 : c0.s = p.cur.s := p.cur.atIndex_cpu hpc0
  have h0 : Unchanged e m c0.s := eq0.symm ▸ p.unchanged
  have count0 : c0.s.reg 5 = addr n := eq0.symm ▸ p.count
  obtain ⟨t1⟩ := takePut c0 ⟨10, by decide⟩ rfl (ins := addi 6 0 152) (by cases a.preset <;> rfl)
    6 152 (retireAddi _ _ c0.agree c0.board 6 0 152) rfl
  let c1 := t1.next
  have h1 := h0.put t1 (fun _ h => h.2.1)
  have count1 : c1.s.reg 5 = addr n := (t1.other (by decide : (5 : Reg) ≠ 6)).trans count0
  have stride1 : c1.s.reg 6 = 152 := t1.get (by decide)
  obtain ⟨t2⟩ := takePut c1 ⟨11, by decide⟩ rfl (ins := multiply) (by cases a.preset <;> rfl)
    7 (addr n * 152) (retireMultiply _ _ c1.agree c1.board stride1)
    (by change cpuPut (cpuAdvance c1.s 4) 7 (c1.s.reg 5 * c1.s.reg 6) = _; rw [count1, stride1])
  let c2 := t2.next
  have h2 := h1.put t2 (fun _ h => h.2.2.1)
  have count2 : c2.s.reg 5 = addr n := (t2.other (by decide : (5 : Reg) ≠ 7)).trans count1
  have product2 : c2.s.reg 7 = addr n * 152 := t2.get (by decide)
  let upper := ((fixedHi a.preset ++ 0#12).signExtend 64 : Addr)
  obtain ⟨t3⟩ := takePut c2 ⟨12, by decide⟩ rfl (ins := lui 28 (fixedHi a.preset)) (by cases a.preset <;> rfl)
    28 upper (retireLui _ _ c2.agree c2.board 28 (fixedHi a.preset)) rfl
  let c3 := t3.next
  have h3 := h2.put t3 (fun _ h => h.2.2.2.2.1)
  have count3 : c3.s.reg 5 = addr n := (t3.other (by decide : (5 : Reg) ≠ 28)).trans count2
  have product3 : c3.s.reg 7 = addr n * 152 := (t3.other (by decide : (7 : Reg) ≠ 28)).trans product2
  have upper3 : c3.s.reg 28 = upper := t3.get (by decide)
  obtain ⟨t4⟩ := takePut c3 ⟨13, by decide⟩ rfl (ins := addi 28 28 (fixedLo a.preset)) (by cases a.preset <;> rfl)
    28 (addr f) (retireAddi _ _ c3.agree c3.board 28 28 (fixedLo a.preset))
    (by
      change cpuPut (cpuAdvance c3.s 4) 28 (c3.s.reg 28 + (fixedLo a.preset).signExtend 64) = _
      rw [upper3]
      exact congrArg (cpuPut (cpuAdvance c3.s 4) 28) (fixedEncoding a.preset))
  let c4 := t4.next
  have h4 := h3.put t4 (fun _ h => h.2.2.2.2.1)
  have count4 : c4.s.reg 5 = addr n := (t4.other (by decide : (5 : Reg) ≠ 28)).trans count3
  have product4 : c4.s.reg 7 = addr n * 152 := (t4.other (by decide : (7 : Reg) ≠ 28)).trans product3
  have fixed4 : c4.s.reg 28 = addr f := t4.get (by decide)
  obtain ⟨t5⟩ := takePut c4 ⟨14, by decide⟩ rfl (ins := add 7 7 28) (by cases a.preset <;> rfl)
    7 (addr sz) (retireAdd _ _ c4.agree c4.board 7 7 28)
    (by
      change cpuPut (cpuAdvance c4.s 4) 7 (c4.s.reg 7 + c4.s.reg 28) = _
      rw [product4, fixed4]
      exact congrArg (cpuPut (cpuAdvance c4.s 4) 7) (sizeWord a.preset n))
  let c5 := t5.next
  have h5 := h4.put t5 (fun _ h => h.2.2.1)
  have count5 : c5.s.reg 5 = addr n := (t5.other (by decide : (5 : Reg) ≠ 7)).trans count4
  have fixed5 : c5.s.reg 28 = addr f := (t5.other (by decide : (28 : Reg) ≠ 7)).trans fixed4
  have size5 : c5.s.reg 7 = addr sz := t5.get (by decide)
  have cache5 : c5.s.reg 11 = addr a.cache := h5.cache ha
  have adr5 : c5.s.reg 11 + (0 : BitVec 12).signExtend 64 = addr a.cache := by
    rw [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, cache5]
  have hf : Fits a.cache 8 := by
    have hc := he.cacheFit
    have hhead := he.headerFit
    unfold Fits at *
    omega
  have hal : (addr a.cache).toNat % 8 = 0 := by rw [wordNat hf]; exact he.cacheAlign
  obtain ⟨win, span⟩ := readWord ha hf (fun _ h => .inr h)
  obtain ⟨t6⟩ := takePut c5 ⟨15, by decide⟩ rfl (ins := load64 29 11) (by cases a.preset <;> rfl)
    29 (addr a.extent) (retireLoad _ _ c5.agree c5.board 11 29 0 (by rwa [adr5]) (by rwa [adr5]) (by rwa [adr5]))
    (by
      change cpuPut (cpuAdvance c5.s 4) 29 (read64Mem c5.s.mem (c5.s.reg 11 + (0 : BitVec 12).signExtend 64)) = _
      rw [adr5, h5.memory, read64Mem_eq_ofNat_u64At _ _ hf, he.extentWord])
  let c6 := t6.next
  have h6 := h5.put t6 (fun _ h => h.2.2.2.2.2)
  have count6 : c6.s.reg 5 = addr n := (t6.other (by decide : (5 : Reg) ≠ 29)).trans count5
  have fixed6 : c6.s.reg 28 = addr f := (t6.other (by decide : (28 : Reg) ≠ 29)).trans fixed5
  have size6 : c6.s.reg 7 = addr sz := (t6.other (by decide : (7 : Reg) ≠ 29)).trans size5
  have cap6 : c6.s.reg 29 = addr a.extent := t6.get (by decide)
  have hsize := (PubkeyCacheSize.exactSize_lt_iff a.preset n).2 bound
  have hcap : a.extent < 2 ^ 64 := he.extentWord ▸ PubkeyCacheSize.u64At_lt m a.cache
  have shortIff : (c6.s.reg 29).toNat < (c6.s.reg 7).toNat ↔ a.extent < sz := by
    rw [cap6, size6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize]
  let br := branch 29 7 96 .BLTU
  have pc : (cpuStep c6.s br).pc = e.base + addr (shortPC a.preset n a.extent) := by
    change (branchState c6.s ((c6.s.reg 29).toNat < (c6.s.reg 7).toNat) 96).pc = _
    unfold shortPC
    by_cases h : a.extent < sz
    · rw [branchState, ite_eq_left (shortIff.2 h), ite_eq_left h]
      change c6.s.pc + addr 96 = _
      rw [c6.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [branchState, ite_eq_right (fun hit => h (shortIff.1 hit)), ite_eq_right h]
      exact advanceAt c6.pc 4
  have hm : (cpuStep c6.s br).mem = c6.s.mem := by
    change (branchState c6.s ((c6.s.reg 29).toNat < (c6.s.reg 7).toNat) 96).mem = _
    exact branchState_mem _ _ _
  obtain ⟨t7⟩ := takeStep c6 ⟨16, by decide⟩ rfl (ins := br) (by cases a.preset <;> rfl)
    (retireBltu _ _ c6.agree c6.board 29 7 96 (branchAlign c6 (by decide) (by decide) 96 (by decide)))
    pc (hm.symm ▸ c6.placed)
  have reg7 (r : Reg) : t7.next.s.reg r = c6.s.reg r := by
    rw [t7.cpu]
    change (branchState c6.s ((c6.s.reg 29).toNat < (c6.s.reg 7).toNat) 96).reg r = _
    exact branchState_reg _ _ _ _
  have ev6 : event c5.s (load64 29 11) = plain e 60 [⟨false, addr a.cache, 8⟩] := by
    apply eventAt c5 _ h5.sp
    change ([⟨false, c5.s.reg 11 + (0 : BitVec 12).signExtend 64, 8⟩] : List DataAccess) = _
    rw [adr5]
  have seg := (t1.transition.segment rfl (eventAt c0 _ h0.sp (access := []) rfl)).append
    ((t2.transition.segment rfl (eventAt c1 _ h1.sp (access := []) rfl)).append
    ((t3.transition.segment rfl (eventAt c2 _ h2.sp (access := []) rfl)).append
    ((t4.transition.segment rfl (eventAt c3 _ h3.sp (access := []) rfl)).append
    ((t5.transition.segment rfl (eventAt c4 _ h4.sp (access := []) rfl)).append
    ((t6.transition.segment rfl ev6).append (t7.segment rfl (eventAt c6 _ h6.sp (access := []) rfl)))))))
  have mem7 : t7.next.s.mem = m := by rw [t7.cpu, hm]; exact h6.memory
  refine ⟨⟨t7.next, ⟨mem7, fun r hr => (reg7 r).trans (h6.saved r hr)⟩,
    (reg7 5).trans count6, (reg7 28).trans fixed6, ?_⟩⟩
  exact Segment.rebaseStart hpc0 seg

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init
