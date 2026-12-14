import LanternReference.GetIndexForNewValidator
import LanternModels.X86_64.lantern_get_index_for_new_validatorImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_index_for_new_validator` (`fork` object, 13 bytes, presets
`mainnet` and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_get_index_for_new_validator

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_index_for_new_validator
open Lantern.Reference
open Lantern.Reference.GetIndexForNewValidator
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetIndexForNewValidator.spec

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 13 := by
  cases p <;> decide

private def i0 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset p) }), 7⟩
private def i7 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i10 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i12 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  match off with
  | 0  => some (i0 p)
  | 7  => some i7
  | 10 => some i10
  | 12 => some i12
  | _  => none

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textSize = (presetBytes p).size ∧
  e.fetch = fetchAt (presetBytes p) (instrAt p) e.base ∧
  e.loaded = bytesLoaded (presetBytes p) e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList (fun _ => True)
  { base with
    admissible := fun e m a =>
      HasImage e a.preset ∧
      Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m ∧
      e.bound = spec.stackBound .x86_64 m a }

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 4

private theorem offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem addr_add_offset (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    addr a.state + BitVec.ofNat 64 (validatorsCountOffset a.preset) =
      addr (a.state + validatorsCountOffset a.preset) :=
  addr_add_nat a.state (validatorsCountOffset a.preset)
    (by unfold Fits at hfit; have := offset_fits a.preset; omega)

private theorem fits_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + validatorsCountOffset a.preset) 8 := by
  unfold Fits at hfit ⊢
  have := offset_fits a.preset
  omega

private theorem within_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset)
      (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) := by
  have h1 : addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j =
      addr (a.state + validatorsCountOffset a.preset + j) :=
    addr_add_nat (a.state + validatorsCountOffset a.preset) j
      (by have := fits_count a hfit; unfold Fits at this; omega)
  rw [h1]
  have hfit' : Fits (a.state + validatorsCountOffset a.preset) 8 := fits_count a hfit
  have hlt : a.state + validatorsCountOffset a.preset + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := offset_fits a.preset
  omega

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.X86_64.Contract.code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private theorem readSize_eq_of_agree (m1 m2 : Mem) (a : Val)
    (h : ∀ j < 8, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a := by
  have hN : ∀ n ≤ 8, ∀ off, (∀ j < n, m1.read (a + BitVec.ofNat 64 (off + j)) =
      m2.read (a + BitVec.ofNat 64 (off + j))) →
      m1.readN (a + BitVec.ofNat 64 off) n = m2.readN (a + BitVec.ofNat 64 off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have ih' := ih (by omega) (off + 1) (fun j hj => by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsub (j + 1) (by omega))
      have hadd1 : a + BitVec.ofNat 64 off + 1 = a + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc]
        apply congrArg (a + ·)
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [Mem.readN, hadd1, ih', h0]
  simpa [Mem.readSize, Size.bytes] using hN 8 (by decide) 0 (by simpa using h)

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        ((List.range 8).map (fun j =>
          addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e f trace).writes =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = 4 := by
  rcases hent with ⟨_, hfitState, _, hfitOut, hapart⟩
  rcases hfix with ⟨htext, hfetch, hloaded, hentry, _⟩
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    rw [← hloaded]; exact hadm.loaded
  have hsz : (presetBytes a.preset).size = 13 := presetBytes_size a.preset
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, hentry]
  have harg0 : e.cpu.regs.get .rdi = addr a.state := by
    have h := hadm.argValues 0 (by simp [argsList])
    simpa [argsList, sysvArgRegs, addr] using h
  have harg1 : e.cpu.regs.get .rsi = addr a.out := by
    have h := hadm.argValues 1 (by simp [argsList])
    simpa [argsList, sysvArgRegs, addr] using h
  have hBndEq : e.bound = 8 := by rw [hbound]; rfl
  let s0 := e.cpu
  have hLive0 : Live s0 := hadm.live
  have hf0 : e.fetch s0 = some (i0 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s0 0 (i0 a.preset)
      hload0 hrip0 rfl (by rw [hsz]; dsimp [i0]; decide)
  let val := BitVec.ofNat 64 (u64At m (a.state + validatorsCountOffset a.preset))
  have hval_read : s0.mem.readSize .q (addr (a.state + validatorsCountOffset a.preset)) = val :=
    readSize_q_eq_ofNat_u64At s0.mem m (a.state + validatorsCountOffset a.preset)
      hadm.memory (fits_count a hfitState)
  -- Step 0: mov disp(%rdi), %rax
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step (i0 a.preset) s0 := ⟨_, rfl⟩
  have hs1 : s1 = { s0 with
      regs := s0.regs.set .rax val
      rip := e.base + BitVec.ofNat 64 7 } := by
    rw [hs1_raw]
    dsimp only [i0]
    rw [step_mov_reg_mem .q .rax _ hLive0 rfl]
    have hEa : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) }
        s0 (s0.rip + BitVec.ofNat 64 7) = addr (a.state + validatorsCountOffset a.preset) := by
      simp only [Ea.addr, Ea.offset]
      dsimp only [s0]
      rw [harg0, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
      exact addr_add_offset a hfitState
    have hRip1 : s0.rip + BitVec.ofNat 64 7 = e.base + BitVec.ofNat 64 7 := by
      rw [hrip0, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hval_read, hRip1]
    simp [Value.writeView]
  have hLive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hLive0
  have hLoad1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by
    rw [hs1]; exact hload0
  -- Step 1: mov %rax, (%rsi)
  have hf7 : e.fetch s1 = some i7 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 7 i7
      hLoad1 (by rw [hs1]) rfl (by rw [hsz]; decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i7 s1 := ⟨_, rfl⟩
  have hRsi1 : s1.regs.get .rsi = addr a.out := by
    rw [hs1]; dsimp only; rw [regs_set_ne s0.regs .rax .rsi (by decide) val]; exact harg1
  have hRax1 : s1.regs.get .rax = val := by
    rw [hs1]; exact regs_set_same s0.regs .rax val
  have hs2 : s2 = { s1 with
      mem := s0.mem.writeSize .q (addr a.out) val
      rip := e.base + BitVec.ofNat 64 10 } := by
    rw [hs2_raw]
    dsimp only [i7]
    rw [step_mov_mem_reg .q _ .rax hLive1 rfl]
    have hEa : Ea.addr { base := some .rsi } s1 (s1.rip + BitVec.ofNat 64 3) = addr a.out := by
      simp [Ea.addr, Ea.offset, hRsi1]
    have hRip2 : s1.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 10 := by
      rw [hs1, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hRip2, getReg_q, hRax1]
    simp [hs1]
  have hLive2 : Live s2 := by change s2.ms = none; rw [hs2]; exact hLive1
  have hLoad2 : bytesLoaded (presetBytes a.preset) e.base s2.mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    rw [hs2]
    have hnotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := by
      intro hw
      apply hadm.dataApart _ hw
      show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      have hk13 : k.val < 13 := by rw [← hsz]; exact k.isLt
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), htext]
      exact k.isLt
    rw [writeSize_q_unchanged s0.mem a.out val hfitOut _ hnotW]
    exact (hload0.2 k).2
  -- Step 2: xor %eax, %eax
  have hf10 : e.fetch s2 = some i10 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 10 i10
      hLoad2 (by rw [hs2]) rfl (by rw [hsz]; decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i10 s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .rax 0#64
      flags := Flags.logic .d 0#64 (s2.oracle.bits s2.oracle.cursor) s2.flags
      oracle := { s2.oracle with cursor := s2.oracle.cursor + 1 }
      rip := e.base + BitVec.ofNat 64 12 } := by
    rw [hs3_raw]
    dsimp only [i10]
    rw [step_xor_reg_reg .d .rax .rax hLive2]
    have hRip3 : s2.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 12 := by
      rw [hs2, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp [Cpu.getReg, Value.trunc, BitVec.xor_self, BitVec.zero_and, Value.writeView, hRip3]
  have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
  have hLoad3 : bytesLoaded (presetBytes a.preset) e.base s3.mem := by
    rw [hs3]; exact hLoad2
  have hRsp3 : s3.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs3, Regs.get_set_ne _ _ _ _ (by decide), hs2, hs1,
      regs_set_ne s0.regs .rax .rsp (by decide) val]
  have hMem3 : s3.mem = s0.mem.writeSize .q (addr a.out) val := by rw [hs3, hs2]
  have hRetSlot : s3.mem.readSize .q (s3.regs.get .rsp) = s0.mem.readSize .q (s0.regs.get .rsp) := by
    rw [hRsp3, hMem3]
    apply readSize_eq_of_agree
    intro j hj
    have hStk : Lantern.Proofs.X86_64.Contract.stack e (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Lantern.Proofs.X86_64.Contract.stack stackLow
      rw [hBndEq]
      have hsub : s0.regs.get .rsp + BitVec.ofNat 64 j -
          (s0.regs.get .rsp + 8 - BitVec.ofNat 64 8) = BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    have hNotW : ¬Within a.out 8 (s0.regs.get .rsp + BitVec.ofNat 64 j) :=
      (hadm.stackApart _ hStk).2.2
    exact writeSize_q_unchanged s0.mem a.out val hfitOut _ hNotW
  -- Step 3: ret
  have hf12 : e.fetch s3 = some i12 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 12 i12
      hLoad3 (by rw [hs3]) rfl (by rw [hsz]; decide)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i12 s3 := ⟨_, rfl⟩
  have hs4 : s4 = { s3.setReg .q .rsp (s3.regs.get .rsp + 8) with
      rip := s3.mem.readSize .q (s3.regs.get .rsp) } := by
    rw [hs4_raw]
    dsimp only [i12]
    exact step_ret_taken hLive3 (by
      change canonical (s3.mem.readSize .q (s3.regs.get .rsp)) = true
      rw [hRetSlot]
      exact hadm.returnCanonical)
  let tr : List (Val × Instr) :=
    [(s0.rip, i0 a.preset), (s1.rip, i7), (s2.rip, i10), (s3.rip, i12)]
  have hrun : Run e.fetch e.cpu tr s4 := by
    refine .step hLive0 hf0 ?_
    rw [← hs1_raw]
    refine .step hLive1 hf7 ?_
    rw [← hs2_raw]
    refine .step hLive2 hf10 ?_
    rw [← hs3_raw]
    refine .step hLive3 hf12 ?_
    rw [← hs4_raw]
    exact .nil s4
  have hcl : closes 0 tr = true := by
    simp [tr, closes, i0, i7, i10, i12, isReturn, isCall]
  let obs := observe e.cpu (tr.map Prod.snd)
  have hobs_eq : obs = [(s0, i0 a.preset), (s1, i7), (s2, i10), (s3, i12)] := by
    simp only [obs, tr, List.map, observe]
    rw [← hs1_raw, ← hs2_raw, ← hs3_raw]
  have hacc0 : accessOf (i0 a.preset) s0 =
      [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] := by
    simp only [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset,
      List.append_nil]
    dsimp only [s0]
    rw [harg0, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, addr_add_offset a hfitState]
    rfl
  have hacc1 : accessOf i7 s1 = [⟨true, addr a.out, 8⟩] := by
    simp [accessOf, dataAccesses, i7, operandAccess, Ea.addr, Ea.offset, hRsi1]
  have hacc2 : accessOf i10 s2 = [] := by
    simp [accessOf, dataAccesses, i10, operandAccess]
  have hret_f := ret_accesses_filtered e s3 i12 rfl (by rw [hBndEq]; decide)
    (by rw [hBndEq]; decide) hRsp3
  have hreads_eq : (project e s4 tr).reads =
      ((List.range 8).map (fun j =>
        addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change dataBytes e false obs = _
    rw [hobs_eq]
    simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hacc0, hacc1, hacc2]
    have hacc1_f : ([⟨true, addr a.out, 8⟩] : List DataAccess).filter (·.write == false) = [] := by simp
    have hacc0_f : ([⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] : List DataAccess).filter
        (·.write == false) = [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] := by simp
    rw [List.filter_append, List.filter_append, List.filter_append, hacc0_f, hacc1_f]
    simp only [List.filter_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.filter_append]
    have hret_nil : (((accessOf i12 s3).filter (·.write == false) |>.flatMap DataAccess.addresses).filter
        fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
          !(decide (Lantern.Proofs.X86_64.Contract.code e p))) = [] :=
      hret_f.1
    rw [hret_nil, List.append_nil, List.nil_append, List.append_nil]
    rfl
  have hwrites_eq : (project e s4 tr).writes =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change dataBytes e true obs = _
    rw [hobs_eq]
    simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hacc0, hacc1, hacc2]
    have hacc0_f : ([⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] : List DataAccess).filter
        (·.write == true) = [] := by simp
    have hacc1_f : ([⟨true, addr a.out, 8⟩] : List DataAccess).filter (·.write == true) =
        [⟨true, addr a.out, 8⟩] := by simp
    rw [List.filter_append, List.filter_append, List.filter_append, hacc0_f, hacc1_f]
    simp only [List.filter_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.filter_append]
    have hret_nil : (((accessOf i12 s3).filter (·.write == true) |>.flatMap DataAccess.addresses).filter
        fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
          !(decide (Lantern.Proofs.X86_64.Contract.code e p))) = [] :=
      hret_f.2
    rw [hret_nil, List.append_nil, List.nil_append, List.append_nil]
    rfl
  have hcalls_eq : (project e s4 tr).calls = [] := by
    change calls e obs = []
    rw [hobs_eq]
    exact calls_eq_nil_of_no_call e _ fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
  have hRax4 : s4.regs.get .rax = 0#64 := by
    rw [hs4, Cpu.setReg, Regs.get_set_ne _ _ _ _ (by decide), hs3, Regs.get_set_same]
  have hMem4 : s4.mem = s0.mem.writeSize .q (addr a.out) val := by
    rw [hs4, Cpu.setReg, hMem3]
  refine ⟨s4, tr, hrun, hcl, ?_, ?_, hreads_eq, hwrites_eq, hcalls_eq, rfl, rfl⟩
  · refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := ?_
        rollback := ?_
        noFailedEffects := ?_
        calls := ?_
        stack := ?_
        steps := ?_
        effects := ?_ }
    · change spec.result m a (s4.regs.get .rax).toNat s4.mem.read
      rw [hRax4]
      refine ⟨rfl, ?_⟩
      rw [newValidatorIndex_eq, hMem4]
      refine ⟨Mem.u64At_lt m _, ?_⟩
      have hws : s0.mem.writeSize .q (addr a.out) val = s0.mem.writeN (addr a.out) val 8 := rfl
      rw [hws]
      unfold u64At
      rw [readLE_write8 s0.mem a.out val hfitOut]
      dsimp only [val]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mem.u64At_lt m _)]; rfl
    · intro p hp
      change p ∈ (project e s4 tr).writes at hp
      rw [hwrites_eq] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact Or.inl (within_of_add hfitOut hj)
    · intro p hp
      change p ∈ (project e s4 tr).reads at hp
      rw [hreads_eq] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact Or.inl (within_count a hfitState j hj)
    · intro p hnw _ _
      change s4.mem.read p = m p
      rw [hMem4, writeSize_q_unchanged s0.mem a.out val hfitOut p hnw, hadm.memory p]
    · intro _ p hst; exact False.elim hst
    · intro _; rfl
    · intro c hc; rw [hcalls_eq] at hc; simp at hc
    · change stackUse e obs ≤ spec.stackBound .x86_64 m a
      rw [hobs_eq]
      refine stackUse_le_of_all e _ 8 fun x hx => ?_
      have hrsp1 : s1.regs.get .rsp = s0.regs.get .rsp := by
        rw [hs1]; exact regs_set_ne s0.regs .rax .rsp (by decide) val
      have hrsp2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hs2, hrsp1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · change (s0.regs.get .rsp + 8 - s0.regs.get .rsp).toNat ≤ 8
        bv_omega
      · change (s0.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ 8
        rw [hrsp1]; bv_omega
      · change (s0.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ 8
        rw [hrsp2]; bv_omega
      · change (s0.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ 8
        rw [hRsp3]; bv_omega
    · change tr.length ≤ stepBound m a
      simp [tr, stepBound]
    · rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs4, hRetSlot]
    · rw [hs4, Cpu.setReg, Regs.get_set_same, hRsp3]; simp [Value.writeView]; rfl
    · intro g hg
      have hne : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4, Cpu.setReg, Regs.get_set_ne _ _ _ _ hne_rsp.symm, hs3,
        Regs.get_set_ne _ _ _ _ hne.symm, hs2, hs1, regs_set_ne s0.regs .rax g hne.symm val]
    · rw [hs4, Cpu.setReg, hs3]
      change (Flags.logic .d 0#64 (s2.oracle.bits s2.oracle.cursor) s2.flags).df = false
      rw [hs2, hs1]
      exact hadm.direction

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hpub _ hex1 hex2
  obtain ⟨f₁', tr₁', hrun₁', hcl₁', _, _, hrds₁, hwrs₁, hcls₁, heff₁, hstp₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', tr₂', hrun₂', hcl₂', _, _, hrds₂, hwrs₂, hcls₂, heff₂, hstp₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr₁, hr₁, hc₁, hproj₁⟩
  rcases hex2 with ⟨tr₂, hr₂, hc₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁' hcl₁' hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂' hcl₂' hr₂ hc₂
  rw [hproj₁, hproj₂]
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, hcls₁.trans hcls₂.symm, heff₁.trans heff₂.symm, hstp₁.trans hstp₂.symm⟩
  · rw [hrds₁, hrds₂, hpf]
  · rw [hwrs₁, hwrs₂, hpf]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x100000, 0x400000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs := ((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi (addr a.out)
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.out 8 p ∨ (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 (instrAt .mainnet) base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload : bytesLoaded bytes0 base mem :=
    mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  refine ⟨e, mem.read, a, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes; decide, by decide,
      by unfold Fits a; decide, Or.inr (by unfold a beaconStateMinBytes; decide)⟩
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by intro x hx; simp [argsList, a] at hx; rcases hx with rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, cpu, regs, argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          have hr : mem.readSize .q rsp = 0#64 := by decide
          change canonical (mem.readSize .q rsp) = true
          rw [hr]; decide
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 13
            bv_omega
          · change ¬Within 0x100000 0x2901e8 p
            unfold Within
            bv_omega
          · change ¬Within 0x400000 8 p
            unfold Within
            bv_omega
        dataApart := fun p hp => by
          change Within 0x400000 8 p at hp
          change ¬(p - 0x10000#64).toNat < 13
          unfold Within at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.X86_64.lantern_get_index_for_new_validator
