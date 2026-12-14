import LanternProofs.X86_64.lantern_committee_cache_init.Capacity

namespace Lantern.Proofs.X86_64.lantern_committee_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open lantern_committee_cache_size (put next)

set_option maxRecDepth 4096
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

theorem wordWrite (mem : Mem) (a v : Nat) (hf : Fits a 8) :
    (mem.writeSize .q (addr a) (addr v)).read = writeWord mem.read a v := by
  funext p
  by_cases hp : Within a 8 p
  · have hfit : a + 8 ≤ 2 ^ 64 := hf
    have hi : p.toNat - a < 8 := by unfold Within at hp; omega
    have heq : p = addr (a + (p.toNat - a)) := by
      apply BitVec.eq_of_toNat_eq
      have ha : a + (p.toNat - a) = p.toNat := by unfold Within at hp; omega
      rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.isLt]
    rw [writeWord, ite_eq_left hp]
    have h := writeN_read_inside mem (addr v) 8 a hfit (p.toNat - a) hi
    rw [← heq] at h
    exact h
  · rw [writeSize_q_unchanged _ _ _ hf _ hp, writeWord_outside _ _ _ _ hp]

theorem writtenWithin {e : Env} {m : Memory} {a : Args} {base : Nat}
    (_ha : admitted e m a) (he : entry m a) (haba : a.cache ≤ base)
    (hfit : base + 8 ≤ a.cache + a.extent) :
    Fits base 8 ∧ ∀ p, Within base 8 p → writable m a p := by
  have hf := he.2.2.2.2.1
  unfold Fits at hf
  exact ⟨by unfold Fits; omega, fun p h => by unfold Within at h; exact ⟨by omega, by omega⟩⟩

theorem codeAfterWord {e : Env} {m : Memory} {a : Args} {mem : Mem}
    (ha : admitted e m a) (hl : bytesLoaded (presetBytes a.preset) e.base mem)
    {base value : Nat} (hfit : Fits base 8)
    (hw : ∀ p, Within base 8 p → writable m a p) :
    bytesLoaded (presetBytes a.preset) e.base (mem.writeSize .q (addr base) (addr value)) := by
  refine ⟨hl.1, fun i => ⟨(hl.2 i).1, ?_⟩⟩
  have hc : code e (e.base + addr i.val) := by
    obtain ⟨hm, _⟩ := ha
    unfold code
    rw [show e.base + addr i.val - e.base = addr i.val by rw [BitVec.add_comm, BitVec.add_sub_cancel]]
    have hi : i.val < 105 := by simpa only [imageSize] using i.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hm.2.2.1]
    exact hi
  rw [writeSize_q_unchanged _ _ _ hfit _ (fun hp => ha.2.dataApart _ (hw _ hp) hc)]
  exact (hl.2 i).2

theorem storeCountStep (s : Cpu) (h : Live s) :
    step storeCount s = next
      { s with mem := s.mem.writeSize .q (s.regs.get .rsi + 8) (s.regs.get .rcx) } 4 := by
  rw [step_mov_mem_reg .q _ .rcx h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem storeImmStep (s : Cpu) (g : GPR) (disp : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.mem { base := some g, disp := disp }) (.imm 0), len⟩ s =
      next { s with mem := s.mem.writeSize .q (s.regs.get g + disp) 0 } (addr len) := by
  have hs : s.stopped = false := by simpa [Cpu.stopped] using h
  simp [step, hs, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem,
    Cpu.setRip, Ea.addr, Ea.offset]

theorem addressStrideStep (s : Cpu) (h : Live s) :
    step entryStride s = next (put s .rdx (s.regs.get .rcx * 8 + 152)) 8 := by
  rw [step_lea .q .rdx _ h rfl]
  simp [Ea.offset, Scale.toVal, Value.writeView]

theorem cursorStep (s : Cpu) (h : Live s) :
    step entryCursor s = next (put s .rax (s.regs.get .rsi + 24)) 4 := by
  rw [step_lea .q .rax _ h rfl]
  simp [Ea.offset, Value.writeView]

theorem entryCountStep (s : Cpu) (h : Live s) :
    step entryCount s = next (put s .rcx 4) 5 := by
  rw [step_mov_reg_imm .d .rcx 4 h]
  rfl

theorem advanceEntryStep (s : Cpu) (h : Live s) :
    step advanceEntry s =
      next { put s .rax (s.regs.get .rax + s.regs.get .rdx) with
             flags := Flags.add .q (s.regs.get .rax) (s.regs.get .rdx) s.flags } 3 := by
  rw [step_add_reg_reg .q .rax .rdx h]
  simp [Value.writeView, getReg_q, Flags.addResult]

theorem decrementStep (s : Cpu) (h : Live s) :
    step decrease s = next { put s .rcx (s.regs.get .rcx - 1) with
      flags := Flags.dec .q (s.regs.get .rcx) s.flags } 3 := by
  rw [step_dec_reg .q .rcx h]
  simp [Value.writeView, getReg_q, Flags.subResult]

theorem writeAccess {base : Nat} (hfit : Fits base 8) {p : Reference.Address}
    (hp : p ∈ (DataAccess.addresses ⟨true, addr base, 8⟩)) : Within base 8 p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi' := List.mem_range.mp hi
  change i < 8 at hi'
  unfold Within Fits at *
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + i < 2 ^ 64)]
  omega

end Lantern.Proofs.X86_64.lantern_committee_cache_init
