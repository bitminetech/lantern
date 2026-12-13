import LanternProofs.ARM64.lantern_committee_cache_init.Capacity

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open lantern_committee_cache_size (r BytesRelation wordWrite wordAddr canWrite_of_perm_eq mkEvent)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem wordBytes (m : Arm64.Memory) (base value : Nat) (hf : Fits base 8) :
    (m.write64 (addr base) (addr value)).read8 = writeWord m.read8 base value := by
  funext p
  by_cases hp : Within base 8 p
  · have hd : p = addr (base + (p.toNat - base)) := by
      have h := hp.1
      rw [Nat.add_sub_of_le h]
      simp
    have hj : p.toNat - base < 8 := by have := hp.2; omega
    rw [hd]
    rw [read8_write64_byte _ _ hf _ _ hj, writeWord_inside hf hj]
  · rw [read8_write64_outside _ _ hf _ _ hp, writeWord_outside _ _ _ _ hp]

theorem writableFit (m : Lantern.Reference.Memory) (a : Args) {base : Nat}
    (he : entry m a) (hlo : a.cache ≤ base) (hhi : base + 8 ≤ a.cache + a.extent) :
    Fits base 8 ∧ ∀ p, Within base 8 p → writable m a p := by
  have h := he.2.2.2.2.1
  unfold Fits at h ⊢
  refine ⟨by omega, ?_⟩
  intro p hp
  unfold writable Within at *
  omega

theorem writeRelation {base : Nat} (s : State) (value : BitVec 64)
    (hf : Fits base 8) : BytesRelation s.mem (s.mem.write64 (addr base) value) (Within base 8) := by
  have hb : (addr base).toNat = base := by
    unfold Fits at hf
    exact Nat.mod_eq_of_lt (by omega)
  have h := wordWrite s.mem (addr base) (by rwa [hb]) value
  rwa [hb] at h

theorem storeReady (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (base : Nat)
    (ha : admitted e m a) (hf : Fits base 8) (hw : ∀ p, Within base 8 p → writable m a p)
    (rel : BytesRelation e.state.mem s.mem (fun p => stack e p ∨ writable m a p)) :
    s.mem.canWrite (addr base) 8 = true := by
  rw [canWrite_of_perm_eq rel.perm]
  exact canWrite8_of_canWrite1 _ _ (fun i hi => (ha.2.writePerm _ (hw _ (wordAddr hf hi))).2)

theorem association (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (ha : admitted e m a) (hcode : e.prog.CodeLoaded s.mem)
    (base : Nat) (hf : Fits base 8) (hw : ∀ p, Within base 8 p → writable m a p) (value : BitVec 64) :
    e.prog.CodeLoaded (s.mem.write64 (addr base) value) ∧
      BytesRelation s.mem (s.mem.write64 (addr base) value) (writable m a) := by
  have rel := writeRelation s value hf
  exact ⟨loadAfterWrite rel ha.1 ha.2.placed
      (fun q hq => ha.2.dataApart q (hw q hq)) hcode,
    rel.mono hw⟩

theorem storeEvent {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s : State}
    {k : Nat} (hpc : s.pc = e.base + addr k) {sp : BitVec 64} (hsp : s.sp = sp)
    (src : Reg) (dst : Nat) (off pos : BitVec 64) (ha : s.readReg64 (r dst) + off = pos) :
    e.mkEvent (.str .X64 src (.Offset (r dst) off)) s =
      ⟨e.base + addr k, sp, [⟨true, pos, 8⟩], none⟩ := by
  rw [hm.2.2.2.2]
  simp only [mkEvent, hpc, hsp, dataAccesses, evalAddrMode, MemWidth.bytes, ha]

end Lantern.Proofs.ARM64.lantern_committee_cache_init
