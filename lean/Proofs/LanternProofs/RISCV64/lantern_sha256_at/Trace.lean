import LanternProofs.RISCV64.lantern_sha256_at.Execute

/-! Exact public ordered Sail observations and bounded SHA-at data accesses. -/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sha256_at

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.Sha256At
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.CryptoCall
open Lantern.Proofs.RISCV64.lantern_sha256_at.Steps

theorem shaCount_eq {e : Env} {m : Reference.Memory} {a : Args} {s : CPU}
    (h : RunEnv e m a) (entry : ShaEntry e m a s) :
    shaCount s = a.length := by
  have base := h.entry.2.2.1
  have hi := h.entry.2.2.2.1
  unfold shaCount Lantern.RISCV64.lantern_sha256_short.shaCallCount
  rw [entry.a0, addr_add_nat_eq, read64Mem_eq_ofNat_u64At s.mem _ (by unfold Fits; omega), entry.count.2]
  exact Nat.mod_eq_of_lt entry.count.1

set_option maxRecDepth 16384

private theorem ofNat_add_bytes {a off : Nat} (fit : Fits a 24) (hoff : off + 8 ≤ 24) :
    Fits (a + off) 8 := by unfold Fits at *; omega

theorem inputPayload_eq {e : Env} {m : Reference.Memory} {a : Args} {s : CPU}
    (h : RunEnv e m a) (entry : ShaEntry e m a s) :
    Crypto.RISCV64.inputPayload (calleeCPU e s) = addr a.bytes := by
  have le := h.entry.2.2.1
  have hi := h.entry.2.2.2.1
  have fit : Fits a.header 24 := by unfold Fits; omega
  have mem64 (p : Addr) :
      Arm64.Memory.read64 (calleeCPU e s).mem p = read64Mem s.mem p := by
    simp [calleeCPU, Arm64.Memory.read64, Arm64.Memory.read8, toCryptoCPU, Arm64.Memory.ofFn, read64Mem, BitVec.add_zero]
  unfold Crypto.RISCV64.inputPayload calleeCPU
  rw [show (10 : Crypto.RISCV64.Reg) = 10#5 from rfl, toCryptoCPU_reg, entry.a0,
    show (8 : Addr) = 8#64 from rfl]
  change addr a.header + Arm64.Memory.read64 (calleeCPU e s).mem (addr a.header + 8#64) = _
  rw [mem64, addr_add_nat_eq, read64Mem_eq_ofNat_u64At _ _ (ofNat_add_bytes fit (by decide)),
    entry.offset.2, addr_add_nat_eq, show a.header + (a.bytes-a.header) = a.bytes by omega]

theorem shaEvents_public {e e' : Env} {m m' : Reference.Memory} {a : Args} {s t : CPU}
    (h : RunEnv e m a) (h' : RunEnv e' m' a)
    (entry : ShaEntry e m a s) (entry' : ShaEntry e' m' a t)
    (ce : Crypto.RISCV64.CallEntry (shaAddress e) (calleeCPU e s) (bytesAt m a.bytes a.length))
    (ce' : Crypto.RISCV64.CallEntry (shaAddress e') (calleeCPU e' t) (bytesAt m' a.bytes a.length))
    (base : e.base = e'.base) (textSize : e.textBytes = e'.textBytes) (sp : e.cpu.reg 2#5 = e'.cpu.reg 2#5) :
    shaEvents e.textBytes e.base s (shaCount s) = shaEvents e'.textBytes e'.base t (shaCount t) := by
  have shaAddr : shaAddress e = shaAddress e' := by unfold shaAddress; rw [base, textSize]
  have slots : stackSlot e = stackSlot e' := by unfold stackSlot; rw [sp]
  have pub : Crypto.RISCV64.PublicAgreement (Crypto.RISCV64.publicRegs Crypto.RISCV64.entryPublicRegs)
      (calleeCPU e s) (calleeCPU e' t) := by
    refine ⟨by change s.pc = t.pc; rw [entry.pc, entry'.pc, shaAddr], ?_⟩
    intro r hr
    simp only [Crypto.RISCV64.publicRegs, Crypto.RISCV64.entryPublicRegs, Bool.or_eq_true,
      beq_iff_eq, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simp [calleeCPU, toCryptoCPU_reg, CPU.reg]
    · simp [calleeCPU, toCryptoCPU_reg, entry.ra, entry'.ra, base]
    · simp [calleeCPU, toCryptoCPU_reg, entry.sp, entry'.sp, slots]
    · simp [calleeCPU, toCryptoCPU_reg, entry.a0, entry'.a0]
    · simp [calleeCPU, toCryptoCPU_reg, entry.a1, entry'.a1]
  have ce'' : Crypto.RISCV64.CallEntry (shaAddress e) (calleeCPU e' t) (bytesAt m' a.bytes a.length) := shaAddr.symm ▸ ce'
  have raw := Crypto.RISCV64.call_public_accesses (shaAddress e) (calleeCPU e s) (calleeCPU e' t)
    (bytesAt m a.bytes a.length) (bytesAt m' a.bytes a.length) ce ce'' pub
    (by rw [bytesAt_size, bytesAt_size]) ((inputPayload_eq h entry).trans (inputPayload_eq h' entry').symm)
  rw [bytesAt_size, bytesAt_size] at raw
  unfold shaEvents
  change groupObservations (s.reg 2#5 - 480#64)
    (Crypto.RISCV64.accessTrace (Crypto.RISCV64.callCode (shaCount s)) (calleeCPU e s)) =
    groupObservations (t.reg 2#5 - 480#64)
    (Crypto.RISCV64.accessTrace (Crypto.RISCV64.callCode (shaCount t)) (calleeCPU e' t))
  rw [shaCount_eq h entry, shaCount_eq h' entry', entry.sp, entry'.sp, slots, raw]

private theorem stackOffset {e : Env} {m : Reference.Memory} {a : Args} {s : CPU}
    (_h : RunEnv e m a) (entry : ShaEntry e m a s) :
    Crypto.RISCV64.entryStack (calleeCPU e s) = e.cpu.reg 2#5 - 496#64 := by
  change (toCryptoCPU s (shaPerm e.textBytes e.base)).reg 2#5 - 480#64 = _
  rw [toCryptoCPU_reg, entry.sp, stackSlot]
  bv_omega

theorem shaEvents_meta {e : Env} {m : Reference.Memory} {a : Args} {s : CPU}
    (_h : RunEnv e m a) (entry : ShaEntry e m a s) (ev : Event)
    (hev : ev ∈ shaEvents e.textBytes e.base s (shaCount s)) :
    (e.cpu.reg 2#5 - ev.sp).toNat ≤ 496 ∧ ev.target = none := by
  obtain ⟨heSp, heT⟩ := groupObservations_meta _ _ ev hev
  refine ⟨?_, heT⟩
  change ev.sp = s.reg 2#5 - 480#64 at heSp
  rw [heSp, entry.sp, stackSlot]
  have eq : e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 16#64 - 480#64) = 496#64 := by bv_omega
  rw [eq]
  decide

theorem shaEvents_count (e : Env) (s : CPU) (n : Nat) :
    (shaEvents e.textBytes e.base s n).length = Crypto.RISCV64.callSteps n := by
  unfold shaEvents
  rw [groupObservations_length, Crypto.RISCV64.call_instruction_count]
  rfl

theorem shaEvents_confined {e : Env} {m : Reference.Memory} {a : Args} {s : CPU}
    (h : RunEnv e m a) (entry : ShaEntry e m a s)
    (call : Crypto.RISCV64.CallEntry (shaAddress e) (calleeCPU e s) (bytesAt m a.bytes a.length))
    {ev : Event} (hev : ev ∈ shaEvents e.textBytes e.base s (shaCount s))
    {acc : DataAccess} (ha : acc ∈ ev.accesses) {p : Reference.Address} (hp : p ∈ acc.addresses) :
    stack e p ∨ image e p ∨
      (acc.write = false ∧ readable m a p) ∨ (acc.write = true ∧ writable m a p) := by
  let code := Crypto.RISCV64.callCode (shaCount s)
  let cs := calleeCPU e s
  have hacc : acc ∈ (groupObservations (s.reg 2#5 - 480#64) (Crypto.RISCV64.accessTrace code cs)).flatMap Event.accesses :=
    List.mem_flatMap.mpr ⟨ev, hev, ha⟩
  obtain ⟨ob, ho, hacc⟩ := groupObservations_data_mem _ code cs acc hacc
  have count : shaCount s = (bytesAt m a.bytes a.length).size := by rw [shaCount_eq h entry, bytesAt_size]
  have fits : Fits a.bytes a.length := (h.entry.2.2.2.2.2.2.2.2.2.2.2.2 entry.good).1
  have headerFit : Fits a.header 24 := by
    have := h.entry.2.2.1
    have := h.entry.2.2.2.1
    unfold Fits; omega
  have hLen : (bytesAt m a.bytes a.length).size = a.length := bytesAt_size _ _ _
  have hStack := stackRAM h
  have hbd : e.bound = 496 := h.valid.stackBound
  have offsetStack (start wid off : Nat) (inside : start + wid ≤ 480) (hi : off < wid) :
      stack e (Crypto.RISCV64.entryStack cs + BitVec.ofNat 64 start + BitVec.ofNat 64 off) := by
    unfold stack
    rw [hbd, show (2 : Reg) = 2#5 from rfl, stackOffset h entry, BitVec.add_assoc, bv_ofNat_add,
      stack_sub_add_toNat _ 496 (start+off) (by omega) (by omega)]
    omega
  have payloadIn (i : Nat) (hi : i < a.length) : Within a.header (byteListSize a) (addr (a.bytes + i)) := by
    have isByte := addrWithin a.bytes a.length i fits hi
    have low := h.entry.2.2.1
    unfold Within byteListSize at *
    omega
  have headerIn (i : Nat) (hi : i < 24) : Within a.header (byteListSize a) (addr (a.header + i)) := by
    have isByte := addrWithin a.header 24 i headerFit hi
    have low := h.entry.2.2.1
    unfold Within byteListSize at *
    omega
  cases ob with
  | fetch _ _ => simp [toDataAccess] at hacc
  | read loc w =>
    have he : acc = ⟨false, loc, w.bytes⟩ := (Option.some.inj hacc).symm
    subst acc
    have ok : Crypto.RISCV64.Access.read loc w ∈ Crypto.RISCV64.dataTrace
        (Crypto.RISCV64.callCode (bytesAt m a.bytes a.length).size) cs := by
      rw [Crypto.RISCV64.dataTrace_eq, List.mem_filter, ← count]
      exact ⟨ho, rfl⟩
    have covered := Crypto.RISCV64.call_data_footprint (shaAddress e) cs _ call (.read loc w) ok
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨off, hoff, rfl⟩ := hp
    rcases covered with ⟨start, fit, _, rfl⟩ | ⟨start, fit, _, rfl⟩ |
      ⟨start, fit, _, rfl⟩ | ⟨start, fit, _, rfl⟩
    · exact Or.inl (offsetStack _ _ _ fit hoff)
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨entry.good, ?_⟩⟩))
      change Within a.header (byteListSize a) ((toCryptoCPU s (shaPerm e.textBytes e.base)).reg 10#5 +
        BitVec.ofNat 64 start + BitVec.ofNat 64 off)
      rw [toCryptoCPU_reg, entry.a0, BitVec.add_assoc, bv_ofNat_add, addr_add_nat_eq]
      exact headerIn (start+off) (by omega)
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨entry.good, ?_⟩⟩))
      rw [inputPayload_eq h entry, BitVec.add_assoc, bv_ofNat_add, addr_add_nat_eq]
      exact payloadIn (start+off) (by omega)
    · refine Or.inr (Or.inl ?_)
      unfold shaAddress
      rw [BitVec.add_assoc, BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add]
      apply callerOffsetWithin e (placed h)
      have sz : Crypto.RISCV64.image.size = shaImageSize := by decide
      rw [sz] at fit
      have room := entry.loaded.room
      unfold shaOffset Linked.shaDelta shaImageSize at *
      omega
  | write loc w =>
    have he : acc = ⟨true, loc, w.bytes⟩ := (Option.some.inj hacc).symm
    subst acc
    have ok : Crypto.RISCV64.Access.write loc w ∈ Crypto.RISCV64.dataTrace
        (Crypto.RISCV64.callCode (bytesAt m a.bytes a.length).size) cs := by
      rw [Crypto.RISCV64.dataTrace_eq, List.mem_filter, ← count]
      exact ⟨ho, rfl⟩
    have covered := Crypto.RISCV64.call_data_footprint (shaAddress e) cs _ call (.write loc w) ok
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨off, hoff, rfl⟩ := hp
    rcases covered with ⟨start, fit, _, rfl⟩ | ⟨start, fit, _, rfl⟩
    · exact Or.inl (offsetStack _ _ _ fit hoff)
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ?_⟩))
      change Within a.out 32 ((toCryptoCPU s (shaPerm e.textBytes e.base)).reg 11#5 +
        BitVec.ofNat 64 start + BitVec.ofNat 64 off)
      rw [toCryptoCPU_reg, entry.a1, BitVec.add_assoc, bv_ofNat_add, addr_add_nat_eq]
      exact addrWithin a.out 32 (start+off) h.entry.2.2.2.2.2.1 (by omega)

end Lantern.Proofs.RISCV64.lantern_sha256_at
