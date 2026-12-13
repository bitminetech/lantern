import LanternProofs.RISCV64.lantern_sha256_at.Exec

/-! Bridge the actual linked scalar Sail SHA call and its three header words to EthLib. -/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sha256_at

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.Sha256At
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.CryptoCall
open Lantern.Proofs.RISCV64.lantern_sha256_at.Steps
def shaPerm := Lantern.RISCV64.lantern_sha256_short.shaPerm

set_option maxRecDepth 16384
set_option linter.unusedSimpArgs false

structure ShaEntry (e : Env) (m : Reference.Memory) (a : Args) (s : CPU) : Prop where
  good : validSize a
  pc : s.pc = shaAddress e
  ra : s.reg 1#5 = e.base + 46#64
  sp : s.reg 2#5 = stackSlot e
  a0 : s.reg 10#5 = addr a.header
  a1 : s.reg 11#5 = addr a.out
  pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded e.base e.textBytes s.mem
  outside : ∀ p, ¬stack e p → ¬Within a.header 24 p → s.mem p = m p
  slotRa : read64Mem s.mem (stackSlot e) = e.cpu.reg 1#5
  size : HoldsU64 s.mem a.header (byteListSize a)
  offset : HoldsU64 s.mem (a.header + 8) (a.bytes - a.header)
  count : HoldsU64 s.mem (a.header + 16) a.length

structure ShaExit (e : Env) (m : Reference.Memory) (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.base + 46#64
  status : s.reg 10#5 = 0
  sp : s.reg 2#5 = stackSlot e
  pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded e.base e.textBytes s.mem
  slotRa : read64Mem s.mem (stackSlot e) = e.cpu.reg 1#5
  result : Sha256At.result m a Status.OK s.mem
  outside : ∀ p, ¬Within a.header 24 p → ¬Within a.out 32 p → ¬stack e p → s.mem p = m p

private theorem step_perm (i : Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) (p : Addr) :
    (i.step s).mem.perm p = s.mem.perm p := by
  unfold Crypto.RISCV64.Instruction.step
  cases i.op with
  | store w _ _ _ =>
    cases w <;> simp [Crypto.RISCV64.Width.store, Crypto.RISCV64.CPU.write, Arm64.Memory.write32, Arm64.Memory.write64]
  | branch test lhs rhs _ =>
    dsimp only
    cases test.taken (s.reg lhs) (s.reg rhs) <;> rfl
  | _ => rfl

private theorem run_perm (code : List Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) (p : Addr) :
    (Crypto.RISCV64.run code s).mem.perm p = s.mem.perm p := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => exact (ih (i.step s)).trans (step_perm i s p)


private theorem sha_image_size : Crypto.RISCV64.image.size = shaImageSize := by decide
private theorem sha_code_end : Crypto.RISCV64.codeEnd = 0x416 := rfl

private theorem shaPerm_isSome_iff (eBase a : Addr) :
    (shaPerm textSize eBase a).isSome = ramWindowPred a 1 := by
  unfold shaPerm Lantern.RISCV64.lantern_sha256_short.shaPerm ramWindowPred
  by_cases hw : RAMWindow a 1
  · simp [hw]; split <;> rfl
  · simp [hw]

private theorem shaPerm_isSome_iff_true (eBase a : Addr) :
    (shaPerm textSize eBase a).isSome = true ↔ RAMWindow a 1 := by
  rw [shaPerm_isSome_iff, ramWindowPred, decide_eq_true_eq]

private theorem perm_rwx_rx : Arm64.Perm.rx.rwx = Arm64.Perm.rx := rfl
private theorem perm_rwx_rw : Arm64.Perm.rw.rwx = Arm64.Perm.rw := rfl

private theorem shaPerm_mem_perm_rx (eBase : Addr) (s : CPU) (a : Addr)
    (hw : RAMWindow a 1) (hin : eBase.toNat ≤ a.toNat ∧ a.toNat < eBase.toNat + textSize) :
    (toCryptoCPU s (shaPerm textSize eBase)).mem.perm a = some Arm64.Perm.rx := by
  unfold toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn
  simp [shaPerm, Lantern.RISCV64.lantern_sha256_short.shaPerm, hw, hin, perm_rwx_rx]

private theorem shaPerm_mem_perm_rw (eBase : Addr) (s : CPU) (a : Addr)
    (hw : RAMWindow a 1) (hout : ¬(eBase.toNat ≤ a.toNat ∧ a.toNat < eBase.toNat + textSize)) :
    (toCryptoCPU s (shaPerm textSize eBase)).mem.perm a = some Arm64.Perm.rw := by
  unfold toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn
  simp [shaPerm, Lantern.RISCV64.lantern_sha256_short.shaPerm, hw, hout, perm_rwx_rw]


private theorem crypto_to_scalarBoard {m : SailMachine}
    (bc : Crypto.RISCV64.SailPort.ScalarBoard m) : ScalarBoard m :=
  ⟨bc.misa, bc.privilege, bc.status, bc.security, bc.pmpConfig, bc.pmpAddresses, bc.htif, bc.pma⟩


private theorem pc_mod2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hoff : off < textSize) (hoff2 : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hplaced.noWrap
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

private theorem shaAddress_toNat {e : Env}
    (hp : RAMWindow e.base e.textBytes) (hr : 64 + shaImageSize ≤ e.textBytes) :
    (shaAddress e).toNat = e.base.toNat + shaOffset e.textBytes := by
  have := hp.noWrap
  unfold shaAddress
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold shaOffset Linked.shaDelta shaImageSize at *; omega),
    Nat.mod_eq_of_lt (by unfold shaOffset Linked.shaDelta shaImageSize at *; omega)]


private theorem bytesAt_get!_local (m : Lantern.Reference.Memory) (a n k : Nat) (hk : k < n) :
    (bytesAt m a n).get! k = byteAt m (a + k) := by
  have hsz : k < (bytesAt m a n).data.size := by
    change k < (bytesAt m a n).size; rw [bytesAt_size]; exact hk
  change (bytesAt m a n).data[k]! = byteAt m (a + k)
  rw [getElem!_pos (bytesAt m a n).data k hsz]
  change (List.map (fun i => byteAt m (a + i)) (List.range n)).toArray[k]'(by simp [hk]) = byteAt m (a + k)
  simp

private theorem callPreserves {before out : Crypto.RISCV64.CPU} {msg : Crypto.Reference.ByteList}
    (result : Crypto.RISCV64.CallResult before out msg) {r : Nat} (hr : r ∈ lp64dPreservedRegs)
    (notSP : r ≠ 2) : out.reg (BitVec.ofNat 5 r) = before.reg (BitVec.ofNat 5 r) := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    first
    | contradiction
    | exact result.untouched _ (by decide)
    | exact congrArg (fun v : Vector Addr 8 => v[0]) result.restored
    | exact congrArg (fun v : Vector Addr 8 => v[1]) result.restored
    | exact congrArg (fun v : Vector Addr 8 => v[2]) result.restored
    | exact congrArg (fun v : Vector Addr 8 => v[3]) result.restored
    | exact congrArg (fun v : Vector Addr 8 => v[4]) result.restored
    | exact congrArg (fun v : Vector Addr 8 => v[5]) result.restored
    | exact congrArg (fun v : Vector Addr 8 => v[6]) result.restored
    | exact congrArg (fun v : Vector Addr 8 => v[7]) result.restored

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem runSha {e : Env} {m : Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {ms : SailMachine} {ss : CPU} (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms ss)
    (hse : ShaEntry e m a ss) :
    ∃ ms', ScalarBoard ms' ∧ StateAgrees ramWindowPred ms' (shaAfter e.textBytes e.base ss) ∧
      SystemRegistersAgree ms ms' ∧
      ShaExit e m a (shaAfter e.textBytes e.base ss) ∧
      (sailRunToReturn (Crypto.RISCV64.callSteps (shaCount ss))).run ms = .ok true ms' ∧
      Crypto.RISCV64.CallEntry (shaAddress e) (toCryptoCPU ss (shaPerm e.textBytes e.base))
        (bytesAt m a.bytes a.length) := by
  have ha := hr.valid
  have he := hr.entry
  have hbCount := hse.good.1
  have heSize := hse.good.2
  have hbd : e.bound = 496 := ha.stackBound
  have hstkRam := stackRAM hr
  obtain ⟨hstkLo, hstkHi⟩ := hstkRam
  have hplaced := placed hr
  have hbase8 : e.base.toNat % 8 = 0 := hr.fixed.2.2.2.1
  have cap := hse.loaded.room
  obtain ⟨hHdr8, hBytes8, hHdrLe, hBytesLt, hdigest8, hdigestFit,
    _, _, _, _, _, hdrOut, avail⟩ := he
  obtain ⟨hBytesFits, hApart⟩ := avail hse.good
  let extent := byteListSize a
  have hHdr24 : Fits a.header 24 := by unfold Fits; omega
  have hHdrFit : Fits a.header extent := by unfold Fits at hBytesFits ⊢; dsimp [extent, byteListSize]; omega
  have hHdrLt : a.header < 2 ^ 64 := by omega
  have hOutLt : a.out < 2 ^ 64 := by unfold Fits at hdigestFit; omega
  have hHdrNat : (addr a.header).toNat = a.header := Nat.mod_eq_of_lt hHdrLt
  have hOutNat : (addr a.out).toNat = a.out := Nat.mod_eq_of_lt hOutLt
  let shaBase := shaAddress e
  let cs := toCryptoCPU ss (shaPerm e.textBytes e.base)
  let msg := byteListAt ss.mem a.header
  have hu0 : u64At ss.mem a.header = extent := hse.size.2
  have hu8 : u64At ss.mem (a.header + 8) = a.bytes - a.header := hse.offset.2
  have hu16 : u64At ss.mem (a.header + 16) = a.length := hse.count.2
  have hmsg_hdr : ByteListHeader ss.mem a.header :=
    ⟨hHdr8, by rw [listOffset, hu8]; omega, by rw [listOffset, hu8]; omega,
      by rw [listOffset, listCount, listSize, hu8, hu16, hu0]; exact le_rfl,
      by rw [listSize, hu0]; exact hHdrFit⟩
  have hmsg_wf : msg.WellFormed := byteListAt_wellFormed ss.mem a.header hmsg_hdr
  have hmsg_sz : msg.size = extent := by dsimp only [msg]; rw [byteListAt_size]; exact hu0
  have hmsg_off : msg.offset = a.bytes - a.header := by dsimp only [msg]; rw [byteListAt_offset]; exact hu8
  have hmsg_len : msg.bytes.size = a.length := by
    dsimp only [msg]
    rw [byteListAt_bytes, byteListBytes, bytesAt_size]
    exact hu16
  have hpayloadSame (i : Nat) (hi : i < a.length) : ss.mem (addr (a.bytes + i)) = m (addr (a.bytes + i)) := by
    have hinside := addrWithin a.bytes a.length i hBytesFits hi
    have hExtent : Within a.header extent (addr (a.bytes + i)) := by
      unfold Within at hinside ⊢; dsimp [extent, byteListSize]; omega
    have noStack : ¬stack e (addr (a.bytes + i)) := fun hw =>
      (ha.stackApart _ hw).2.1 (Or.inr ⟨hse.good, hExtent⟩)
    have noHdr : ¬Within a.header 24 (addr (a.bytes + i)) := by unfold Within at hinside ⊢; omega
    exact hse.outside _ noStack noHdr
  have hmsg_eq_bytesAt : msg.bytes = bytesAt m a.bytes a.length := by
    dsimp only [msg]
    rw [byteListAt_bytes]
    exact byteListBytes_eq_bytesAt m ss.mem a.header a.bytes a.length (by omega) hu8 hu16 hpayloadSame
  have hcount_eq : shaCount ss = a.length := by
    unfold shaCount Lantern.RISCV64.lantern_sha256_short.shaCallCount
    rw [hse.a0, addr_add_nat_eq, read64Mem_eq_ofNat_u64At ss.mem _ (by unfold Fits; omega), hu16]
    exact Nat.mod_eq_of_lt (by omega)
  have hShaRoom := hse.loaded.room
  have hShaEnd : shaOffset e.textBytes + shaImageSize = e.textBytes := by
    unfold shaOffset Linked.shaDelta shaImageSize at *; omega
  have hshaBase_align : shaBase.toNat % 8 = 0 := by
    change (shaAddress e).toNat % 8 = 0
    rw [shaAddress_toNat hplaced hShaRoom]
    have hOff := hr.fixed.2.1
    omega
  have hshaImg_win : RAMWindow shaBase Crypto.RISCV64.image.size := by
    rw [sha_image_size]
    exact hplaced.offset (k := shaOffset e.textBytes) (size := shaImageSize) (by omega)
  have hwin_in128 : RAMWindow (ss.reg 10#5) extent := by
    rw [hse.a0]
    apply readWindow hHdrFit (by dsimp [extent, byteListSize]; omega)
    intro p hp
    exact hr.fixed.2.2.2.2.2.2.2.2.2.1 ▸ ha.readPerm p (Or.inr ⟨hse.good, hp⟩)
  have hwin_out32 : RAMWindow (ss.reg 11#5) 32 := by
    rw [hse.a1]
    apply readWindow hdigestFit (by decide)
    intro p hp
    exact hr.fixed.2.2.2.2.2.2.2.2.2.1 ▸ (ha.writePerm p (Or.inr hp)).1
  have hwin_stk480 : RAMWindow (Crypto.RISCV64.entryStack cs) 480 := by
    change RAMWindow (cs.reg 2#5 - 480#64) 480
    rw [toCryptoCPU_reg, hse.sp, stackSlot]
    rw [show e.cpu.reg 2#5 - 16#64 - 480#64 = e.cpu.reg 2#5 - 496#64 from by bv_omega]
    unfold RAMWindow
    rw [stack_sub_toNat _ 496 (by omega)]; exact ⟨by omega, by omega⟩
  have hsha_perm_rx (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      cs.mem.perm (shaBase + BitVec.ofNat 64 j) = some Arm64.Perm.rx := by
    rw [sha_image_size] at hj
    have hno := hplaced.noWrap
    have hj_win : RAMWindow (shaBase + BitVec.ofNat 64 j) 1 := by
      change RAMWindow (e.base + BitVec.ofNat 64 (shaOffset e.textBytes) + BitVec.ofNat 64 j) 1
      rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.offset (k := shaOffset e.textBytes + j) (size := 1) (by omega)
    have hj_in : e.base.toNat ≤ (shaBase + BitVec.ofNat 64 j).toNat ∧
        (shaBase + BitVec.ofNat 64 j).toNat < e.base.toNat + e.textBytes := by
      have hj_to : (shaBase + BitVec.ofNat 64 j).toNat = e.base.toNat + (shaOffset e.textBytes + j) := by
        dsimp only [shaBase, shaAddress]
        rw [BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hj_to]
      omega
    exact shaPerm_mem_perm_rx e.base ss _ hj_win hj_in
  have hcs_sp_sub : Crypto.RISCV64.entryStack cs = e.cpu.reg 2#5 - 496#64 := by
    change cs.reg 2#5 - 480#64 = _
    rw [toCryptoCPU_reg, hse.sp, stackSlot, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-16#64 + -480#64 : BitVec 64) = -496#64 from rfl, ← BitVec.sub_eq_add_neg]
  have hreg_valid_of_win {p : Addr} {len : Nat} (hw : RAMWindow p len) :
      Crypto.Baseline.Region.Valid ⟨p, len⟩ := by
    have := hw.noWrap; unfold Crypto.Baseline.Region.Valid; exact this
  have hstk_bounds : ∀ p, (Crypto.RISCV64.callerStack cs).Contains p →
      (e.cpu.reg 2#5).toNat - 496 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat - 16 := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerStack, Crypto.Baseline.Region.Contains] at hp
    rw [hcs_sp_sub, stack_sub_toNat _ 496 (by omega)] at hp; omega
  have hin_bounds (p : Addr) (hp : (Crypto.RISCV64.callerInput cs extent).Contains p) :
      Within a.header extent p := by
    dsimp only [Crypto.RISCV64.callerInput, Crypto.Baseline.Region.Contains] at hp
    rwa [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hHdrNat] at hp
  have stkBounds (p : Addr) (hp : (Crypto.RISCV64.callerStack cs).Contains p) : stack e p := by
    have hs := hstk_bounds p hp
    unfold stack
    rw [hbd, show (2 : Reg) = 2#5 from rfl]
    exact ⟨hs.1, by omega⟩
  have hout_bounds : ∀ p, (Crypto.RISCV64.callerOutput cs).Contains p →
      a.out ≤ p.toNat ∧ p.toNat < a.out + 32 := by
    intro p hp
    have hfits : Fits a.out 32 := hdigestFit
    dsimp only [Crypto.RISCV64.callerOutput, Crypto.Baseline.Region.Contains] at hp
    rw [show (11 : Crypto.RISCV64.Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at hp
    exact hp
  have himg_bounds : ∀ p, (Crypto.RISCV64.callerImage shaBase).Contains p →
      e.base.toNat + shaOffset e.textBytes ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerImage, Crypto.Baseline.Region.Contains, shaBase] at hp
    rw [shaAddress_toNat hplaced hShaRoom, sha_image_size] at hp
    omega
  have hdisj_stack_in : (Crypto.RISCV64.callerStack cs).Disjoint (Crypto.RISCV64.callerInput cs extent) := by
    intro p ⟨hp1, hp2⟩
    exact (ha.stackApart p (stkBounds p hp1)).2.1 (Or.inr ⟨hse.good, hin_bounds p hp2⟩)
  have hdisj_out_stk : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerStack cs) := by
    intro p ⟨hp1, hp2⟩
    exact (ha.stackApart p (stkBounds p hp2)).2.2 (Or.inr (hout_bounds p hp1))
  have hdisj_out_in : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerInput cs extent) := by
    intro p ⟨ho, hi⟩
    have h1 := hout_bounds p ho
    have h2 := hin_bounds p hi
    rcases hApart with hl | hr <;> unfold Within at h2 <;> dsimp only [extent] at * <;> omega
  have hdisj_out_img : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerImage shaBase) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hout_bounds p hp1; have h2 := himg_bounds p hp2
    exact ha.dataApart p (Or.inr h1)
      (by unfold image; unfold Within; omega)
  have hdisj_stk_img : (Crypto.RISCV64.callerStack cs).Disjoint (Crypto.RISCV64.callerImage shaBase) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hstk_bounds p hp1; have h2 := himg_bounds p hp2
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).1
      (by unfold image; unfold Within; omega)
  have hperm_read {p : Addr} (hw : RAMWindow p 1) : cs.mem.canRead p 1 = true := by
    by_cases hin : e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes
    · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.isLazyFree, Arm64.Memory.perm, cs, toCryptoCPU,
        Arm64.Memory.ofFn, shaPerm, Lantern.RISCV64.lantern_sha256_short.shaPerm, hw, hin, Arm64.Perm.rx, Arm64.Perm.rwx]
    · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.isLazyFree, Arm64.Memory.perm, cs, toCryptoCPU,
        Arm64.Memory.ofFn, shaPerm, Lantern.RISCV64.lantern_sha256_short.shaPerm, hw, hin, Arm64.Perm.rw, Arm64.Perm.rwx]
  have hperm_write {p : Addr} (hw : RAMWindow p 1) (hout : ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes)) :
      cs.mem.canWrite p 1 = true := by
    simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm,
      Arm64.Memory.perm, cs, toCryptoCPU,
      Arm64.Memory.ofFn, shaPerm, Lantern.RISCV64.lantern_sha256_short.shaPerm, hw, hout, Arm64.Perm.rw, Arm64.Perm.rwx]
  have hstk_not_img : ∀ p, (Crypto.RISCV64.callerStack cs).Contains p →
      ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes) := by
    intro p hp hin
    have h1 := hstk_bounds p hp
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).1
      (by unfold image; exact hin)
  have hout_not_img : ∀ p, (Crypto.RISCV64.callerOutput cs).Contains p →
      ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes) := by
    intro p hp hin
    have h1 := hout_bounds p hp
    exact ha.dataApart p (Or.inr h1)
      (by unfold image; exact hin)
  have hloaded_sha : Crypto.RISCV64.ImageLoaded shaBase cs.mem := by
    intro j hj
    rw [sha_image_size] at hj
    change ss.mem (shaBase + BitVec.ofNat 64 j) = Crypto.RISCV64.image[j]!.toBitVec
    dsimp only [shaBase, shaAddress]
    rw [BitVec.add_assoc, bv_ofNat_add]
    exact hse.loaded.sha j hj
  have hcs_read8 (q : Addr) : cs.mem.read8 q = ss.mem q := rfl
  have hcs_read64 (p : Addr) : cs.mem.read64 p = read64Mem ss.mem p := by
    unfold Arm64.Memory.read64 read64Mem
    simp only [hcs_read8, BitVec.add_zero]
    rfl
  have hcs_no_lazy (b : Addr) (k : Nat) : cs.mem.allNoLazyFree b k = true := by
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Arm64.Memory.allNoLazyFree
      rw [ih]
      have hlz : cs.mem.isLazyFree b = false := by
        unfold Arm64.Memory.isLazyFree cs toCryptoCPU Arm64.Memory.ofFn shaPerm Lantern.RISCV64.lantern_sha256_short.shaPerm
        by_cases hw : RAMWindow b 1
        · by_cases hin : e.base.toNat ≤ b.toNat ∧ b.toNat < e.base.toNat + e.textBytes <;>
            simp [hw, hin, Arm64.Perm.rx, Arm64.Perm.rw]
        · simp [hw]
      simp [hlz]
  have entry : Crypto.RISCV64.CallerEntry shaBase cs msg extent :=
    { layout := hmsg_wf
      size64 := by rw [hmsg_sz]; omega
      accessible := by rw [hmsg_sz]
      length := by rw [hmsg_len]; omega
      messageAligned := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hHdrNat]
        exact hHdr8
      digestAligned := by
        have hfits : Fits a.out 32 := hdigestFit
        have hlt : a.out < 2 ^ 64 := by unfold Fits at hfits; omega
        rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact hdigest8
      stackAligned := by
        have hsp := ha.spAligned
        rw [show (2 : Reg) = 2#5 from rfl] at hsp
        rw [show (2 : Reg) = 2#5 from rfl, toCryptoCPU_reg, hse.sp, stackSlot, stack_sub_toNat _ 16 (by omega)]
        omega
      stackAvailable := by
        rw [show (2 : Reg) = 2#5 from rfl, toCryptoCPU_reg, hse.sp, stackSlot, stack_sub_toNat _ 16 (by omega)]; omega
      returnAligned := by
        rw [show (1 : Reg) = 1#5 from rfl, toCryptoCPU_reg, hse.ra]
        exact pc_mod2_at hplaced hbase8 (by omega) (by decide)
      inputValid := by
        change Crypto.Baseline.Region.Valid ⟨cs.reg 10#5, extent⟩
        rw [toCryptoCPU_reg]; exact hreg_valid_of_win hwin_in128
      outputValid := by
        change Crypto.Baseline.Region.Valid ⟨cs.reg 11#5, 32⟩
        rw [toCryptoCPU_reg]; exact hreg_valid_of_win hwin_out32
      stackValid := hreg_valid_of_win hwin_stk480
      imageValid := hreg_valid_of_win hshaImg_win
      outputInput := hdisj_out_in
      outputStack := hdisj_out_stk
      outputImage := hdisj_out_img
      stackInput := hdisj_stack_in
      stackImage := hdisj_stk_img
      inputRead := fun p hp => by
        apply hperm_read
        have hrd := ha.readPerm p (Or.inr ⟨hse.good, hin_bounds p hp⟩)
        rw [hr.fixed.2.2.2.2.2.2.2.2.2.1, ramWindowPred, decide_eq_true_eq] at hrd
        exact hrd
      stackRead := fun p hp => by
        apply hperm_read
        have h := hstk_bounds p hp
        exact ⟨by omega, by omega⟩
      stackWrite := fun p hp => by
        apply hperm_write _ (hstk_not_img p hp)
        have h := hstk_bounds p hp
        exact ⟨by omega, by omega⟩
      outputWrite := fun p hp => by
        apply hperm_write _ (hout_not_img p hp)
        have ⟨hlo, hhi⟩ := hwin_out32
        have hfits : Fits a.out 32 := hdigestFit
        rw [hse.a1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at hlo hhi
        have h := hout_bounds p hp
        exact ⟨by omega, by omega⟩
      sizeValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64, read64Mem_eq_ofNat_u64At _ _ (by unfold Fits; omega), hu0, hmsg_sz]
      offsetValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64, show (8 : Addr) = 8#64 from rfl, addr_add_nat_eq, read64Mem_eq_ofNat_u64At _ _ (by unfold Fits; omega), hu8, hmsg_off]
      countValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64, show (16 : Addr) = 16#64 from rfl, addr_add_nat_eq, read64Mem_eq_ofNat_u64At _ _ (by unfold Fits; omega), hu16, hmsg_len]
      bytes := fun i => by
        have hi_n : i.val < a.length := by simpa [hmsg_len] using i.isLt
        have hbi : msg.bytes.get! i.val = byteAt m (a.bytes + i.val) := by
          rw [congrArg (fun b : ByteArray => b.get! i.val) hmsg_eq_bytesAt]
          exact bytesAt_get!_local m a.bytes a.length i.val hi_n
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hmsg_off, hse.a0, hcs_read8, addr_add_nat_eq, ← Nat.add_assoc, Nat.add_sub_cancel' (by omega : a.header ≤ a.bytes), hpayloadSame i.val hi_n, hbi]
        rfl
      pc := hse.pc
      loaded := hloaded_sha
      imageAligned := hshaBase_align
      imageRead := by
        unfold Arm64.Memory.canRead
        rw [hcs_no_lazy, Bool.and_true, Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj; rw [hsha_perm_rx j hj]; rfl
      textExecute := by
        unfold Arm64.Memory.canExec
        rw [Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj
        have hfit : Crypto.RISCV64.codeEnd + 2 ≤ Crypto.RISCV64.image.size := by rw [sha_code_end, sha_image_size]; decide
        rw [hsha_perm_rx j (by omega)]; rfl
      imageReadOnly := fun j hj => by rw [hsha_perm_rx j hj]; rfl }
  have place : Crypto.RISCV64.SailPort.CallerPlacement shaBase cs extent :=
    { input := by rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg]; exact hwin_in128
      output := by rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg]; exact hwin_out32
      stack := hwin_stk480
      imageWindow := hshaImg_win
      fetchExecutable := by
        unfold Arm64.Memory.canExec
        rw [Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj
        have hfit : Crypto.RISCV64.codeEnd + 2 ≤ Crypto.RISCV64.image.size := by rw [sha_code_end, sha_image_size]; decide
        rw [hsha_perm_rx j (by omega)]; rfl }
  obtain ⟨out, path, permissions, res, frame⟩ := Crypto.RISCV64.SailPort.sha_call_path entry
  have atStart : (cs.pc - shaBase).toNat ∈ Crypto.RISCV64.SailPort.shaStarts := by
    simpa [entry.pc] using Crypto.RISCV64.SailPort.sha_entry_boundary
  obtain ⟨final, ran, agrees, platform⟩ := Crypto.RISCV64.SailPort.run_image path permissions
    (Crypto.RISCV64.call_has_return _) place.imageWindow entry.imageAligned place.fetchExecutable
    (place.access_trace entry) atStart Crypto.RISCV64.SailPort.sha_certificate
    (scalarBoard_to_crypto hb) (stateAgrees_to_crypto hag (fun p hp => by rw [← shaPerm_isSome_iff e.base p]; exact hp))
  rw [Crypto.RISCV64.call_instruction_count, hmsg_len, ← hcount_eq] at ran
  have walked := runToReturn_lift _ ms final ran
  have outEq : out = Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCount ss)) cs := by
    have r := path.result
    rw [hmsg_len, ← hcount_eq] at r
    exact r
  have checks : Crypto.RISCV64.CallEntry (shaAddress e) cs (bytesAt m a.bytes a.length) := by
    rw [← hmsg_eq_bytesAt]
    exact entry.decoded_layout.1
  have preserveReg : SystemRegistersAgree ms final := by
    intro r hreg
    exact platform r hreg
  have agreeMem (p : Addr) (hp : ramWindowPred p 1 = true) : (out.mem.perm p).isSome = true := by
    rw [outEq, run_perm]
    unfold cs toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn shaPerm
      Lantern.RISCV64.lantern_sha256_short.shaPerm
    have hw : RAMWindow p 1 := decide_eq_true_eq.mp hp
    by_cases hin : e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes <;>
      simp [hw, hin, perm_rwx_rx, perm_rwx_rw]
  have sameCPU : shaAfter e.textBytes e.base ss = ofCryptoCPU out := by
    unfold shaAfter Lantern.RISCV64.lantern_sha256_short.shaAfterCPU
    rw [outEq]
    rfl
  refine ⟨final, crypto_to_scalarBoard ((scalarBoard_to_crypto hb).of_system platform),
    sameCPU.symm ▸ stateAgrees_of_crypto agrees agreeMem, preserveReg, ?_, walked, checks⟩
  -- Frame the caller's saved link and the constructed header, then lift the digest and ABI results.
  rw [sameCPU]
  have outside (p : Addr) (hs : ¬(Crypto.RISCV64.callerStack cs).Contains p)
      (ho : ¬Within a.out 32 p) : (ofCryptoCPU out).mem p = ss.mem p := by
    have hcell := frame p hs (fun h => ho (hout_bounds _ h))
    change out.mem.read8 p = _
    rw [← hcs_read8 p]
    exact Crypto.RISCV64.read8_same p hcell
  have hslot (p : Addr) (hp : Within ((e.cpu.reg 2#5).toNat - 16) 8 p) :
      (ofCryptoCPU out).mem p = ss.mem p :=
    outside p (fun hs => by have := hstk_bounds _ hs; unfold Within at hp; omega)
      (fun ho => (ha.stackApart _ (slotIsStack hr hp)).2.2 (Or.inr ho))
  have hHeader (p : Addr) (hp : Within a.header 24 p) : (ofCryptoCPU out).mem p = ss.mem p :=
    outside p (fun hs => (ha.stackApart _ (stkBounds _ hs)).2.2 (Or.inl hp))
      (fun ho => by have hd := hdrOut; unfold Within Apart at *; omega)
  have hDigest : HoldsBytes (ofCryptoCPU out).mem a.out (sha256Digest m a) := by
    have hvec : Vector.ofFn (fun i : Fin 32 =>
        (byteAt (ofCryptoCPU out).mem (a.out + i.val)).toBitVec) =
        (Crypto.Reference.sha256 msg).2.map UInt8.toBitVec := by
      have hd := res.digest
      rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1] at hd
      rw [← hd]
      apply Vector.ext
      intro i hi
      simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn,
        ofCryptoCPU_mem, byteAt, addr, BitVec.ofNat_add]
    have hd := holdsBytes_of_digestBytes32 (ofCryptoCPU out).mem a.out (Crypto.Reference.sha256 msg).2 hvec
    rw [crypto_sha256_digest_eq msg (by rw [hmsg_len]; exact hbCount), hmsg_eq_bytesAt] at hd
    exact hd
  have changeCell (b : Nat) (hfit : Fits b 8) (hcongr : ∀ i, i < 8 → (ofCryptoCPU out).mem (addr (b + i)) = ss.mem (addr (b + i))) :
      u64At (ofCryptoCPU out).mem b = u64At ss.mem b := by
    have hex (i : Nat) (hi : i < 8) : (ofCryptoCPU out).mem (addr b + BitVec.ofNat 64 i) = ss.mem (addr b + BitVec.ofNat 64 i) := by
      rw [addr_add_nat_eq]; exact hcongr i hi
    have same : read64Mem (ofCryptoCPU out).mem (addr b) = read64Mem ss.mem (addr b) := by
      have z := hex 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at z
      simp only [read64Mem]
      rw [hex 7 (by decide), hex 6 (by decide), hex 5 (by decide), hex 4 (by decide), hex 3 (by decide), hex 2 (by decide), hex 1 (by decide), z]
    rw [read64Mem_eq_ofNat_u64At _ _ hfit, read64Mem_eq_ofNat_u64At _ _ hfit] at same
    have nat := congrArg BitVec.toNat same
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt _ _)] using nat
  have wordSame (off : Nat) (hoff : off + 8 ≤ 24) :
      u64At (ofCryptoCPU out).mem (a.header + off) = u64At ss.mem (a.header + off) := by
    apply changeCell _ (by unfold Fits; omega)
    intro i hi; apply hHeader
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hShaResult : Sha256At.result m a Status.OK (ofCryptoCPU out).mem := by
    rw [Sha256At.result, ite_eq_left hse.good]
    exact ⟨rfl, ⟨hse.size.1, (wordSame 0 (by decide)).trans hse.size.2⟩,
      ⟨hse.offset.1, (wordSame 8 (by decide)).trans hse.offset.2⟩,
      ⟨hse.count.1, (wordSame 16 (by decide)).trans hse.count.2⟩, hDigest⟩
  have restoreLink : read64Mem (ofCryptoCPU out).mem (stackSlot e) = e.cpu.reg 1#5 := by
    rw [slotAddress hr]
    have fit : Fits ((e.cpu.reg 2#5).toNat - 16) 8 := by
      unfold Fits; have := (e.cpu.reg 2#5).isLt; omega
    rw [read64Mem_eq_ofNat_u64At _ _ fit]
    rw [changeCell _ fit (fun i hi => hslot _ (addrWithin _ _ i fit hi))]
    rw [← read64Mem_eq_ofNat_u64At _ _ fit, ← slotAddress hr]
    exact hse.slotRa
  refine ⟨res.pc.trans (by rw [show (1 : Reg) = 1#5 from rfl, toCryptoCPU_reg, hse.ra]), ?_,
    ?_, ?_, ?_, restoreLink, hShaResult, ?_⟩
  · rw [ofCryptoCPU_reg, show (10#5 : Reg) = 10 from rfl, res.status, crypto_sha256_status]
    rfl
  · rw [ofCryptoCPU_reg, show (2#5 : Reg) = 2 from rfl, res.sp, toCryptoCPU_reg]
    exact hse.sp
  · intro r hreg noSP
    rw [ofCryptoCPU_reg, ← hse.pres r hreg noSP, ← toCryptoCPU_reg]
    exact callPreserves res hreg noSP
  · apply sameImage hplaced hse.loaded
    intro p hp
    apply outside p (fun hs => (ha.stackApart p (stkBounds p hs)).1 hp)
    intro hd
    exact ha.dataApart p (Or.inr hd) hp
  · intro p hh hd hs
    exact (outside p (fun ht => hs (stkBounds p ht)) hd).trans (hse.outside p hs hh)

end Lantern.Proofs.RISCV64.lantern_sha256_at
