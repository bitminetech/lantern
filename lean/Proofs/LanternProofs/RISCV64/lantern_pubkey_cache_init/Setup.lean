import LanternProofs.RISCV64.lantern_pubkey_cache_init.Extent
import LanternProofs.RISCV64.lantern_pubkey_cache_init.Loop

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Reference.PubkeyCacheSize (fixedBytes exactSize maxValidators)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open lantern_pubkey_cache_size (advanceAt)

set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

structure StoreStep {canRead : Addr → Nat → Bool} {p : Preset} {b : Addr} {off : Nat}
    (c : Cursor canRead p b off) (ins : instruction) (whereAt value : Nat) where
  transition : Transition (off' := off + 4) c ins
  memory : transition.next.s.mem = storeWord c.s.mem whereAt value
  saved : ∀ r, transition.next.s.reg r = c.s.reg r
  access : accesses c.s ins = [⟨true, addr whereAt, 8⟩]

private theorem takeStore {e : Env} {m : Reference.Memory} {a : Args} {off : Nat}
    (ha : admitted e m a) (he : Entry m a)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent)
    (c : Cursor e.canRead a.preset e.base off) (i : Fin 42) (hof : off = 4 * i.val)
    (src base : Reg) (imm : BitVec 12)
    (lookup : (instructions a.preset)[i.val]! = write64 src base imm)
    (w : WordWrite) (whereAt : c.s.reg base + imm.signExtend 64 = addr (a.cache + w.1))
    (value : c.s.reg src = addr w.2) (hvalue : w.2 < 2 ^ 64)
    (hw : w ∈ fixedWrites a.preset (u64At m a.validators)) :
    Nonempty (StoreStep c (write64 src base imm) (a.cache + w.1) w.2) := by
  obtain ⟨hf, win, hal, allowed⟩ := writeWord ha he _ hsize (List.mem_append_left _ hw)
  have hm : (cpuStep c.s (write64 src base imm)).mem = store64Mem c.s.mem (addr (a.cache + w.1)) (addr w.2) := by
    change store64Mem c.s.mem (c.s.reg base + imm.signExtend 64) (c.s.reg src) = _
    rw [whereAt, value]
  obtain ⟨t⟩ := takeStep c i hof lookup
    (retireStore _ _ c.agree c.board src base imm (by rwa [whereAt]) (by rwa [whereAt]))
    (advanceAt c.pc 4)
    (hm.symm ▸ keepImage c.placed hf _ (fun q hq hcode =>
      ha.2.dataApart q (allowed q hq) (by simpa only [image, ha.1.size] using hcode)))
  refine ⟨⟨t, ?_, ?_, ?_⟩⟩
  · rw [t.cpu, hm]
    exact exactStore _ _ _ hf hvalue
  · intro r
    rw [t.cpu]
    rfl
  · change ([⟨true, c.s.reg base + imm.signExtend 64, 8⟩] : List DataAccess) = _
    rw [whereAt]

def fixedEvents (e : Env) (a : Args) : List Event :=
  [plain e 68, plain e 72 [⟨true, addr (a.cache + 8), 8⟩], plain e 76 [⟨true, addr (a.cache + 16), 8⟩],
    plain e 80 [⟨true, addr (a.cache + 24), 8⟩], plain e 84 [⟨true, addr (a.cache + sigUsed), 8⟩],
    plain e 88, plain e 92, plain e 96 [⟨true, addr (a.cache + sigRoom), 8⟩],
    plain e 100, plain e 104, plain e 108, plain e 112 [⟨true, addr (a.cache + syncValid), 8⟩]]

def cursorEvents (e : Env) : List Event := [plain e 116, plain e 120, plain e 124]

structure Setup (e : Env) (m : Reference.Memory) (a : Args) {p : Prefix e m a} (q : Extent e m a p) where
  ready : LoopState e a m 0 (u64At m a.validators)
  steps : Segment q.cur ready.cur (fixedEvents e a ++ cursorEvents e)

theorem replaySetup {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a) (he : Entry m a)
    (p : Prefix e m a) (q : Extent e m a p)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent) :
    Nonempty (Setup e m a q) := by
  let n := u64At m a.validators
  let f := fixedBytes a.preset
  have hpc0 : shortPC a.preset n a.extent = 68 := ite_eq_right (Nat.not_lt_of_ge hsize)
  let c0 : Cursor e.canRead a.preset e.base 68 := q.cur.atIndex hpc0
  have eq0 : c0.s = q.cur.s := q.cur.atIndex_cpu hpc0
  have h0 : Unchanged e m c0.s := eq0.symm ▸ q.unchanged
  have n0 : c0.s.reg 5 = addr n := eq0.symm ▸ q.count
  have f0 : c0.s.reg 28 = addr f := eq0.symm ▸ q.fixed
  have fFit : f < 2 ^ 64 := (show ∀ p, fixedBytes p < 2 ^ 64 by intro p; cases p <;> decide) _
  have nFit : n < 2 ^ 64 := PubkeyCacheSize.u64At_lt _ _
  have large : 152 ≤ f := (show ∀ p, 152 ≤ fixedBytes p by intro p; cases p <;> decide) _
  let m0 := m
  obtain ⟨t1⟩ := takePut c0 ⟨17, by decide⟩ rfl (ins := addi 7 0 128) (by cases a.preset <;> rfl)
    7 (addr validatorStride) (retireAddi _ _ c0.agree c0.board 7 0 128)
    (by rw [validatorStride_eq]; rfl)
  let c1 := t1.next
  have h1 := h0.put t1 (fun _ h => h.2.2.1)
  have n1 : c1.s.reg 5 = addr n := (t1.other (by decide : (5 : Reg) ≠ 7)).trans n0
  have f1 : c1.s.reg 28 = addr f := (t1.other (by decide : (28 : Reg) ≠ 7)).trans f0
  have r1 : c1.s.reg 7 = addr validatorStride := t1.get (by decide)
  have e1 := t1.transition.segment rfl (eventAt c0 _ h0.sp (access := []) rfl)
  let m1 := storeWord m0 (a.cache + 8) validatorStride
  obtain ⟨t2⟩ := takeStore ha he hsize c1 ⟨18, by decide⟩ rfl 7 11 8
    (by cases a.preset <;> rfl) (8, validatorStride)
    (by rw [show (8 : BitVec 12).signExtend 64 = addr 8 from rfl, h1.cache ha, ← BitVec.ofNat_add])
    r1 (by change validatorStride < 2 ^ 64; decide) (by unfold fixedWrites; exact List.mem_cons_self)
  let c2 := t2.transition.next
  have h2 : Unchanged e m1 c2.s := ⟨by rw [t2.memory, h1.memory],
    fun r hr => (t2.saved r).trans (h1.saved r hr)⟩
  have n2 : c2.s.reg 5 = addr n := (t2.saved 5).trans n1
  have f2 : c2.s.reg 28 = addr f := (t2.saved 28).trans f1
  have e2 := t2.transition.segment rfl (eventAt c1 _ h1.sp t2.access)
  let m2 := storeWord m1 (a.cache + 16) f
  obtain ⟨t3⟩ := takeStore ha he hsize c2 ⟨19, by decide⟩ rfl 28 11 16
    (by cases a.preset <;> rfl) (16, f)
    (by rw [show (16 : BitVec 12).signExtend 64 = addr 16 from rfl, h2.cache ha, ← BitVec.ofNat_add])
    (f2) (fFit) (by unfold fixedWrites; exact List.mem_cons_of_mem _ (List.mem_cons_self))
  let c3 := t3.transition.next
  have h3 : Unchanged e m2 c3.s := ⟨by rw [t3.memory, h2.memory],
    fun r hr => (t3.saved r).trans (h2.saved r hr)⟩
  have n3 : c3.s.reg 5 = addr n := (t3.saved 5).trans n2
  have f3 : c3.s.reg 28 = addr f := (t3.saved 28).trans f2
  have e3 := t3.transition.segment rfl (eventAt c2 _ h2.sp t3.access)
  let m3 := storeWord m2 (a.cache + 24) n
  obtain ⟨t4⟩ := takeStore ha he hsize c3 ⟨20, by decide⟩ rfl 5 11 24
    (by cases a.preset <;> rfl) (24, n)
    (by rw [show (24 : BitVec 12).signExtend 64 = addr 24 from rfl, h3.cache ha, ← BitVec.ofNat_add])
    (n3) (nFit) (by unfold fixedWrites; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  let c4 := t4.transition.next
  have h4 : Unchanged e m3 c4.s := ⟨by rw [t4.memory, h3.memory],
    fun r hr => (t4.saved r).trans (h3.saved r hr)⟩
  have n4 : c4.s.reg 5 = addr n := (t4.saved 5).trans n3
  have f4 : c4.s.reg 28 = addr f := (t4.saved 28).trans f3
  have e4 := t4.transition.segment rfl (eventAt c3 _ h3.sp t4.access)
  let m4 := storeWord m3 (a.cache + sigUsed) 0
  obtain ⟨t5⟩ := takeStore ha he hsize c4 ⟨21, by decide⟩ rfl 0 11 32
    (by cases a.preset <;> rfl) (sigUsed, 0)
    (by rw [show (32 : BitVec 12).signExtend 64 = addr 32 from rfl, h4.cache ha, ← BitVec.ofNat_add])
    rfl (by decide) (by unfold fixedWrites; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  let c5 := t5.transition.next
  have h5 : Unchanged e m4 c5.s := ⟨by rw [t5.memory, h4.memory],
    fun r hr => (t5.saved r).trans (h4.saved r hr)⟩
  have n5 : c5.s.reg 5 = addr n := (t5.saved 5).trans n4
  have f5 : c5.s.reg 28 = addr f := (t5.saved 28).trans f4
  have e5 := t5.transition.segment rfl (eventAt c4 _ h4.sp t5.access)
  obtain ⟨t6⟩ := takePut c5 ⟨22, by decide⟩ rfl (ins := lui 7 0x2000) (by cases a.preset <;> rfl)
    7 (addr 33554432) (retireLui _ _ c5.agree c5.board 7 0x2000)
    (by rfl)
  let c6 := t6.next
  have h6 := h5.put t6 (fun _ h => h.2.2.1)
  have n6 : c6.s.reg 5 = addr n := (t6.other (by decide : (5 : Reg) ≠ 7)).trans n5
  have f6 : c6.s.reg 28 = addr f := (t6.other (by decide : (28 : Reg) ≠ 7)).trans f5
  have r6 : c6.s.reg 7 = addr 33554432 := t6.get (by decide)
  have e6 := t6.transition.segment rfl (eventAt c5 _ h5.sp (access := []) rfl)
  obtain ⟨t7⟩ := takePut c6 ⟨23, by decide⟩ rfl (ins := addi 7 7 (-16)) (by cases a.preset <;> rfl)
    7 (addr sigRoomBytes) (retireAddi _ _ c6.agree c6.board 7 7 (-16))
    (by change cpuPut (cpuAdvance c6.s 4) 7 (c6.s.reg 7 + (-16 : BitVec 12).signExtend 64) = _; rw [r6]; rfl)
  let c7 := t7.next
  have h7 := h6.put t7 (fun _ h => h.2.2.1)
  have n7 : c7.s.reg 5 = addr n := (t7.other (by decide : (5 : Reg) ≠ 7)).trans n6
  have f7 : c7.s.reg 28 = addr f := (t7.other (by decide : (28 : Reg) ≠ 7)).trans f6
  have r7 : c7.s.reg 7 = addr sigRoomBytes := t7.get (by decide)
  have e7 := t7.transition.segment rfl (eventAt c6 _ h6.sp (access := []) rfl)
  let m5 := storeWord m4 (a.cache + sigRoom) sigRoomBytes
  obtain ⟨t8⟩ := takeStore ha he hsize c7 ⟨24, by decide⟩ rfl 7 11 40
    (by cases a.preset <;> rfl) (sigRoom, sigRoomBytes)
    (by rw [show (40 : BitVec 12).signExtend 64 = addr 40 from rfl, h7.cache ha, ← BitVec.ofNat_add])
    (r7) (by decide) (by unfold fixedWrites; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  let c8 := t8.transition.next
  have h8 : Unchanged e m5 c8.s := ⟨by rw [t8.memory, h7.memory],
    fun r hr => (t8.saved r).trans (h7.saved r hr)⟩
  have n8 : c8.s.reg 5 = addr n := (t8.saved 5).trans n7
  have f8 : c8.s.reg 28 = addr f := (t8.saved 28).trans f7
  have e8 := t8.transition.segment rfl (eventAt c7 _ h7.sp t8.access)
  obtain ⟨t9⟩ := takePut c8 ⟨25, by decide⟩ rfl (ins := lui 7 0x2000) (by cases a.preset <;> rfl)
    7 (addr 33554432) (retireLui _ _ c8.agree c8.board 7 0x2000)
    (by rfl)
  let c9 := t9.next
  have h9 := h8.put t9 (fun _ h => h.2.2.1)
  have n9 : c9.s.reg 5 = addr n := (t9.other (by decide : (5 : Reg) ≠ 7)).trans n8
  have f9 : c9.s.reg 28 = addr f := (t9.other (by decide : (28 : Reg) ≠ 7)).trans f8
  have r9 : c9.s.reg 7 = addr 33554432 := t9.get (by decide)
  have e9 := t9.transition.segment rfl (eventAt c8 _ h8.sp (access := []) rfl)
  obtain ⟨t10⟩ := takePut c9 ⟨26, by decide⟩ rfl (ins := addi 7 7 32) (by cases a.preset <;> rfl)
    7 (addr syncValid) (retireAddi _ _ c9.agree c9.board 7 7 32)
    (by change cpuPut (cpuAdvance c9.s 4) 7 (c9.s.reg 7 + (32 : BitVec 12).signExtend 64) = _; rw [r9]; rfl)
  let c10 := t10.next
  have h10 := h9.put t10 (fun _ h => h.2.2.1)
  have n10 : c10.s.reg 5 = addr n := (t10.other (by decide : (5 : Reg) ≠ 7)).trans n9
  have f10 : c10.s.reg 28 = addr f := (t10.other (by decide : (28 : Reg) ≠ 7)).trans f9
  have r10 : c10.s.reg 7 = addr syncValid := t10.get (by decide)
  have e10 := t10.transition.segment rfl (eventAt c9 _ h9.sp (access := []) rfl)
  obtain ⟨t11⟩ := takePut c10 ⟨27, by decide⟩ rfl (ins := add 7 11 7) (by cases a.preset <;> rfl)
    7 (addr (a.cache + syncValid)) (retireAdd _ _ c10.agree c10.board 7 11 7)
    (by change cpuPut (cpuAdvance c10.s 4) 7 (c10.s.reg 11 + c10.s.reg 7) = _; rw [r10, h10.cache ha, ← BitVec.ofNat_add])
  let c11 := t11.next
  have h11 := h10.put t11 (fun _ h => h.2.2.1)
  have n11 : c11.s.reg 5 = addr n := (t11.other (by decide : (5 : Reg) ≠ 7)).trans n10
  have f11 : c11.s.reg 28 = addr f := (t11.other (by decide : (28 : Reg) ≠ 7)).trans f10
  have r11 : c11.s.reg 7 = addr (a.cache + syncValid) := t11.get (by decide)
  have e11 := t11.transition.segment rfl (eventAt c10 _ h10.sp (access := []) rfl)
  let m6 := storeWord m5 (a.cache + syncValid) 0
  obtain ⟨t12⟩ := takeStore ha he hsize c11 ⟨28, by decide⟩ rfl 0 7 0
    (by cases a.preset <;> rfl) (syncValid, 0)
    (by rw [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, r11])
    rfl (by decide) (by unfold fixedWrites; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
  let c12 := t12.transition.next
  have h12 : Unchanged e m6 c12.s := ⟨by rw [t12.memory, h11.memory],
    fun r hr => (t12.saved r).trans (h11.saved r hr)⟩
  have n12 : c12.s.reg 5 = addr n := (t12.saved 5).trans n11
  have f12 : c12.s.reg 28 = addr f := (t12.saved 28).trans f11
  have e12 := t12.transition.segment rfl (eventAt c11 _ h11.sp t12.access)
  obtain ⟨t13⟩ := takePut c12 ⟨29, by decide⟩ rfl (ins := addi 28 28 (-152)) (by cases a.preset <;> rfl)
    28 (addr (f - 152)) (retireAddi _ _ c12.agree c12.board 28 28 (-152))
    (by
      change cpuPut (cpuAdvance c12.s 4) 28 (c12.s.reg 28 + (-152 : BitVec 12).signExtend 64) = _
      rw [f12]
      have partition : f - 152 + 152 = f := Nat.sub_add_cancel large
      have parts : addr f = addr (f - 152) + addr 152 := by
        rw [← BitVec.ofNat_add]
        exact congrArg addr partition.symm
      rw [parts, BitVec.add_assoc]
      rw [show addr 152 + (-152 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero])
  let c13 := t13.next
  have h13 := h12.put t13 (fun _ h => h.2.2.2.2.1)
  have n13 : c13.s.reg 5 = addr n := (t13.other (by decide : (5 : Reg) ≠ 28)).trans n12
  have r13 : c13.s.reg 28 = addr (f - 152) := t13.get (by decide)
  have e13 := t13.transition.segment rfl (eventAt c12 _ h12.sp (access := []) rfl)
  obtain ⟨t14⟩ := takePut c13 ⟨30, by decide⟩ rfl (ins := add 7 11 28) (by cases a.preset <;> rfl)
    7 (addr (cursor a 0)) (retireAdd _ _ c13.agree c13.board 7 11 28)
    (by change cpuPut (cpuAdvance c13.s 4) 7 (c13.s.reg 11 + c13.s.reg 28) = _; rw [h13.cache ha, r13, ← BitVec.ofNat_add]; rfl)
  let c14 := t14.next
  have h14 := h13.put t14 (fun _ h => h.2.2.1)
  have n14 : c14.s.reg 5 = addr n := (t14.other (by decide : (5 : Reg) ≠ 7)).trans n13
  have r14 : c14.s.reg 7 = addr (cursor a 0) := t14.get (by decide)
  have e14 := t14.transition.segment rfl (eventAt c13 _ h13.sp (access := []) rfl)
  let br := branch 5 0 20 .BEQ
  have zero : c14.s.reg 5 = 0#64 ↔ n = 0 := by
    rw [n14]
    constructor
    · intro h
      have hnat := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFit] at hnat
    · intro hn
      rw [hn]
  have pc : (cpuStep c14.s br).pc = e.base + addr (loopPC n) := by
    change (branchState c14.s (c14.s.reg 5 = 0#64) 20).pc = _
    unfold loopPC
    by_cases h : n = 0
    · rw [branchState, ite_eq_left (zero.2 h), ite_eq_left h]
      change c14.s.pc + addr 20 = _
      rw [c14.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [branchState, ite_eq_right (fun hit => h (zero.1 hit)), ite_eq_right h]
      exact advanceAt c14.pc 4
  have hm : (cpuStep c14.s br).mem = c14.s.mem := by
    change (branchState c14.s (c14.s.reg 5 = 0#64) 20).mem = _
    exact branchState_mem _ _ _
  obtain ⟨t15⟩ := takeStep c14 ⟨31, by decide⟩ rfl (ins := br) (by cases a.preset <;> rfl)
    (retireEquality _ _ c14.agree c14.board 5 0 20 false (branchAlign c14 (by decide) (by decide) 20 (by decide)))
    pc (hm.symm ▸ c14.placed)
  have keep (r : Reg) : t15.next.s.reg r = c14.s.reg r := by
    rw [t15.cpu]
    change (branchState c14.s (c14.s.reg 5 = 0#64) 20).reg r = _
    exact branchState_reg _ _ _ _
  have hmem : t15.next.s.mem = applyWrites m a.cache (fixedWrites a.preset n ++ entryWrites a.preset 0) := by
    rw [t15.cpu, hm, h14.memory]
    rfl
  let ready : LoopState e a m 0 n := ⟨t15.next, (keep 7).trans r14, (keep 5).trans n14,
    fun r h5 h6 h7 h10 h28 h29 => (keep r).trans (h14.saved r ⟨h5, h6, h7, h10, h28, h29⟩), hmem⟩
  have e15 := t15.segment rfl (eventAt c14 br h14.sp (access := []) rfl)
  have seg := e1.append (e2.append (e3.append (e4.append (e5.append (e6.append (e7.append (e8.append (e9.append (e10.append (e11.append (e12.append (e13.append (e14.append (e15))))))))))))))
  refine ⟨⟨ready, ?_⟩⟩
  exact Segment.rebaseStart hpc0 seg

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init
