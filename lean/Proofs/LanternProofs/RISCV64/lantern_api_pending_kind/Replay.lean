import LanternProofs.RISCV64.lantern_api_pending_kind.Steps
import LanternProofs.RISCV64.lantern_node_pending.Facts

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_api_pending_kind

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ApiPendingKind
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending
  (addi cli cret decode_8082 mask1_eq_of_even addrAdvance addrAligned ramOfWord putOther putSelf)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

abbrev clobbered (r : Reg) : Prop := r ∈ ([5, 10, 12] : List Reg)
def Preserved (e : Env) (s : CPU) : Prop := ∀ r : Reg, ¬clobbered r → s.reg r = e.cpu.reg r

theorem Preserved.put (h : Preserved e s) (n : Nat) (rd : Reg) (v : Addr) (hr : clobbered rd) :
    Preserved e (cpuPut (cpuAdvance s n) rd v) := by
  intro r keep
  have ne : r ≠ rd := by intro eq; subst r; exact keep hr
  rw [putOther _ _ _ _ _ ne]
  exact h _ keep

theorem Preserved.sp (h : Preserved e s) : s.reg 2#5 = e.cpu.reg 2#5 := h _ (by decide)

theorem Preserved.ra (h : Preserved e s) : s.reg 1 = e.cpu.reg 1 := h _ (by decide)

theorem Preserved.out (h : Preserved e s) (ha : admitted e m a) : s.reg 11 = addr a.out :=
  (h _ (by decide)).trans (ha.2.argRegs 1 (by change 1 < 2; decide))

theorem Preserved.lp64d (h : Preserved e s) :
    ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
  intro r hr
  apply h
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

abbrev Retired (e : Env) (h : SailMachine) (s : CPU) (ins : instruction) :=
  ∃ t, stepScalar.run h = .ok (some ins) t ∧ ScalarBoard t ∧
    StateAgrees e.canRead t (cpuStep s ins) ∧ SystemRegistersAgree h t

structure Point (e : Env) (i : Nat) (tr : List Event) where
  sail : SailMachine
  cpu : CPU
  board : ScalarBoard sail
  agrees : StateAgrees e.canRead sail cpu
  code : CodePlaced e.base cpu.mem
  pc : cpu.pc = e.base + addr i
  preserved : Preserved e cpu
  walked : ∀ m s tail, SailWalk e.canRead sail cpu m s tail →
    SailWalk e.canRead e.sail e.cpu m s (tr ++ tail)
  sys : SystemRegistersAgree e.sail sail

def enter (ha : admitted e m a) : Point e 0 [] :=
  ⟨e.sail, e.cpu, ha.1.board ▸ ha.2.board, ha.1.view ▸ ha.2.view, ha.1.placed ▸ ha.2.placed,
    ha.1.offset ▸ ha.2.pc, fun _ _ => rfl, fun _ _ _ h => h, SystemRegistersAgree.refl _⟩

theorem readImage (ha : admitted e m a) : ∀ q, Within e.base.toNat 32 q → e.canRead q 1 = true :=
  ha.1.imageRead ▸ ha.2.imageRead

theorem Point.next (p : Point e i tr) (ins : instruction)
    (notRet : isRetIns ins = false) (ret : Retired e p.sail p.cpu ins)
    (code : CodePlaced e.base (cpuStep p.cpu ins).mem)
    (pc : (cpuStep p.cpu ins).pc = e.base + addr j)
    (keep : Preserved e (cpuStep p.cpu ins)) (access : accesses p.cpu ins = ac) :
    ∃ q : Point e j (tr ++ [row e i ac]), q.cpu = cpuStep p.cpu ins := by
  obtain ⟨sail, step, board, agree, sys⟩ := ret
  refine ⟨⟨sail, _, board, agree, code, pc, keep, ?_, p.sys.trans sys⟩, rfl⟩
  intro m f tail walk
  have h := GenericSailWalk.step notRet step rfl agree walk
  rw [p.pc, p.preserved.sp, access] at h
  rw [List.append_assoc]
  exact p.walked _ _ _ h

theorem Point.put (p : Point e i tr) (ins : instruction)
    (notRet : isRetIns ins = false) (ret : Retired e p.sail p.cpu ins)
    (shape : cpuStep p.cpu ins = cpuPut (cpuAdvance p.cpu n) rd v)
    (clobber : clobbered rd) (access : accesses p.cpu ins = ac) :
    ∃ q : Point e (i + n) (tr ++ [row e i ac]), q.cpu = cpuPut (cpuAdvance p.cpu n) rd v := by
  obtain ⟨q, hq⟩ := p.next ins notRet ret
    (by rw [shape, cpuPut_mem, cpuAdvance_mem]; exact p.code)
    (by rw [shape, cpuPut_pc]; exact addrAdvance p.pc n)
    (by rw [shape]; exact p.preserved.put n rd v clobber) access
  exact ⟨q, hq.trans shape⟩

theorem Point.jump (p : Point e i tr) (ins : instruction)
    (notRet : isRetIns ins = false) (ret : Retired e p.sail p.cpu ins)
    (shape : cpuStep p.cpu ins = {p.cpu with pc := e.base + addr j})
    (access : accesses p.cpu ins = []) :
    ∃ q : Point e j (tr ++ [row e i []]), q.cpu = {p.cpu with pc := e.base + addr j} := by
  obtain ⟨q, hq⟩ := p.next ins notRet ret (shape ▸ p.code)
    (by rw [shape]) (shape ▸ p.preserved) access
  exact ⟨q, hq.trans shape⟩

theorem codePreserved (ha : admitted e m a) (he : Entry m a)
    (hc : CodePlaced e.base mem) (v : Addr) :
    CodePlaced e.base (store64Mem mem (addr a.out) v) := by
  refine ⟨hc.1, hc.2.1, fun i hi => ?_⟩
  have hw : image e (e.base + addr i) := by
    have hfit := hc.1.noWrap
    unfold image Within
    rw [ha.1.size, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [store64Mem_outside _ _ _ he.outFits _ (fun h => ha.2.dataApart _ h hw), hc.2.2 i hi]

structure Replay (e : Env) (a : Args) (k : Kind) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e a k)
  memory : final.cpu.mem = store64Mem e.cpu.mem (addr a.out) (addr k.number)
  status : final.cpu.reg 10 = 0
  abi : Returned e final ∧ SystemRegistersAgree e.sail final.sail

private theorem finish (ha : admitted e m a) (he : Entry m a) (p : Point e 26 tr) (k : Kind)
    (hm : p.cpu.mem = e.cpu.mem) (value : p.cpu.reg 10 = addr k.number)
    (trace : events e a k = tr ++ [eventAt e a 26, eventAt e a 28, eventAt e a 30]) :
    Nonempty (Replay e a k) := by
  have out := p.preserved.out ha
  have can (i : Nat) (hi : i < 8) : e.canRead (addr a.out + addr i) 1 = true :=
    (ha.2.writePerm _ (inWord he.outFits hi)).1
  have hwin := ramOfWord _ he.outFits (fun i hi => ha.1.permittedRAM _ (can i hi))
  have reti := step_store p.sail p.cpu e.base p.board p.agrees p.code (readImage ha) p.pc
    (out ▸ hwin) (out ▸ addrAligned he.outFits he.outAligned)
  have form : cpuStep p.cpu store =
      { cpuAdvance p.cpu 2 with mem := store64Mem e.cpu.mem (addr a.out) (addr k.number) } := by
    change { cpuAdvance p.cpu 2 with mem := store64Mem p.cpu.mem (p.cpu.reg 11) (p.cpu.reg 10) } = _
    rw [hm, out, value]
  have access : accesses p.cpu store = [⟨true, addr a.out, 8⟩] := by
    change [DataAccess.mk true (p.cpu.reg 11) 8] = _
    rw [out]
  obtain ⟨w, hw⟩ := p.next (j := 28) store rfl reti
    (by rw [form]; exact codePreserved ha he (hm ▸ p.code) _)
    (by rw [form]; exact addrAdvance p.pc 2)
    (by rw [form]; exact p.preserved) access
  have zero := step_c_li w.sail w.cpu e.base 28 (by decide) (by decide) 0x4501 (by decide) (by decide)
    0 10 (decode_4501 _ w.board) w.board w.agrees w.code (readImage ha) w.pc
  obtain ⟨z, hz⟩ := w.put (ac := []) (cli 10 0) rfl zero rfl (by decide) rfl
  have ra := z.preserved.ra
  have even : (z.cpu.reg 1).toNat % 2 = 0 := by rw [ra]; exact ha.2.raEven
  obtain ⟨sail, ret, _, agree, sys⟩ := step_ret z.sail z.cpu e.base 30 (by decide) (by decide)
    0x8082 (by decide) (by decide) (decode_8082 _ z.board)
    z.board z.agrees z.code (readImage ha) z.pc even
  let f : Final := ⟨sail, cpuStep z.cpu cret⟩
  have walked : SailWalk e.canRead z.sail z.cpu f.sail f.cpu [eventAt e a 30] := by
    have last := GenericSailWalk.last (dataAccessesAt := accesses) (show isRetIns cret = true from rfl) ret rfl agree
    rw [z.pc, z.preserved.sp] at last
    exact last
  refine ⟨⟨f, ?_, ?_, ?_, ?_⟩⟩
  · rw [trace]
    have h := z.walked _ _ _ walked
    change SailWalk e.canRead e.sail e.cpu f.sail f.cpu
      ((tr ++ [eventAt e a 26]) ++ [eventAt e a 28] ++ [eventAt e a 30]) at h
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  · change z.cpu.mem = _
    rw [hz, cpuPut_mem, cpuAdvance_mem, hw, form]
  · change z.cpu.reg 10 = 0
    rw [hz, putSelf _ _ _ _ (by decide : (10 : Reg) ≠ 0)]
    rfl
  · refine ⟨⟨?_, z.preserved.lp64d⟩, z.sys.trans sys⟩
    change z.cpu.reg 1 &&& ~~~(1 : Addr) = _
    exact (mask1_eq_of_even _ even).trans ra

theorem replay (ha : admitted e m a) (he : Entry m a) (k : Kind)
    (hop : u64At m a.op = operation k) : Nonempty (Replay e a k) := by
  let p := enter ha
  have input : p.cpu.reg 10 = addr a.op := ha.2.argRegs 0 (by change 0 < 2; decide)
  have can (i : Nat) (hi : i < 8) : e.canRead (addr a.op + addr i) 1 = true :=
    ha.2.readPerm _ (inWord he.opFits hi)
  have hwin := ramOfWord _ he.opFits (fun i hi => ha.1.permittedRAM _ (can i hi))
  have r0 := step_load p.sail p.cpu e.base 0 (by decide) (by decide) (by decide)
    p.board p.agrees p.code (readImage ha) p.pc
    (input ▸ hwin) (input ▸ addrAligned he.opFits he.opAligned) (input ▸ canReadSpan_of_all _ _ can)
  have inputVal : read64Mem p.cpu.mem (p.cpu.reg 10) = addr (operation k) := by
    rw [input, read64Mem_eq_ofNat_u64At _ _ he.opFits]
    change addr (u64At e.cpu.mem a.op) = _
    rw [show e.cpu.mem = m from funext ha.2.memory, hop]
  have acc : accesses p.cpu loadOp = [⟨false, addr a.op, 8⟩] := by
    change [DataAccess.mk false (p.cpu.reg 10) 8] = _
    rw [input]
  have shape : cpuStep p.cpu loadOp = cpuPut (cpuAdvance p.cpu 2) 12 (addr (operation k)) := by
    change cpuPut (cpuAdvance p.cpu 2) 12 (read64Mem p.cpu.mem (p.cpu.reg 10)) = _
    rw [inputVal]
  obtain ⟨p2, h2⟩ := p.put loadOp rfl r0 shape (by decide) acc
  have r2 := step_c_li p2.sail p2.cpu e.base 2 (by decide) (by decide) 0x4509 (by decide) (by decide)
    2 10 (decode_4509 _ p2.board) p2.board p2.agrees p2.code (readImage ha) p2.pc
  obtain ⟨p4, h4⟩ := p2.put (ac := []) (cli 10 2) rfl r2 rfl (by decide) rfl
  have r4 := step_c_li p4.sail p4.cpu e.base 4 (by decide) (by decide) 0x42b9 (by decide) (by decide)
    14 5 (decode_42b9 _ p4.board) p4.board p4.agrees p4.code (readImage ha) p4.pc
  obtain ⟨p6, h6⟩ := p4.put (ac := []) (cli 5 14) rfl r4 rfl (by decide) rfl
  have v12 : p6.cpu.reg 12 = addr (operation k) := by
    rw [h6, putOther _ _ _ _ _ (by decide), h4, putOther _ _ _ _ _ (by decide), h2,
      putSelf _ _ _ _ (by decide : (12 : Reg) ≠ 0)]
  have v5 : p6.cpu.reg 5 = 14 := by
    rw [h6, putSelf _ _ _ _ (by decide : (5 : Reg) ≠ 0)]
    rfl
  have v10 : p6.cpu.reg 10 = 2 := by
    rw [h6, putOther _ _ _ _ _ (by decide), h4, putSelf _ _ _ _ (by decide : (10 : Reg) ≠ 0)]
    rfl
  have mem6 : p6.cpu.mem = e.cpu.mem := by
    rw [h6, cpuPut_mem, cpuAdvance_mem, h4, cpuPut_mem, cpuAdvance_mem, h2,
      cpuPut_mem, cpuAdvance_mem]
    rfl
  have r6 := step_equal p6.sail p6.cpu e.base 6 (by decide) (by decide) 0x00560a63
    (by decide) (by decide) (decode_00560a63 _ p6.board) p6.board p6.agrees p6.code
    (readImage ha) p6.pc
  by_cases eq : k = .consolidations
  · subst k
    have branch : cpuStep p6.cpu equalBranch = {p6.cpu with pc := e.base + addr 26} := by
      change {p6.cpu with pc := if p6.cpu.reg 12 = p6.cpu.reg 5 then p6.cpu.pc + 20
        else (cpuAdvance p6.cpu 4).pc } = _
      rw [v12, v5, ite_eq_left (by decide), p6.pc, BitVec.add_assoc]
      rfl
    obtain ⟨p26, h26⟩ := p6.jump equalBranch rfl r6 branch rfl
    exact finish ha he p26 .consolidations ((congrArg CPU.mem h26).trans mem6)
      ((congrArg (fun s : CPU => s.reg 10) h26).trans v10) rfl
  have branch : cpuStep p6.cpu equalBranch = {p6.cpu with pc := e.base + addr 10} := by
    have ne : addr (operation k) ≠ (14 : Addr) := by cases k <;> first | decide | contradiction
    change {p6.cpu with pc := if p6.cpu.reg 12 = p6.cpu.reg 5 then p6.cpu.pc + 20
        else (cpuAdvance p6.cpu 4).pc } = _
    rw [v12, v5, ite_eq_right ne, addrAdvance p6.pc 4]
  obtain ⟨p10, h10⟩ := p6.jump equalBranch rfl r6 branch rfl
  have r10 := step_i_addi p10.sail p10.cpu e.base 10 (by decide) (by decide) 0xfb560513
    (by decide) (by decide) 0xfb5 12 10 (decode_fb560513 _ p10.board)
    p10.board p10.agrees p10.code (readImage ha) p10.pc
  obtain ⟨p14, h14⟩ := p10.put (ac := []) (addi 10 12 0xfb5) rfl r10 rfl (by decide) rfl
  have r14 := step_i_addi p14.sail p14.cpu e.base 14 (by decide) (by decide) 0x04e00293
    (by decide) (by decide) 78 0 5 (decode_04e00293 _ p14.board)
    p14.board p14.agrees p14.code (readImage ha) p14.pc
  obtain ⟨p18, h18⟩ := p14.put (ac := []) (addi 5 0 78) rfl r14 rfl (by decide) rfl
  have n12 : p18.cpu.reg 12 = addr (operation k) := by
    rw [h18, putOther _ _ _ _ _ (by decide), h14, putOther _ _ _ _ _ (by decide), h10]
    exact v12
  have n5 : p18.cpu.reg 5 = 78 := by
    rw [h18, putSelf _ _ _ _ (by decide : (5 : Reg) ≠ 0)]
    rfl
  have n10 : p18.cpu.reg 10 = addr (operation k) + (0xfb5 : BitVec 12).signExtend 64 := by
    rw [h18, putOther _ _ _ _ _ (by decide), h14, putSelf _ _ _ _ (by decide : (10 : Reg) ≠ 0), h10]
    change p6.cpu.reg 12 + _ = _
    rw [v12]
  have mem18 : p18.cpu.mem = e.cpu.mem := by
    rw [h18, cpuPut_mem, cpuAdvance_mem, h14, cpuPut_mem, cpuAdvance_mem, h10]
    exact mem6
  have r18 := step_builder p18.sail p18.cpu e.base 18 (by decide) (by decide) 0x00567463
    (by decide) (by decide) (decode_00567463 _ p18.board) p18.board p18.agrees p18.code
    (readImage ha) p18.pc
  by_cases builder : k = .builderPayments ∨ k = .builderWithdrawals
  · have hb : (78 : Addr).toNat ≤ (addr (operation k)).toNat := by
      rcases builder with rfl | rfl <;> decide
    have jump : cpuStep p18.cpu builderBranch = {p18.cpu with pc := e.base + addr 26} := by
      change {p18.cpu with pc := if (p18.cpu.reg 5).toNat ≤ (p18.cpu.reg 12).toNat
        then p18.cpu.pc + 8 else (cpuAdvance p18.cpu 4).pc} = _
      rw [n5, n12, ite_eq_left hb, p18.pc, BitVec.add_assoc]
      rfl
    obtain ⟨p26, h26⟩ := p18.jump builderBranch rfl r18 jump rfl
    have value : p26.cpu.reg 10 = addr k.number := by
      rw [h26]
      change p18.cpu.reg 10 = _
      rw [n10]
      rcases builder with rfl | rfl <;> rfl
    exact finish ha he p26 k ((congrArg CPU.mem h26).trans mem18) value
      (by rcases builder with rfl | rfl <;> rfl)
  · have hb : ¬(78 : Addr).toNat ≤ (addr (operation k)).toNat := by
      cases k <;> first | decide | (simp at builder)
    have jump : cpuStep p18.cpu builderBranch = {p18.cpu with pc := e.base + addr 22} := by
      change {p18.cpu with pc := if (p18.cpu.reg 5).toNat ≤ (p18.cpu.reg 12).toNat
        then p18.cpu.pc + 8 else (cpuAdvance p18.cpu 4).pc} = _
      rw [n5, n12, ite_eq_right hb, addrAdvance p18.pc 4]
    obtain ⟨p22, h22⟩ := p18.jump builderBranch rfl r18 jump rfl
    have r22 := step_i_addi p22.sail p22.cpu e.base 22 (by decide) (by decide) 0xff160513
      (by decide) (by decide) 0xff1 12 10 (decode_ff160513 _ p22.board)
      p22.board p22.agrees p22.code (readImage ha) p22.pc
    obtain ⟨p26, h26⟩ := p22.put (ac := []) (addi 10 12 0xff1) rfl r22 rfl (by decide) rfl
    have value : p26.cpu.reg 10 = addr k.number := by
      rw [h26, putSelf _ _ _ _ (by decide : (10 : Reg) ≠ 0), h22]
      change p18.cpu.reg 12 + _ = _
      rw [n12]
      cases k <;> first | rfl | contradiction | (simp at builder)
    have memory : p26.cpu.mem = e.cpu.mem := by
      rw [h26, cpuPut_mem, cpuAdvance_mem, h22]
      exact mem18
    exact finish ha he p26 k memory value (by cases k <;> first | rfl | contradiction | (simp at builder))

end Lantern.Proofs.RISCV64.lantern_api_pending_kind
