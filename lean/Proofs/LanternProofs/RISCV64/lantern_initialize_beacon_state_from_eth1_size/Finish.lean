import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Count

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 6000000

def successOffset (p : Preset) := bodyOffset p 166
def restoreOffset (p : Preset) := bodyOffset p 176

theorem placedStore {e : Env} {m mem : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (h : Placed a.preset e.canRead e.base mem) (v : Addr) :
    Placed a.preset e.canRead e.base (store64Mem mem (addr a.size) v) := by
  refine ⟨h.window, h.aligned, ?_, h.mapped⟩
  intro j hj
  have hp : image e (e.base + addr j) := by
    unfold image Within
    have hj' := Nat.lt_of_lt_of_le hj (bodyFits a.preset)
    rw [ha.1.size, pcNat h hj']
    omega
  have hw : ¬writable m a (e.base+addr j) := fun hw => ha.2.dataApart _ hw hp
  exact (store64Mem_outside _ _ _ he.2.2.2.2.2.1 _ hw).trans (h.loaded j hj)

theorem storeReady {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {s c : CPU} (hs : RestoreReady e s) (v : Addr)
    (hm : c.mem = store64Mem s.mem (addr a.size) v) (hr : ∀ q, c.reg q = s.reg q) :
    RestoreReady e c := by
  refine ⟨(hr 2).trans hs.sp, ?_, fun q hq => (hr q).trans (hs.kept q hq)⟩
  intro j hj
  rw [hm, ← hs.saved j hj]
  have hstack : 112 ≤ (e.cpu.reg 2).toNat := by have := ha.2.stackRAM.1; omega
  have ho : 8*(j+2) ≤ 104 := by omega
  have hf := slotFits e hstack ho
  let base := (frameSlot e (8*(j+2))).toNat
  have heq : addr base = frameSlot e (8*(j+2)) := readdr _
  rw [← heq]
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ hf, read64Mem_eq_u64At _ _ hf]
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro k hk
  have hwithin : Within base 8 (addr (base+k)) := by
    unfold Fits at hf
    unfold Within
    rw [addrExact (by omega)]
    omega
  have hnot : ¬writable m a (addr (base+k)) :=
    (ha.2.stackApart _ (slotInStack e ha.2.stackBound hstack ho hwithin)).2.2
  exact store64Mem_outside _ _ _ he.2.2.2.2.2.1 _ hnot

theorem writeSize {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (s : BodyState e a.preset (successOffset a.preset)) (n : Nat)
    (ho : s.cursor.cpu.reg 19 = addr a.size) (hv : s.cursor.cpu.reg 22 = addr n) :
    ∃ d : Cursor e a.preset (bodyOffset a.preset 170), ∃ ev,
      Chunk e.canRead s.cursor.sail s.cursor.cpu d.sail d.cpu ev ∧ ev = [instructionEvent e (successOffset a.preset) (frameBase e) [⟨true,addr a.size,8⟩]] ∧
      d.cpu.mem = store64Mem s.cursor.cpu.mem (addr a.size) (addr n) ∧ RestoreReady e d.cpu := by
  let p := a.preset
  let r := standard (successOffset p) 0x0169b023 storeSize
  have hm : r ∈ program p := coreRow p 35 (by decide)
  have hf := he.2.2.2.2.2.1
  have hb (j : Nat) (hj : j < 8) : writable m a (addr (a.size+j)) := by
    unfold writable Within
    unfold Fits at hf
    rw [addrExact (by omega)]
    omega
  have ha0 : (addr a.size).toNat = a.size := addrExact (by unfold Fits at hf; omega)
  have hr0 := ha.1.dataRAM _ (ha.2.writePerm _ (hb 0 (by decide))).1
  have hr7 := ha.1.dataRAM _ (ha.2.writePerm _ (hb 7 (by decide))).1
  have htop : (addr (a.size+7)).toNat = a.size+7 := addrExact (by unfold Fits at hf; omega)
  have h7 := hr7.2
  rw [htop] at h7
  have hwin : RAMWindow (addr a.size) 8 := ⟨hr0.1, by rw [ha0]; omega⟩
  have hal : (addr a.size).toNat % 8 = 0 := ha0.symm ▸ he.2.2.2.2.1
  have hr := retireWrite s.cursor.sail s.cursor.cpu s.cursor.view s.cursor.board
    (ho.symm ▸ hwin) (ho.symm ▸ hal)
  have hpc : (cpuStep s.cursor.cpu storeSize).pc = pcAt e (bodyOffset p 170) := by
    change s.cursor.cpu.pc + addr 4 = _
    rw [s.cursor.pc, pcNext, show successOffset p = bodyOffset p 166 from rfl, bodyAdvance p 166 4 (by decide)]
  have hmem : (cpuStep s.cursor.cpu storeSize).mem = store64Mem s.cursor.cpu.mem (addr a.size) (addr n) := by
    change store64Mem s.cursor.cpu.mem (s.cursor.cpu.reg 19 + 0#64) (s.cursor.cpu.reg 22) = _
    rw [BitVec.add_zero, ho, hv]
  obtain ⟨d,hd,hrun⟩ := s.cursor.advance (r := r) hr hm rfl hpc (hmem.symm ▸ placedStore ha he s.cursor.placed _)
  have hdmem : d.cpu.mem = store64Mem s.cursor.cpu.mem (addr a.size) (addr n) := by rw [hd]; exact hmem
  have ha' : accesses s.cursor.cpu storeSize = [⟨true,addr a.size,8⟩] := by
    change [DataAccess.mk true (s.cursor.cpu.reg 19 + 0#64) 8] = _
    rw [BitVec.add_zero,ho]
  exact ⟨d, _, hrun, congrArg List.singleton (s.cursor.event s.frame.sp ha'), hdmem, storeReady ha he s.frame _ hdmem (fun q => by rw [hd]; rfl)⟩

def statusOffset (p : Preset) (ok : Bool) : Nat :=
  if ok then bodyOffset p 170 else overflowOffset p

def statusNext (p : Preset) (ok : Bool) : Nat :=
  if ok then jumpOffset p else restoreOffset p

def statusValue (ok : Bool) : BitVec 6 := if ok then 0 else 4

theorem statusReplace {e : Env} {p : Preset} (ok : Bool) (s : Cursor e p (statusOffset p ok))
    (hs : RestoreReady e s.cpu) :
    ∃ d : Cursor e p (statusNext p ok), ∃ ev,
      Chunk e.canRead s.sail s.cpu d.sail d.cpu ev ∧ ev = [instructionEvent e (statusOffset p ok) (frameBase e) []] ∧
      d.cpu.mem = s.cpu.mem ∧ d.cpu.reg 10 = (statusValue ok).signExtend 64 ∧ RestoreReady e d.cpu := by
  let r := compressed (statusOffset p ok) (if ok then 0x4501 else 0x4511) (cStatus (statusValue ok))
  have hm : r ∈ program p := by
    cases ok
    · exact coreRow p 38 (by decide)
    · exact coreRow p 36 (by decide)
  have hs' : statusValue ok ∈ ([0,4] : List (BitVec 6)) := by cases ok <;> decide
  have hr := retireStatus s.sail s.cpu s.view s.board _ hs'
  have hpc : (cpuStep s.cpu r.ins).pc = pcAt e (statusNext p ok) := by
    change (cpuPut (cpuAdvance s.cpu 2) 10 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc,s.pc,pcNext]
    cases p <;> cases ok <;> rfl
  have hmem : (cpuStep s.cpu r.ins).mem = s.cpu.mem := by
    change (cpuPut (cpuAdvance s.cpu 2) 10 _).mem = _
    rw [cpuPut_mem]
    rfl
  obtain ⟨d, hd, hrun⟩ := s.advance (r := r) hr hm rfl hpc (hmem.symm ▸ s.placed)
  have hmem' : d.cpu.mem = s.cpu.mem := by rw [hd,hmem]
  have hdiff (q : Reg) (hq : q ≠ 10) : d.cpu.reg q = s.cpu.reg q := by
    rw [hd]
    change (cpuPut (cpuAdvance s.cpu 2) 10 _).reg q = _
    rw [regPutOther _ _ _ _ hq, cpuAdvance_reg]
  refine ⟨d, _, hrun, congrArg List.singleton (s.event hs.sp (ac := []) rfl), hmem', ?_, ⟨(hdiff 2 (by decide)).trans hs.sp,
    fun j hj => hmem'.symm ▸ hs.saved j hj, fun q hq => (hdiff q ?_).trans (hs.kept q hq)⟩⟩
  · rw [hd]
    exact regPutSame _ _ _ (by decide)
  · rcases hq with h|h|h|h <;> rw [h] <;> decide

theorem jumpRestore {e : Env} {p : Preset} (s : Cursor e p (jumpOffset p)) (hs : RestoreReady e s.cpu) :
    ∃ d : Cursor e p (restoreOffset p), ∃ ev,
      Chunk e.canRead s.sail s.cpu d.sail d.cpu ev ∧ ev = [instructionEvent e (jumpOffset p) (frameBase e) []] ∧
      d.cpu.mem = s.cpu.mem ∧ d.cpu.reg 10 = s.cpu.reg 10 ∧ RestoreReady e d.cpu := by
  let r := compressed (jumpOffset p) 0xa011 cJump
  have hm : r ∈ program p := coreRow p 37 (by decide)
  have hr := retireJump s.sail s.cpu s.view s.board (s.pcEven (by cases p <;> decide) (by cases p <;> decide))
  have hpc : (cpuStep s.cpu r.ins).pc = pcAt e (restoreOffset p) := by
    change s.cpu.pc + addr 4 = _
    rw [s.pc, pcNext]
    cases p <;> rfl
  obtain ⟨d,hd,hrun⟩ := s.advance (r := r) hr hm rfl hpc s.placed
  have hmem : d.cpu.mem = s.cpu.mem := by rw [hd]; rfl
  have hreg (q : Reg) : d.cpu.reg q = s.cpu.reg q := by rw [hd]; rfl
  exact ⟨d, _, hrun, congrArg List.singleton (s.event hs.sp (ac := []) rfl), hmem, hreg 10, ⟨(hreg 2).trans hs.sp,
    fun j hj => hmem.symm ▸ hs.saved j hj, fun q hq => (hreg q).trans (hs.kept q hq)⟩⟩

def failureEvents (e : Env) (p : Preset) : List Event :=
  [instructionEvent e (overflowOffset p) (frameBase e) []] ++ epilogueEvents e p

def successEvents (e : Env) (a : Args) : List Event :=
  [instructionEvent e (successOffset a.preset) (frameBase e) [⟨true,addr a.size,8⟩]] ++
  [instructionEvent e (statusOffset a.preset true) (frameBase e) []] ++
  [instructionEvent e (jumpOffset a.preset) (frameBase e) []] ++ epilogueEvents e a.preset

theorem finishFailure {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (s : BodyState e a.preset (overflowOffset a.preset)) :
    ∃ f ev, SailWalk e.canRead s.cursor.sail s.cursor.cpu f.sail f.cpu ev ∧ machine.returned e f ∧
      f.cpu.mem = s.cursor.cpu.mem ∧ f.cpu.reg 10 = 4 ∧ ev = failureEvents e a.preset := by
  obtain ⟨d,ev0,h0,hlen0,hmem,hstatus,hready⟩ := statusReplace false s.cursor s.frame
  obtain ⟨f,ev1,h1,hreturn,hfm,hfs,hlen1⟩ := restoreAndReturn ha d hready
  exact ⟨f,ev0++ev1,h0.close h1,hreturn,hfm.trans hmem,hfs.trans hstatus,
    by rw [hlen0, hlen1]; rfl⟩

theorem finishSuccess {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (s : BodyState e a.preset (successOffset a.preset)) (n : Nat)
    (ho : s.cursor.cpu.reg 19 = addr a.size) (hv : s.cursor.cpu.reg 22 = addr n) :
    ∃ f ev, SailWalk e.canRead s.cursor.sail s.cursor.cpu f.sail f.cpu ev ∧ machine.returned e f ∧
      f.cpu.mem = store64Mem s.cursor.cpu.mem (addr a.size) (addr n) ∧ f.cpu.reg 10 = 0 ∧ ev = successEvents e a := by
  obtain ⟨c,ev0,h0,hlen0,hm0,hr0⟩ := writeSize ha he s n ho hv
  obtain ⟨d,ev1,h1,hlen1,hm1,hs1,hr1⟩ := statusReplace true c hr0
  obtain ⟨u,ev2,h2,hlen2,hm2,hs2,hr2⟩ := jumpRestore d hr1
  obtain ⟨f,ev3,h3,hreturn,hm3,hs3,hlen3⟩ := restoreAndReturn ha u hr2
  exact ⟨f,ev0++ev1++ev2++ev3,((h0.append h1).append h2).close h3,hreturn,
    hm3.trans (hm2.trans (hm1.trans hm0)), hs3.trans (hs2.trans hs1),
    by rw [hlen0, hlen1, hlen2, hlen3]; rfl⟩

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size
