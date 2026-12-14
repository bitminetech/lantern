import LanternProofs.RISCV64.lantern_node_eth1_check.Facts

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

abbrev top (e : Env) := (e.cpu.reg 2#5).toNat
abbrev bottom (e : Env) := top e - 96
abbrev low (e : Env) := addr (bottom e)
abbrev slot (e : Env) (n : Nat) := addr (bottom e + n)

theorem lowEq {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a) :
    low e = e.cpu.reg 2#5 - 96 := by
  have room : 0x80000000 + 96 ≤ (e.cpu.reg 2#5).toNat := ha.2.stackRAM.1
  have limit := (e.cpu.reg 2#5).isLt
  apply BitVec.eq_of_toNat_eq
  change (bottom e) % 2^64 = (e.cpu.reg 2#5 - 96).toNat
  unfold bottom top
  rw [Nat.mod_eq_of_lt (by omega)]
  bv_omega

theorem slotFits {e : Env} {n : Nat} (hf : n+8 ≤ 96) : Fits (bottom e+n) 8 := by
  have limit := (e.cpu.reg 2#5).isLt
  unfold Fits bottom top
  omega

theorem withinSlot {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {n : Nat} (hn : n+8 ≤ 96) {q : Addr} (inside : Within (bottom e+n) 8 q) : stack e q := by
  have room : 0x80000000 + 96 ≤ (e.cpu.reg 2#5).toNat := ha.2.stackRAM.1
  unfold stack
  rw [ha.2.stackBound]
  unfold Within at inside
  change bottom e ≤ q.toNat ∧ q.toNat < top e
  change (e.cpu.reg 2#5).toNat - 96 ≤ q.toNat ∧ q.toNat < (e.cpu.reg 2#5).toNat
  change (e.cpu.reg 2#5).toNat - 96 + n ≤ q.toNat ∧ q.toNat < (e.cpu.reg 2#5).toNat - 96 + n + 8 at inside
  omega

theorem slotByte {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {n j : Nat} (hn : n+8 ≤ 96) (hj : j<8) : stack e (slot e n+addr j) :=
  withinSlot ha hn (addr_within_sub (slotFits hn) (off := 0) (by decide) hj)

theorem slotGeom {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {n : Nat} (hn : n+8 ≤ 96) (hal : n % 8 = 0) :
    RAMWindow (slot e n) 8 ∧ (slot e n).toNat % 8 = 0 ∧ canReadSpan e.canRead (slot e n) 8 = true := by
  have room : 0x80000000 + 96 ≤ (e.cpu.reg 2#5).toNat := ha.2.stackRAM.1
  have al : (e.cpu.reg 2#5).toNat % 16 = 0 := ha.2.spAligned
  have can (j : Nat) (hj : j < 8) := (ha.2.stackPerm _ (slotByte ha hn hj)).1
  exact ⟨ramOfWord _ (slotFits hn) (fun j hj => ha.1.permittedRAM _ (can j hj)),
    addrAligned (slotFits hn) (by unfold bottom top; omega), canReadSpan_of_all _ _ can⟩

theorem slotAddress (e : Env) (n : Nat) : low e + addr n = slot e n := by
  exact (BitVec.ofNat_add _ _).symm

theorem codeWrite {e : Env} {a : Args} {m mem : Lantern.Reference.Memory}
    (ha : admitted e m a) (hc : CodePlaced a.preset a.fork e.base mem)
    (n : Nat) (hf : Fits n 8) (apart : ∀ q, Within n 8 q → ¬Contract.image e q) (v : Addr) :
    CodePlaced a.preset a.fork e.base (store64Mem mem (addr n) v) := by
  refine ⟨hc.1, hc.2.1, fun i hi => ?_⟩
  have hi' : Within e.base.toNat e.textBytes (e.base + addr i) := by
    have len := textLeFetch a.preset a.fork
    have fit := hc.1.noWrap
    unfold Within
    rw [ha.1.size, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [store64Mem_outside _ _ _ hf _ (fun h => apart _ h hi'), hc.2.2 i hi]

structure Cursor (e : Env) (a : Args) (i : Nat) where
  sail : SailMachine
  cpu : CPU
  board : ScalarBoard sail
  agrees : StateAgrees e.canRead sail cpu
  code : CodePlaced a.preset a.fork e.base cpu.mem
  pc : cpu.pc = e.base + addr i

def row (e : Env) (off : Nat) (sp : Addr) (ac : List DataAccess := []) : Event :=
  ⟨e.base + addr off, sp, ac, none⟩

abbrev Stepped {e : Env} {a : Args} {i : Nat} (c : Cursor e a i) (ins : instruction) :=
  ∃ m', stepScalar.run c.sail = .ok (some ins) m' ∧
    ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep c.cpu ins) ∧ SystemRegistersAgree c.sail m'

structure Segment {e : Env} {a : Args} {i j : Nat}
    (s : Cursor e a i) (evs : List Event) (t : Cursor e a j) : Prop where
  walk : ∀ m s' tail, SailWalk e.canRead t.sail t.cpu m s' tail →
    SailWalk e.canRead s.sail s.cpu m s' (evs ++ tail)
  sys : SystemRegistersAgree s.sail t.sail

theorem Segment.append {e : Env} {a : Args} {i j k : Nat} {s : Cursor e a i}
    {t : Cursor e a j} {u : Cursor e a k} {es et : List Event}
    (x : Segment s es t) (y : Segment t et u) : Segment s (es ++ et) u := by
  refine ⟨?_, x.sys.trans y.sys⟩
  intro m s' tail hw
  rw [List.append_assoc]
  exact x.walk _ _ _ (y.walk _ _ _ hw)

theorem stepNext {e : Env} {a : Args} {i j : Nat} (s : Cursor e a i)
    (ins : instruction) (hn : isRetIns ins = false) (done : Stepped s ins)
    (pc : (cpuStep s.cpu ins).pc = e.base + addr j)
    (code : CodePlaced a.preset a.fork e.base (cpuStep s.cpu ins).mem)
    (sp : Addr) (hs : s.cpu.reg 2#5 = sp) (ac : List DataAccess) (data : accesses s.cpu ins = ac) :
    ∃ t : Cursor e a j, Segment s [row e i sp ac] t ∧ t.cpu = cpuStep s.cpu ins := by
  obtain ⟨m, hw, board, agrees, sys⟩ := done
  let t : Cursor e a j := ⟨m, cpuStep s.cpu ins, board, agrees, code, pc⟩
  refine ⟨t, ⟨?_, sys⟩, rfl⟩
  intro out f tail walk
  have step := GenericSailWalk.step hn hw rfl agrees walk
  rw [s.pc, hs, data] at step
  exact step

theorem putNext {e : Env} {a : Args} {i : Nat} (s : Cursor e a i)
    (ins : instruction) (bytes : Nat) (d : Reg) (v sp : Addr) (ac : List DataAccess)
    (done : Stepped s ins) (hn : isRetIns ins = false) (hs : s.cpu.reg 2#5 = sp)
    (data : accesses s.cpu ins = ac) (eq : cpuStep s.cpu ins = cpuPut (cpuAdvance s.cpu bytes) d v) :
    ∃ t : Cursor e a (i+bytes), Segment s [row e i sp ac] t ∧ t.cpu = cpuPut (cpuAdvance s.cpu bytes) d v := by
  obtain ⟨t, h, ht⟩ := stepNext s ins hn done (j := i+bytes)
    (by rw [eq, cpuPut_pc]; exact addrAdvance s.pc bytes)
    (by rw [eq, cpuPut_mem, cpuAdvance_mem]; exact s.code) sp hs ac data
  exact ⟨t,h,ht.trans eq⟩

theorem initialCursor {e : Env} {a : Args} {m : Lantern.Reference.Memory} (h : admitted e m a) :
    ∃ s : Cursor e a 0, s.sail = e.sail ∧ s.cpu = e.cpu := by
  have hp := h.2.pc
  rw [h.1.entryOffset] at hp
  exact ⟨⟨e.sail, e.cpu, h.1.board ▸ h.2.board, h.1.view ▸ h.2.view,
    h.1.placed ▸ h.2.placed, hp⟩, rfl, rfl⟩

end Lantern.Proofs.RISCV64.lantern_node_eth1_check
