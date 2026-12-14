import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Scan

/-! Reusable exact fetch for the loaded wrapper, with Ziccif lookahead. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_get_builder_bid_limit (cpuStep Retires)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

structure Active (base : Addr) (p : Preset) (sail : SailMachine) (s : CPU) : Prop where
  window : RAMWindow base ((linkedBytes p).size + 2)
  aligned : base.toNat % 2 = 0
  board : ScalarBoard sail
  view : StateAgrees ramWindowPred sail s
  loaded : wrapperLoaded p base s

theorem Active.windowCode {base p sail s} (h : Active base p sail s) : RAMWindow base (linkedBytes p).size :=
  ⟨h.window.1, by have := h.window.2; omega⟩

theorem Active.pcEven {base p sail s} (h : Active base p sail s) {off : Nat}
    (hp : s.pc = base + addr off) (hs : off < (linkedBytes p).size) (ho : off % 2 = 0) :
    s.pc.toNat % 2 = 0 := by
  have hw := h.window.2
  have ha := h.aligned
  change base.toNat + ((linkedBytes p).size + 2) ≤ 0x100000000 at hw
  rw [hp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat+off < 2^64)]
  omega

theorem Active.step16 {base p sail s} (h : Active base p sail s)
    {off : Nat} (hp : s.pc = base + addr off)
    {v : BitVec 16} {i : instruction} (hs : off+2 ≤ (linkedBytes p).size) (he : off % 2 = 0)
    (hv : halfAt p off = v) (hc : isRVC v = true) (hd : (ext_decode_compressed v).run sail = .ok i sail)
    (hr : Retires 2 i sail s) (hm : wrapperLoaded p base (cpuStep s i)) :
    ∃ u, stepScalar.run sail = .ok (some i) u ∧ Active base p u (cpuStep s i) ∧ SystemRegistersAgree sail u := by
  obtain ⟨u, hr, hb, hv', hsys⟩ := hr
  exact ⟨u, step16At h.window h.aligned h.board h.view h.loaded off hs he hp v i hv hc hd hr,
    ⟨h.window, h.aligned, hb, hv', hm⟩, hsys⟩

theorem Active.step32 {base p sail s} (h : Active base p sail s)
    {off : Nat} (hp : s.pc = base + addr off)
    {v : BitVec 32} {i : instruction} (hs : off+4 ≤ (linkedBytes p).size) (he : off % 2 = 0)
    (hv : wordAt p off = v) (hc : isRVC (halfAt p off) = false)
    (hd : (ext_decode v).run sail = .ok i sail)
    (hr : Retires 4 i sail s) (hm : wrapperLoaded p base (cpuStep s i)) :
    ∃ u, stepScalar.run sail = .ok (some i) u ∧ Active base p u (cpuStep s i) ∧ SystemRegistersAgree sail u := by
  obtain ⟨u, hr, hb, hv', hsys⟩ := hr
  have hread : readValue s.mem s.pc 4 = v := by
    rw [hp, readValue_code_4 s base _ _ off hs h.loaded]
    exact hv
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hp, readValue_code_2 s base _ _ off (by omega) h.loaded]
    exact hc
  exact ⟨u, step32At h.windowCode h.aligned h.board h.view off hs he hp v i hread hrvc hd hr,
    ⟨h.window, h.aligned, hb, hv', hm⟩, hsys⟩

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
