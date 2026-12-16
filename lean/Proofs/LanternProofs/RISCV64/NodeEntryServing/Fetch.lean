import LanternProofs.RISCV64.NodeEntryServing.Layout

noncomputable section
namespace Lantern.Proofs.RISCV64.NodeEntryServing

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.NodeEntryServing

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

theorem read16_linked (s : CPU) (e : Env) (l : Site)
    (off : Nat) (hoff : off + 1 < l.width)
    (hCode : ∀ i < l.width, s.mem (e.base + BitVec.ofNat 64 i) = l.byte i) :
    readValue s.mem (e.base + BitVec.ofNat 64 off) 2 =
      ((l.byte (off + 1)).append (l.byte off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (e.base + BitVec.ofNat 64 off) + 1#64 = e.base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

theorem read32_linked (s : CPU) (e : Env) (l : Site)
    (off : Nat) (hoff : off + 3 < l.width)
    (hCode : ∀ i < l.width, s.mem (e.base + BitVec.ofNat 64 i) = l.byte i) :
    readValue s.mem (e.base + BitVec.ofNat 64 off) 4 =
      ((((l.byte (off + 3)).append (l.byte (off + 2))).append
        (l.byte (off + 1))).append (l.byte off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) (by omega)
  have h2 := hCode (off + 2) (by omega)
  have h3 := hCode (off + 3) hoff
  rw [readValue_four]
  dsimp only [read32Mem]
  rw [show (e.base + BitVec.ofNat 64 off) + 1#64 = e.base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (e.base + BitVec.ofNat 64 off) + 2#64 = e.base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (e.base + BitVec.ofNat 64 off) + 3#64 = e.base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

theorem caller_rvc_pre {width : Nat} {canRead : Addr → Nat → Bool}
    {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base (width+2)) (_hBase4 : base.toNat % 2 = 0)
    (hImgRead48 : ∀ p, Within base.toNat (width+2) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 2 ≤ width) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 2 ∧ (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  have hlt := hPlaced.noWrap
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead48
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  exact ⟨hm2, hWin2, hWin4, fun _ => hSpan 2 (by decide), fun _ => hSpan 4 (by decide)⟩

theorem caller_base_pre {width : Nat} {canRead : Addr → Nat → Bool}
    {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base (width+2)) (_hBase4 : base.toNat % 2 = 0)
    (hImgRead48 : ∀ p, Within base.toNat (width+2) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ width) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 4 ∧ (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true) := by
  have hlt := hPlaced.noWrap
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead48
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan2b : canReadSpan canRead (s.pc + 2#64) 2 = true := by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply canReadSpan_of; intro j hj; apply hImgRead48
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
    omega
  exact ⟨hm2, hWin4, fun _ => hSpan 4 (by decide), fun _ => hSpan 2 (by decide), fun _ => hSpan2b⟩


variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


structure Active (e : Env) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  window : RAMWindow e.base (l.width+2)
  aligned : e.base.toNat % 2 = 0
  read : ∀ p, Within e.base.toNat (l.width+2) p → e.canRead p 1 = true
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  loaded : Loaded e l s

def Retires (e : Env) (n : Nat) (i : instruction) (m : SailMachine) (s : CPU) : Prop :=
  ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
    StateAgrees e.canRead m' (cpuStep s i)

theorem active (h : Layout e a l) (v : Valid e m a) (b : ScalarBoard u) (ag : StateAgrees e.canRead u s)
    (ld : Loaded e l s) : Active e l u s :=
  ⟨(placed h v).1, by have := (placed h v).2.1;omega,imageReads h v,b,ag,ld⟩

theorem Active.step16 (h : Active e l u s) {off : Nat} (hp : s.pc = e.base + addr off)
    (hs : off + 2 ≤ l.width) (he : off % 2 = 0) {i : instruction}
    (hc : isRVC (halfAt (l.byte) off) = true)
    (hd : (ext_decode_compressed (halfAt (l.byte) off)).run u = .ok i u)
    (hr : Retires e 2 i u s) (hm : Loaded e l (cpuStep s i)) :
    ∃ v, stepScalar.run u = .ok (some i) v ∧ Active e l v (cpuStep s i) := by
  obtain ⟨v,rt,b,a⟩ := hr
  obtain ⟨al,win,win4,rd,rd4⟩ := caller_rvc_pre h.window h.aligned h.read hp hs he
  refine ⟨v,stepScalar_rvc u v s h.view h.board al win win4 rd rd4 _ ?_ hc i hd rt,
    ⟨h.window,h.aligned,h.read,b,a,hm⟩⟩
  rw [hp]
  exact read16_linked s e l off (by omega) h.loaded

theorem Active.step32 (h : Active e l u s) {off : Nat} (hp : s.pc = e.base + addr off)
    (hs : off + 4 ≤ l.width) (he : off % 2 = 0) {i : instruction}
    (hc : isRVC (halfAt (l.byte) off) = false)
    (hd : (ext_decode (wordAt (l.byte) off)).run u = .ok i u)
    (hr : Retires e 4 i u s) (hm : Loaded e l (cpuStep s i)) :
    ∃ v, stepScalar.run u = .ok (some i) v ∧ Active e l v (cpuStep s i) := by
  obtain ⟨v,rt,b,a⟩ := hr
  obtain ⟨al,win,rd,rd1,rd2⟩ := caller_base_pre h.window h.aligned h.read hp hs he
  refine ⟨v,stepScalar_base u v s h.view h.board al win rd rd1 rd2 _ ?_ ?_ i hd rt,
    ⟨h.window,h.aligned,h.read,b,a,hm⟩⟩
  · rw [hp]
    exact read32_linked s e l off (by omega) h.loaded
  · rw [hp,read16_linked s e l off (by omega) h.loaded]
    exact hc

end Lantern.Proofs.RISCV64.NodeEntryServing
