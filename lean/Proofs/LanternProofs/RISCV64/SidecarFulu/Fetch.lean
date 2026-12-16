import LanternProofs.RISCV64.SidecarFulu.Layout
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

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

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000
theorem read16_linked (s : CPU) (base : Addr) (k : Bool) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 1 < len k)
    (hCode : ∀ i < len k, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte k hi lo (off + 1)).append (linkedByte k hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

theorem read32_linked (s : CPU) (base : Addr) (k : Bool) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 3 < len k)
    (hCode : ∀ i < len k, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((linkedByte k hi lo (off + 3)).append (linkedByte k hi lo (off + 2))).append
        (linkedByte k hi lo (off + 1))).append (linkedByte k hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) (by omega)
  have h2 := hCode (off + 2) (by omega)
  have h3 := hCode (off + 3) hoff
  rw [readValue_four]
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

theorem caller_rvc_pre {k : Bool} {canRead : Addr → Nat → Bool}
    {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base (len k+2)) (_hBase4 : base.toNat % 2 = 0)
    (hImgRead48 : ∀ p, Within base.toNat (len k+2) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 2 ≤ len k) (hev : off % 2 = 0) :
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
    apply _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.canReadSpan_of; intro j hj; apply hImgRead48
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  exact ⟨hm2, hWin2, hWin4, fun _ => hSpan 2 (by decide), fun _ => hSpan 4 (by decide)⟩

theorem caller_base_pre {k : Bool} {canRead : Addr → Nat → Bool}
    {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base (len k+2)) (_hBase4 : base.toNat % 2 = 0)
    (hImgRead48 : ∀ p, Within base.toNat (len k+2) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ len k) (hev : off % 2 = 0) :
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
    apply _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.canReadSpan_of; intro j hj; apply hImgRead48
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan2b : canReadSpan canRead (s.pc + 2#64) 2 = true := by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.canReadSpan_of; intro j hj; apply hImgRead48
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
    omega
  exact ⟨hm2, hWin4, fun _ => hSpan 4 (by decide), fun _ => hSpan 2 (by decide), fun _ => hSpan2b⟩


variable {g : Bool} {base : Addr} {l : Site} {u v w : SailMachine} {s t f : CPU}
structure Active (g : Bool) (base : Addr) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  window : RAMWindow base (len g+2)
  aligned : base.toNat % 2 = 0
  board : ScalarBoard u
  view : StateAgrees ramWindowPred u s
  loaded : Loaded g base l s

def Retires (n : Nat) (i : instruction) (m : SailMachine) (s : CPU) : Prop :=
  ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
    StateAgrees ramWindowPred m' (cpuStep s i) ∧ SystemRegistersAgree m m'

theorem permWithin {x : Addr} {p : Addr} {n : Nat} (hw : RAMWindow x n)
    (hp : Within x.toNat n p) : ramWindowPred p 1 = true := by
  apply decide_eq_true
  unfold Within at hp
  exact ⟨by have := hw.1;omega,by have := hw.2;omega⟩

def Segment (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (es : List Event) :=
  SystemRegistersAgree u v ∧ ∀ z r tail, Walk ramWindowPred v t z r tail →
    Walk ramWindowPred u s z r (es ++ tail)

theorem Segment.join {es fs} (h : Segment u s v t es) (k : Segment v t w f fs) :
    Segment u s w f (es ++ fs) := by
  refine ⟨h.1.trans k.1,?_⟩
  intro z r tail ht
  rw [List.append_assoc]
  exact h.2 _ _ _ (k.2 _ _ _ ht)

theorem Segment.one {i : instruction} (hs : stepScalar.run u = .ok (some i) v)
    (h : Active g base l v (cpuStep s i)) (sys : SystemRegistersAgree u v)
    (nr : isRet i = false) (nc : isCall i = false) :
    Segment u s v (cpuStep s i) [mkEvent s i] :=
  ⟨sys,fun _ _ _ tail => Walk.next nr nc hs rfl h.view tail⟩

theorem Active.step16 (h : Active g base l u s) {off : Nat} (hp : s.pc = base + addr off)
    (hs : off + 2 ≤ len g) (he : off % 2 = 0) {i : instruction}
    (hc : isRVC (halfAt (linkedByte g l.hi l.lo) off) = true)
    (hd : (ext_decode_compressed (halfAt (linkedByte g l.hi l.lo) off)).run u = .ok i u)
    (hr : Retires 2 i u s) (hm : Loaded g base l (cpuStep s i)) :
    ∃ v, stepScalar.run u = .ok (some i) v ∧ Active g base l v (cpuStep s i) ∧ SystemRegistersAgree u v := by
  obtain ⟨v,rt,b,a,sys⟩ := hr
  obtain ⟨al,win,win4,rd,rd4⟩ := caller_rvc_pre h.window h.aligned (fun _ => permWithin h.window) hp hs he
  refine ⟨v,stepScalar_rvc u v s h.view h.board al win win4 rd rd4 _ ?_ hc i hd rt,
    ⟨h.window,h.aligned,b,a,hm⟩,sys⟩
  rw [hp]
  exact read16_linked _ _ _ _ _ _ (by omega) h.loaded

theorem Active.step32 (h : Active g base l u s) {off : Nat} (hp : s.pc = base + addr off)
    (hs : off + 4 ≤ len g) (he : off % 2 = 0) {i : instruction}
    (hc : isRVC (halfAt (linkedByte g l.hi l.lo) off) = false)
    (hd : (ext_decode (wordAt (linkedByte g l.hi l.lo) off)).run u = .ok i u)
    (hr : Retires 4 i u s) (hm : Loaded g base l (cpuStep s i)) :
    ∃ v, stepScalar.run u = .ok (some i) v ∧ Active g base l v (cpuStep s i) ∧ SystemRegistersAgree u v := by
  obtain ⟨v,rt,b,a,sys⟩ := hr
  obtain ⟨al,win,rd,rd1,rd2⟩ := caller_base_pre h.window h.aligned (fun _ => permWithin h.window) hp hs he
  refine ⟨v,stepScalar_base u v s h.view h.board al win rd rd1 rd2 _ ?_ ?_ i hd rt,
    ⟨h.window,h.aligned,b,a,hm⟩,sys⟩
  · rw [hp]
    exact read32_linked _ _ _ _ _ _ (by omega) h.loaded
  · rw [hp,read16_linked _ _ _ _ _ _ (by omega) h.loaded]
    exact hc

end Lantern.Proofs.RISCV64.SidecarFulu
