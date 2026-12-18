import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Buckets

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open EthLib.Consensus.Shuffle
open Lantern.Reference.ShuffledIndex (candidate candidateValue candidateBound position positionBound bitLocation indexValue)
variable {x : Nat}


def firstLoad (e : Env) (a : Args) (k : Nat) := [rwEvent e 320 false (slot a k) 8,quiet e 324,quiet e 328]

theorem loadIndex (l : Layout m a n) (ha : admitted e m a) (h : Round e m a u s 320 n j)
    (hk : k < n) (ptr : s.reg 31 = addr (slot a k)) (pv : s.reg 23 = addr p)
    (lt : x < n) (val : u64At s.mem (slot a k) = x) :
    ∃ v t, Round e m a v t 332 n j ∧ Segment e u s v t (firstLoad e a k) ∧
      t.reg 6 = addr x ∧ t.reg 7 = addr (p+n-x) ∧ t.mem = s.mem ∧
      ∀ d, d = 5 ∨ d = 23 ∨ d = 31 → t.reg d = s.reg d := by
  let s320 := s
  have val : readLE s320.mem (slot a k) 8 = x := val
  have h320 : Ready e a.preset 320 u s320 := h.toReady
  obtain ⟨u324,s324,h324,w320,z320⟩ := load8 h320 (by decide) (by decide) (by decide)
    6 (by decide) 31 0 (by cases a.preset <;> decide) (decode320 a.preset _ h320.board)
    (slot a k) (l.slotFit hk) (by have := l.entry.outAlign;unfold slot;omega)
    (fun q hq => by rw [← ha.1.read];exact (ha.2.writePerm q (.inr (l.slotRange hk hq))).1)
    (by rw [ptr];exact BitVec.add_zero _)
  obtain ⟨u328,s328,h328,w324,z324⟩ := writeReg h324 (by decide) (by decide) (alu 7 23 9 .ADD) (by cases a.preset <;> decide) (decode324 a.preset _ h324.board)
    (lantern_validator_room.retireAdd _ _ h324.agree h324.board 7 23 9) rfl 7 (by decide) (s324.reg 23 + s324.reg 9) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h324.pc,h324.sp,rfl,rfl⟩)
  obtain ⟨u332,s332,h332,w328,z328⟩ := writeReg h328 (by decide) (by decide) (alu 7 7 6 .SUB) (by cases a.preset <;> decide) (decode328 a.preset _ h328.board)
    (lantern_validator_room.retireSub _ _ h328.agree h328.board 7 7 6) rfl 7 (by decide) (s328.reg 7 - s328.reg 6) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h328.pc,h328.sp,rfl,rfl⟩)
  have same : Same s s332 := (show Same s s from fun _ _ => rfl) |>.put z320 (by decide) |>.put z324 (by decide) |>.put z328 (by decide)
  have mm : s332.mem = s.mem := by rw [z328.mem,z324.mem,z320.mem]
  have hr := h.carry h332 mm (fun d hd _ _ => same d hd)
  refine ⟨_,_,hr,((w320.join w324).join w328),?_,?_,mm,?_⟩
  · rw [z328.other _ (by decide),z324.other _ (by decide),z320.value,val]
  · rw [z328.value,z324.value,z320.other _ (by decide),z320.other _ (by decide),pv,h.count,
      z324.other _ (by decide),z320.value,val,← BitVec.ofNat_add,subAddr (by omega)]
  · intro d hd;rcases hd with rfl|rfl|rfl <;> rw [z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide)]

def flipEvents (e : Env) (z n : Nat) := [quiet e 332] ++ if z < n then [] else [quiet e 336]

theorem flipStep (h : Round e m a u s 332 n j) (lt : x < n) (hp : p < n)
    (bound : n ≤ 2^40) (z : s.reg 7 = addr (p+n-x)) :
    ∃ v t, Round e m a v t 340 n j ∧ Segment e u s v t (flipEvents e (p+n-x) n) ∧
      t.reg 7 = addr (candidate x n p) ∧ t.mem = s.mem ∧
      ∀ d, d ≠ 7 → t.reg d = s.reg d := by
  obtain ⟨u336,s336,h336,w332,mm,rr⟩ := jump332 h.toReady (p+n-x < n) (by
    rw [z,h.count,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega)
  have a336 := h.carry h336 mm (fun d _ _ _ => rr d)
  rw [flipEvents,candidateValue lt hp]
  by_cases le : p+n-x < n
  · simp only [ite_eq_left le] at a336 ⊢
    exact ⟨_,_,a336,w332,(rr _).trans z,mm,fun d _ => rr d⟩
  simp only [ite_eq_right le] at a336 h336 ⊢
  obtain ⟨u340,s340,h340,w336,z336⟩ := writeReg h336 (by decide) (by decide) (alu 7 7 9 .SUB) (by cases a.preset <;> decide) (decode336 a.preset _ h336.board)
    (lantern_validator_room.retireSub _ _ h336.agree h336.board 7 7 9) rfl 7 (by decide) (s336.reg 7 - s336.reg 9) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h336.pc,h336.sp,rfl,rfl⟩)

  have keep (d) (ne : d ≠ 7) := (z336.other d ne).trans (rr d)
  have mem := z336.mem.trans mm
  refine ⟨_,_,h.carry h340 mem (fun d hd _ _ => keep d (by intro eq;subst d;exact (by decide : ¬Keep 7) hd)),
    w332.join w336,?_,mem,keep⟩
  rw [z336.value,rr,z,a336.count,subAddr (by omega)]

def largerEvents (e : Env) (x c : Nat) :=
  [quiet e 340,quiet e 344] ++ if c < x then [] else [quiet e 348]

theorem larger (h : Round e m a u s 340 n j) (lt : x < n) (bound : n ≤ 2^40)
    (ix : s.reg 6 = addr x) (z : s.reg 7 = addr (candidate x n p)) :
    ∃ v t, Round e m a v t 352 n j ∧ Segment e u s v t (largerEvents e x (candidate x n p)) ∧
      t.reg 28 = addr (position x n p) ∧ t.mem = s.mem ∧ ∀ d, d ≠ 28 → t.reg d = s.reg d := by
  have hc := candidateBound (p := p) lt
  let s340 := s
  have h340 : Ready e a.preset 340 u s340 := h.toReady
  obtain ⟨u344,s344,h344,w340,z340⟩ := writeReg h340 (by decide) (by decide) (addi 28 6 0) (by cases a.preset <;> decide) (decode340 a.preset _ h340.board)
    (lantern_store_size.retireAddi _ _ h340.agree h340.board 28 6 0) rfl 28 (by decide) (s340.reg 6) (by change cpuPut (cpuAdvance s340 4) 28 (s340.reg 6 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h340.pc,h340.sp,rfl,rfl⟩)

  obtain ⟨u348,s348,h348,w344,mm,rr⟩ := jump344 h344 (candidate x n p < x) (by
    rw [z340.other _ (by decide),z340.other _ (by decide),ix,z,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega)
  have keep (d) (ne : d ≠ 28) := (rr d).trans (z340.other d ne)
  have ne (d) (hd : Keep d) : d ≠ 28 := by intro eq;subst d;exact (by decide : ¬Keep 28) hd
  have mem := mm.trans z340.mem
  rw [largerEvents,position]
  by_cases le : candidate x n p < x
  · simp only [ite_eq_left le] at h348 ⊢
    rw [max_eq_left (by omega : candidate x n p ≤ x)]
    exact ⟨_,_,h.carry h348 mem (fun d hd _ _ => keep d (ne d hd)),w340.join w344,
      (rr _).trans (z340.value.trans ix),mem,keep⟩
  simp only [ite_eq_right le] at h348 ⊢
  rw [max_eq_right (by omega : x ≤ candidate x n p)]
  obtain ⟨u352,s352,h352,w348,z348⟩ := writeReg h348 (by decide) (by decide) (addi 28 7 0) (by cases a.preset <;> decide) (decode348 a.preset _ h348.board)
    (lantern_store_size.retireAddi _ _ h348.agree h348.board 28 7 0) rfl 28 (by decide) (s348.reg 7) (by change cpuPut (cpuAdvance s348 4) 28 (s348.reg 7 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h348.pc,h348.sp,rfl,rfl⟩)

  have same (d) (hd : d ≠ 28) := (z348.other d hd).trans (keep d hd)
  exact ⟨_,_,h.carry h352 (z348.mem.trans mem) (fun d hd _ _ => same d (ne d hd)),
    (w340.join w344).join w348,z348.value.trans ((keep 7 (by decide)).trans z),z348.mem.trans mem,same⟩

end Lantern.Proofs.RISCV64.ShuffledPermutation
