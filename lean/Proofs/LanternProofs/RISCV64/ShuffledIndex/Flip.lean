import LanternProofs.RISCV64.ShuffledIndex.Pivot
import LanternProofs.RISCV64.ShuffledIndex.Decode5

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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


variable {x : Nat}
def flipEvents (e : Env) (z n : Nat) := [quiet e 172] ++ if z < n then [] else [quiet e 176]

theorem flipStep (h : Round e m a u s 172 x j) (cnt : u64At m a.count = n)
    (lt : x < n) (hp : p < n) (bound : n ≤ 2^40) (z : s.reg 20 = addr (p+n-x)) :
    ∃ v t, Round e m a v t 180 x j ∧ Segment e u s v t (flipEvents e (p+n-x) n) ∧
      t.reg 20 = addr (candidate x n p) := by
  obtain ⟨u176,s176,h176,w172,mm,rr⟩ := jump172 h.toReady (p+n-x < n) (by
    rw [z,h.count,cnt,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p+n-x < 2^64),
      Nat.mod_eq_of_lt (by omega : n < 2^64)])
  have a176 := h.carry h176 mm (fun d _ => rr d)
  rw [flipEvents,candidateValue lt hp]
  by_cases le : p+n-x < n
  · simp only [ite_eq_left le] at a176 ⊢
    exact ⟨_,_,a176,w172,(rr _).trans z⟩
  simp only [ite_eq_right le] at a176 h176 ⊢
  obtain ⟨u180,s180,h180,w176,z176⟩ := writeReg h176 (by decide) (by decide) (alu 20 20 18 .SUB) (by cases a.preset <;> decide) (decode176 a.preset _ h176.board)
    (lantern_validator_room.retireSub _ _ h176.agree h176.board 20 20 18) rfl 20 (by decide) (s176.reg 20 - s176.reg 18) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  refine ⟨_,_,a176.put h180 z176 (by decide),w172.join w176,?_⟩
  rw [z176.value,rr,z,a176.count,cnt,subAddr (by omega)]

def largerEvents (e : Env) (x c : Nat) :=
  [quiet e 180,quiet e 184] ++ if c < x then [] else [quiet e 188]

theorem larger (h : Round e m a u s 180 x j) (lt : x < n) (bound : n ≤ 2^40)
    (z : s.reg 20 = addr (candidate x n p)) :
    ∃ v t, Round e m a v t 192 x j ∧ Segment e u s v t (largerEvents e x (candidate x n p)) ∧
      t.reg 20 = addr (candidate x n p) ∧ t.reg 22 = addr (position x n p) := by
  have hc := candidateBound (p := p) lt
  let s180 := s
  have h180 : Ready e a.preset 180 u s180 := h.toReady
  obtain ⟨u184,s184,h184,w180,z180⟩ := writeReg h180 (by decide) (by decide) (addi 22 9 0) (by cases a.preset <;> decide) (decode180 a.preset _ h180.board)
    (lantern_store_size.retireAddi _ _ h180.agree h180.board 22 9 0) rfl 22 (by decide) (s180.reg 9) (by change cpuPut (cpuAdvance s180 4) 22 (s180.reg 9 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  have a184 := h.put h184 z180 (by decide)
  have v20 := (z180.other 20 (by decide)).trans z
  obtain ⟨u188,s188,h188,w184,mm,rr⟩ := jump184 h184 (candidate x n p < x) (by
    rw [v20,a184.idx,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : candidate x n p < 2^64),
      Nat.mod_eq_of_lt (by omega : x < 2^64)])
  have a188 := a184.carry h188 mm (fun d _ => rr d)
  rw [largerEvents,position]
  by_cases le : candidate x n p < x
  · simp only [ite_eq_left le] at a188 ⊢
    rw [max_eq_left (by omega : candidate x n p ≤ x)]
    exact ⟨_,_,a188,w180.join w184,(rr _).trans v20,(rr _).trans (z180.value.trans h.idx)⟩
  simp only [ite_eq_right le] at a188 h188 ⊢
  rw [max_eq_right (by omega : x ≤ candidate x n p)]
  obtain ⟨u192,s192,h192,w188,z188⟩ := writeReg h188 (by decide) (by decide) (addi 22 20 0) (by cases a.preset <;> decide) (decode188 a.preset _ h188.board)
    (lantern_store_size.retireAddi _ _ h188.agree h188.board 22 20 0) rfl 22 (by decide) (s188.reg 20) (by change cpuPut (cpuAdvance s188 4) 22 (s188.reg 20 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h188.pc,h188.sp,rfl,rfl⟩)
  exact ⟨_,_,a188.put h192 z188 (by decide),(w180.join w184).join w188,
    (z188.other _ (by decide)).trans ((rr _).trans v20),z188.value.trans ((rr _).trans v20)⟩

end Lantern.Proofs.RISCV64.ShuffledIndex
