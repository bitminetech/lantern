import LanternProofs.RISCV64.MerkleBranch.Advance

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleBranch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
variable {idx cur : Nat} {value : Reference.MerkleBranch.Root}

def cmpEvents (e : Env) (a : Args) (cur j : Nat) :=
  [rwEvent e (220+16*j) false (cur+8*j) 8,rwEvent e (220+16*j+4) false (a.root+8*j) 8,
   quiet e (220+16*j+8),quiet e (220+16*j+12)]

structure Compare (e : Env) (a : Args) (b : Reference.Memory) (u : SailMachine) (s : CPU) (cur j : Nat) : Prop where
  ready : Ready e (220+16*j) u s
  held : Held e s
  mem : s.mem = b
  node : s.reg 22 = addr cur
  root : s.reg 20 = addr a.root
  out : s.reg 21 = addr a.out
  acc : s.reg 5 = fold b cur b a.root j

theorem compareChunk (he : Entry m a) (ha : admitted e m a) (src : Source e a cur)
    (h : Compare e a b u s cur j) (hj : j < 4)
    (w0 : isRVC (half (220+16*j)) = false) (w1 : isRVC (half (220+16*j+4)) = false)
    (w2 : isRVC (half (220+16*j+8)) = false) (w3 : isRVC (half (220+16*j+12)) = false)
    (d0 : ∀ v, ScalarBoard v → Dec32 v (220+16*j) (readAt 6 22 (BitVec.ofNat 12 (8*j))))
    (d1 : ∀ v, ScalarBoard v → Dec32 v (220+16*j+4) (readAt 7 20 (BitVec.ofNat 12 (8*j))))
    (d2 : ∀ v, ScalarBoard v → Dec32 v (220+16*j+8) (alu 6 6 7 .XOR))
    (d3 : ∀ v, ScalarBoard v → Dec32 v (220+16*j+12) (alu 5 5 6 .OR)) :
    ∃ v t, Compare e a b v t cur (j+1) ∧ Segment e u s v t (cmpEvents e a cur j) := by
  have off : (BitVec.ofNat 12 (8*j)).signExtend 64 = addr (8*j) := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨u1,s1,h1,p0,z0⟩ := load8 h.ready (by omega) (by omega) (by omega) 6 (by decide) 22 _
    w0 (d0 _ h.ready.board) (cur+8*j) (by have := src.fit ha;unfold Fits at *;omega)
    (by have := src.aligned ha;omega) (fun q hq => src.read ha q (by unfold Within at *;omega))
    (by rw [h.node,off,← BitVec.ofNat_add])
  have rd (q) (hq : Within (a.root+8*j) 8 q) : Readable a q :=
    .inr (.inr (.inr (.inr (by unfold Within at *;omega))))
  obtain ⟨u2,s2,h2,p1,z1⟩ := load8 h1 (by omega) (by omega) (by omega) 7 (by decide) 20 _
    w1 (d1 _ h1.board) (a.root+8*j) (by have := he.rootFit;unfold Fits at *;omega)
    (by have := he.rootAlign;omega) (fun q hq => readRam ha (rd q hq))
    (by rw [z0.other _ (by decide),h.root,off,← BitVec.ofNat_add])
  obtain ⟨u3,s3,h3,p2,z2⟩ := writeReg h2 (by omega) (by omega) _ w2 (d2 _ h2.board)
    (lantern_node_db_envelope_put.retireXOR _ _ h2.agree h2.board 6 6 7) rfl
    6 (by decide) (s2.reg 6 ^^^ s2.reg 7) rfl (keepSP (by omega) (by omega)) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  obtain ⟨u4,s4,h4,p3,z3⟩ := writeReg h3 (by omega) (by omega) _ w3 (d3 _ h3.board)
    (lantern_node_db_envelope_put.retireOR _ _ h3.agree h3.board 5 5 6) rfl
    5 (by decide) (s3.reg 5 ||| s3.reg 6) rfl (keepSP (by omega) (by omega)) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  rw [show 220+16*j+4+4+4+4 = 220+16*(j+1) by omega] at h4
  refine ⟨_,_,⟨h4,h.held.put z0 (by decide) |>.put z1 (by decide) |>.put z2 (by decide) |>.put z3 (by decide),
    z3.mem.trans (z2.mem.trans (z1.mem.trans (z0.mem.trans h.mem))),?_,?_,?_,?_⟩,
    ((p0.join p1).join p2).join p3⟩
  · rw [z3.other _ (by decide),z2.other _ (by decide),z1.other _ (by decide),z0.other _ (by decide),h.node]
  · rw [z3.other _ (by decide),z2.other _ (by decide),z1.other _ (by decide),z0.other _ (by decide),h.root]
  · rw [z3.other _ (by decide),z2.other _ (by decide),z1.other _ (by decide),z0.other _ (by decide),h.out]
  · rw [z3.value,z2.value,z2.other _ (by decide),z1.other _ (by decide),z0.other _ (by decide),h.acc,
      z1.value,z1.other _ (by decide),z0.value,z0.mem,h.mem]
    rfl

end Lantern.Proofs.RISCV64.MerkleBranch
