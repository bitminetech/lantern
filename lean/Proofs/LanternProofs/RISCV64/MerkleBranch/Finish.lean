import LanternProofs.RISCV64.MerkleBranch.Decode6
import LanternProofs.RISCV64.MerkleBranch.Decode7
import LanternProofs.RISCV64.MerkleBranch.Decode8
import LanternProofs.RISCV64.MerkleBranch.Compare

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

def comparison (e : Env) (a : Args) (cur : Nat) :=
  [quiet e 72,quiet e 216] ++ (List.range 4).flatMap (cmpEvents e a cur) ++ [quiet e 284]

theorem finalCompare (he : Entry m a) (ha : admitted e m a)
    (h : Loop e m a u s p idx 0 cur value) :
    ∃ v t, Ready e 288 v t ∧ Segment e u s v t (comparison e a cur) ∧ Held e t ∧ t.mem = s.mem ∧
      t.reg 21 = addr a.out ∧ t.reg 5 = addr (value == rootAt m a.root).toNat := by
  obtain ⟨u216,s216,h216,w72,m216,r216⟩ := test72 h.ready (i := 216) (.inr ⟨h.depth,rfl⟩)
  obtain ⟨u220,s220,h220,w216,z216⟩ := writeReg h216 (by decide) (by decide) (addi 5 0 (0)) (by decide) (decode216 _ h216.board)
    (lantern_store_size.retireAddi _ _ h216.agree h216.board 5 0 (0)) rfl 5 (by decide) (0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  have held : Held e s216 := fun d hd => (r216 d).trans (h.held d hd)
  have src : Source e a cur := h.loc.elim (fun loc => loc.symm ▸
    (show Source e a a.leaf from .inl ⟨he.leafFit,he.leafAlign,fun _ hq => .inl hq⟩)) Or.inr
  have c0 : Compare e a s.mem u220 s220 cur 0 :=
    ⟨h220,held.put z216 (by decide),z216.mem.trans m216,
      by rw [z216.other _ (by decide),r216,h.node],by rw [z216.other _ (by decide),r216,h.root],
      by rw [z216.other _ (by decide),r216,h.out],z216.value⟩
  obtain ⟨u236,s236,c1,w220⟩ := compareChunk he ha src c0 (by decide)
    (by decide) (by decide) (by decide) (by decide) decode220 decode224 decode228 decode232
  obtain ⟨u252,s252,c2,w236⟩ := compareChunk he ha src c1 (by decide)
    (by decide) (by decide) (by decide) (by decide) decode236 decode240 decode244 decode248
  obtain ⟨u268,s268,c3,w252⟩ := compareChunk he ha src c2 (by decide)
    (by decide) (by decide) (by decide) (by decide) decode252 decode256 decode260 decode264
  obtain ⟨u284,s284,c4,w268⟩ := compareChunk he ha src c3 (by decide)
    (by decide) (by decide) (by decide) (by decide) decode268 decode272 decode276 decode280
  have h284 : Ready e 284 u284 s284 := c4.ready
  obtain ⟨u288,s288,h288,w284,z284⟩ := writeReg h284 (by decide) (by decide) (seqz) (by decide) (decode284 _ h284.board)
    (lantern_node_db_envelope_put.retireSLTIU _ _ h284.agree h284.board 5 5 1) rfl 5 (by decide) (if (s284.reg 5).toNat < 1 then 1 else 0) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h284.pc,h284.sp,rfl,rfl⟩)
  refine ⟨_,_,h288,((((((w72.join w216).join w220).join w236).join w252).join w268).join w284),
    c4.held.put z284 (by decide),z284.mem.trans c4.mem,(z284.other 21 (by decide)).trans c4.out,?_⟩
  have root := h.original.root ha he.rootFit fun _ hq => .inr (.inr (.inr (.inr hq)))
  have zero (x : BitVec 64) : x.toNat < 1 ↔ x = 0 := by
    rw [← BitVec.toNat_inj];change x.toNat < 1 ↔ x.toNat = 0;omega
  rw [z284.value,c4.acc]
  split
  · rename_i eq
    have z := foldZero.mp ((zero _).mp eq)
    rw [h.val,root] at z
    rw [z,beq_self_eq_true];rfl
  · rename_i ne
    have z := mt foldZero.mpr (mt (zero _).mpr ne)
    rw [h.val,root] at z
    rw [beq_eq_false_iff_ne.mpr z];rfl

end Lantern.Proofs.RISCV64.MerkleBranch
