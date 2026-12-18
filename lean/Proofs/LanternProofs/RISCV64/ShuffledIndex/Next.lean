import LanternProofs.RISCV64.ShuffledIndex.Byte
import LanternProofs.RISCV64.ShuffledIndex.MatchBit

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


open EthLib.Consensus.Shuffle
variable {x : Nat}
def pickEvents (e : Env) (bit : Bool) := [quiet e 260] ++ if bit then [quiet e 264] else []

theorem selectIndex (h : Round e m a u s 260 x j) (alt : s.reg 20 = addr k)
    (bit : Bool) (test : s.reg 5 = 0#64 ↔ bit = false) :
    ∃ v t, Round e m a v t 268 (if bit then k else x) j ∧ Segment e u s v t (pickEvents e bit) := by
  obtain ⟨u264,s264,h264,w260,mm,rr⟩ := jump260 h.toReady (bit = false) (by
    rw [show s.reg 0 = 0#64 from rfl];exact test)
  have a264 := h.carry h264 mm (fun d _ => rr d)
  cases bit
  · simp only [ite_true] at a264
    exact ⟨_,_,a264,w260⟩
  simp only [Bool.true_eq_false,ite_false] at h264 a264
  obtain ⟨u268,s268,h268,w264,z264⟩ := writeReg h264 (by decide) (by decide) (addi 9 20 0) (by cases a.preset <;> decide) (decode264 a.preset _ h264.board)
    (lantern_store_size.retireAddi _ _ h264.agree h264.board 9 20 0) rfl 9 (by decide) (s264.reg 20) (by change cpuPut (cpuAdvance s264 4) 9 (s264.reg 20 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)
  refine ⟨_,_,⟨⟨h268,z264.mem.symm ▸ a264.saved,z264.mem.symm ▸ a264.original,
    a264.held.put z264 (by decide),z264.value.trans ((rr 20).trans alt),
    (z264.other _ (by decide)).trans a264.count,(z264.other _ (by decide)).trans a264.out⟩,
    (z264.other _ (by decide)).trans a264.number,z264.mem.symm ▸ a264.seed⟩,w260.join w264⟩

theorem nextRound (h : Round e m a u s 268 x j) :
    ∃ v t, Round e m a v t 116 x (j+1) ∧ Segment e u s v t [quiet e 268,quiet e 272] := by
  let s268 := s
  have h268 : Ready e a.preset 268 u s268 := h.toReady
  obtain ⟨u272,s272,h272,w268,z268⟩ := writeReg h268 (by decide) (by decide) (addi 19 19 1) (by cases a.preset <;> decide) (decode268 a.preset _ h268.board)
    (lantern_store_size.retireAddi _ _ h268.agree h268.board 19 19 1) rfl 19 (by decide) (s268.reg 19 + (1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h268.pc,h268.sp,rfl,rfl⟩)
  have rt : Retired u272 s272 (jump (-156)) := ProduceInSlashing.retireJump _ _ h272.agree h272.board _
    (by decide) (by rw [h272.pc,pcNat h272.code (by decide)];have := h272.code.aligned;omega)
  let t := {s272 with pc := start e + addr 116}
  have cpu : effect s272 (jump (-156)) = t := by
    change {s272 with pc := s272.pc + (-156#64)} = _
    rw [h272.pc,BitVec.add_assoc];rfl
  obtain ⟨v,live,w272⟩ := execute h272 (by decide) (by decide) _ (by cases a.preset <;> decide) (decode272 a.preset _ h272.board)
    rt rfl cpu h272.code (quiet e 272) (Event.mk.injEq .. |>.mpr ⟨h272.pc,h272.sp,rfl,rfl⟩)

  have hr : Ready e a.preset 116 v t := ⟨live,rfl,h272.sp⟩
  have base := h.toBase.carry hr (show t.mem = s.mem from z268.mem) (by
    intro d hd
    exact z268.other d (by rcases hd with (rfl|rfl|rfl|rfl)|rfl|rfl|rfl <;> decide))
  refine ⟨_,_,⟨base,?_,show seedAt s272.mem (low e) = _ from z268.mem.symm ▸ h.seed⟩,w268.join w272⟩
  change s272.reg 19 = _
  rw [z268.value,h.number];exact (BitVec.ofNat_add j 1).symm

def finishRound (e : Env) (p : Nat) (bits : Seed) :=
  (byteEvents e p ++ pickEvents e (bitAt bits p)) ++ [quiet e 268,quiet e 272]

theorem afterBucket (ha : admitted e m a) (h : Round e m a u s 232 x j)
    (hp : p < 2^64) (pos : s.reg 22 = addr p) (alt : s.reg 20 = addr k)
    {bits : Seed} (bytes : seedAt s.mem (low e+40) = bits) :
    ∃ v t, Round e m a v t 116 (if bitAt bits p then k else x) (j+1) ∧
      Segment e u s v t (finishRound e p bits) := by
  obtain ⟨_,_,a260,w1,le,val⟩ := loadBit ha h hp pos
  obtain ⟨_,_,a268,w2⟩ := selectIndex a260 (le.trans alt) (bitAt bits p) (by
    rw [val,matchBit,readByte bytes (by omega : p%256/8 < 32)];rfl)
  obtain ⟨_,_,ret,path⟩ := nextRound a268
  exact ⟨_,_,ret,(w1.join w2).join path⟩

end Lantern.Proofs.RISCV64.ShuffledIndex
