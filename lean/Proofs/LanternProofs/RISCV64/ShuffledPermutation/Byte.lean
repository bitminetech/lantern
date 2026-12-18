import LanternProofs.RISCV64.lantern_node_db_envelope_put.Program
import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Flip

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

theorem matchBit (b : UInt8) (p : Nat) :
    ((b.toBitVec.zeroExtend 64 >>> (p%8) &&& 1#64) = 0#64) ↔
      ((b >>> (p%8).toUInt8 &&& 1) == 1) = false := by
  have test (b : UInt8) (k : Fin 8) :
      ((b.toBitVec.zeroExtend 64 >>> k.val &&& 1#64) = 0#64) ↔
        ((b >>> k.val.toUInt8 &&& 1) == 1) = false := by
    decide +revert
  exact test b ⟨p%8,by omega⟩


def byteEvents (e : Env) (a : Args) (p : Nat) := [quiet e 352,quiet e 356,
  rwEvent e 360 false (a.work+8+p/8) 1,quiet e 364,quiet e 368,quiet e 372]

theorem loadBit (l : Layout m a n) (ha : admitted e m a) (h : Round e m a u s 352 n j)
    (hp : p < n) (pos : s.reg 28 = addr p) :
    ∃ v t, Round e m a v t 376 n j ∧ Segment e u s v t (byteEvents e a p) ∧
      t.reg 29 = ((byteAt s.mem (a.work+8+p/8)).toBitVec.zeroExtend 64 >>> (p%8) &&& 1#64) ∧
      t.mem = s.mem ∧ ∀ d, d ≠ 28 → d ≠ 29 → t.reg d = s.reg d := by
  have small : p < 2^64 := by have := l.limit;omega
  let s352 := s
  have h352 : Ready e a.preset 352 u s352 := h.toReady
  obtain ⟨u356,s356,h356,w352,z352⟩ := writeReg h352 (by decide) (by decide) (shift 29 28 3 .SRLI) (by cases a.preset <;> decide) (decode352 a.preset _ h352.board)
    (lantern_store_size.retireSrl _ _ h352.agree h352.board 29 28 3) rfl 29 (by decide) (s352.reg 28 >>> 3) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h352.pc,h352.sp,rfl,rfl⟩)
  obtain ⟨u360,s360,h360,w356,z356⟩ := writeReg h356 (by decide) (by decide) (alu 29 25 29 .ADD) (by cases a.preset <;> decide) (decode356 a.preset _ h356.board)
    (lantern_validator_room.retireAdd _ _ h356.agree h356.board 29 25 29) rfl 29 (by decide) (s356.reg 25 + s356.reg 29) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h356.pc,h356.sp,rfl,rfl⟩)

  have ptr : s360.reg 29 + (0#12).signExtend 64 = addr (a.work+8+p/8) := by
    rw [z356.value,z352.value,z352.other _ (by decide),pos,h.data]
    have div : addr p >>> 3 = addr (p/8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow];omega
    rw [div,← BitVec.ofNat_add];exact BitVec.add_zero _
  have fit := (byteRange l hp).1
  have can (q) (z : Within (a.work+8+p/8) 1 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read]
    have len := l.enough.1
    unfold buckets at len
    exact (ha.2.writePerm q (.inl (by unfold Within at *;omega))).1
  have win := (span fit can (by decide) (by exact Nat.mod_one _) ptr).1
  obtain ⟨u364,s364,h364,w360,z360⟩ := writeReg h360 (by decide) (by decide) (loadByte 29 29 0)
    (by cases a.preset <;> decide) (decode360 a.preset _ h360.board)
    (byteRetired h360 win) rfl 29 (by decide) ((s360.mem (s360.reg 29 + (0#12).signExtend 64)).zeroExtend 64)
    rfl rfl (ds := [⟨false,addr (a.work+8+p/8),1⟩])
    (Event.mk.injEq .. |>.mpr ⟨h360.pc,h360.sp,congrArg (fun q => [DataAccess.mk false q 1]) ptr,rfl⟩)
  obtain ⟨u368,s368,h368,w364,z364⟩ := writeReg h364 (by decide) (by decide) (mask 28 28 7) (by cases a.preset <;> decide) (decode364 a.preset _ h364.board)
    (lantern_node_db_envelope_put.retireANDI _ _ h364.agree h364.board 28 28 7) rfl 28 (by decide) (s364.reg 28 &&& (7#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h364.pc,h364.sp,rfl,rfl⟩)
  obtain ⟨u372,s372,h372,w368,z368⟩ := writeReg h368 (by decide) (by decide) (alu 29 29 28 .SRL) (by cases a.preset <;> decide) (decode368 a.preset _ h368.board)
    (lantern_validator_room.retireRight _ _ h368.agree h368.board 29 29 28) rfl 29 (by decide) (s368.reg 29 >>> ((s368.reg 28).toNat % 64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h368.pc,h368.sp,rfl,rfl⟩)
  obtain ⟨u376,s376,h376,w372,z372⟩ := writeReg h372 (by decide) (by decide) (mask 29 29 1) (by cases a.preset <;> decide) (decode372 a.preset _ h372.board)
    (lantern_node_db_envelope_put.retireANDI _ _ h372.agree h372.board 29 29 1) rfl 29 (by decide) (s372.reg 29 &&& (1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h372.pc,h372.sp,rfl,rfl⟩)
  have same : Same s s376 := (show Same s s from fun _ _ => rfl) |>.put z352 (by decide) |>.put z356 (by decide) |>.put z360 (by decide) |>.put z364 (by decide) |>.put z368 (by decide) |>.put z372 (by decide)
  have mm : s376.mem = s.mem := by rw [z372.mem,z368.mem,z364.mem,z360.mem,z356.mem,z352.mem]
  have hr := h.carry h376 mm (fun d hd _ _ => same d hd)

  refine ⟨_,_,hr,(((((w352.join w356).join w360).join w364).join w368).join w372),?_,mm,?_⟩
  · have off : s368.reg 28 = addr (p%8) := by rw [z364.value,z360.other _ (by decide),z356.other _ (by decide),z352.other _ (by decide),pos,bitLocation small]
    rw [z372.value,z368.value,off,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p%8 < 2^64),
      Nat.mod_eq_of_lt (by omega : p%8 < 64),z364.other _ (by decide),z360.value,ptr,z356.mem,z352.mem]
    rfl
  · intro d lo hi
    rw [z372.other d hi,z368.other d hi,z364.other d lo,z360.other d hi,z356.other d hi,z352.other d hi]

def pickEvents (e : Env) (bit : Bool) := [quiet e 376] ++ if bit then [quiet e 380] else []

theorem selectIndex (h : Round e m a u s 376 n j) (ix : s.reg 6 = addr x) (alt : s.reg 7 = addr k)
    (bit : Bool) (test : s.reg 29 = 0#64 ↔ bit = false) :
    ∃ v t, Round e m a v t 384 n j ∧ Segment e u s v t (pickEvents e bit) ∧
      t.reg 6 = addr (if bit then k else x) ∧ t.mem = s.mem ∧ ∀ d, d ≠ 6 → t.reg d = s.reg d := by
  obtain ⟨u380,s380,h380,w376,mm,rr⟩ := jump376 h.toReady (bit = false) (by
    rw [show s.reg 0 = 0#64 from rfl];exact test)
  have a380 := h.carry h380 mm (fun d _ _ _ => rr d)
  cases bit
  · simp only [ite_true] at a380
    exact ⟨_,_,a380,w376,(rr _).trans ix,mm,fun d _ => rr d⟩
  simp only [Bool.true_eq_false,ite_false] at h380
  obtain ⟨u384,s384,h384,w380,z380⟩ := writeReg h380 (by decide) (by decide) (addi 6 7 0) (by cases a.preset <;> decide) (decode380 a.preset _ h380.board)
    (lantern_store_size.retireAddi _ _ h380.agree h380.board 6 7 0) rfl 6 (by decide) (s380.reg 7) (by change cpuPut (cpuAdvance s380 4) 6 (s380.reg 7 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h380.pc,h380.sp,rfl,rfl⟩)

  have same (d) (hd : d ≠ 6) := (z380.other d hd).trans (rr d)
  have mem := z380.mem.trans mm
  exact ⟨_,_,h.carry h384 mem (fun d hd _ _ => same d (by intro eq;subst d;exact (by decide : ¬Keep 6) hd)),
    w376.join w380,z380.value.trans ((rr _).trans alt),mem,same⟩

end Lantern.Proofs.RISCV64.ShuffledPermutation
