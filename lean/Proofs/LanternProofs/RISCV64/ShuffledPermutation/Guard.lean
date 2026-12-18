import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Begin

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


theorem countBuckets (h : Base e m a u s 76 n) (lim : n ≤ 2^40) :
    ∃ v t, Base e m a v t 84 n ∧ Segment e u s v t [quiet e 76,quiet e 80] ∧ t.reg 24 = addr (buckets n) := by
  let s76 := s
  have h76 : Ready e a.preset 76 u s76 := h.toReady
  obtain ⟨u80,s80,h80,w76,z76⟩ := writeReg h76 (by decide) (by decide) (addi 24 9 255) (by cases a.preset <;> decide) (decode76 a.preset _ h76.board)
    (lantern_store_size.retireAddi _ _ h76.agree h76.board 24 9 255) rfl 24 (by decide) (s76.reg 9 + (255#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  obtain ⟨u84,s84,h84,w80,z80⟩ := writeReg h80 (by decide) (by decide) (shift 24 24 8 .SRLI) (by cases a.preset <;> decide) (decode80 a.preset _ h80.board)
    (lantern_store_size.retireSrl _ _ h80.agree h80.board 24 24 8) rfl 24 (by decide) (s80.reg 24 >>> 8) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)

  refine ⟨_,_,h.carry h84 (z80.mem.trans z76.mem) ?_,w76.join w80,?_⟩
  · intro d hd
    rcases hd with (rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl <;> rw [z80.other _ (by decide),z76.other _ (by decide)]
  · rw [z80.value,z76.value,h.count]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow,buckets,BitVec.toNat_ofNat];omega

def checkWorkLog (e : Env) (a : Args) :=
  [quiet e 84,quiet e 88,rwEvent e 92 false a.work 8,quiet e 96]

theorem checkWork (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 84 n)
    (lim : n ≤ 2^40) (bc : s.reg 24 = addr (buckets n)) :
    ∃ v t, Base e m a v t (if a.workBytes < 8+32*(buckets n) then 520 else 100) n ∧
      Segment e u s v t (checkWorkLog e a) ∧ t.reg 24 = addr (buckets n) := by
  let s84 := s
  have h84 : Ready e a.preset 84 u s84 := h.toReady
  obtain ⟨u88,s88,h88,w84,z84⟩ := writeReg h84 (by decide) (by decide) (shift 5 24 5 .SLLI) (by cases a.preset <;> decide) (decode84 a.preset _ h84.board)
    (lantern_store_size.retireSll _ _ h84.agree h84.board 5 24 5) rfl 5 (by decide) (s84.reg 24 <<< 5) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  obtain ⟨u92,s92,h92,w88,z88⟩ := writeReg h88 (by decide) (by decide) (addi 5 5 8) (by cases a.preset <;> decide) (decode88 a.preset _ h88.board)
    (lantern_store_size.retireAddi _ _ h88.agree h88.board 5 5 8) rfl 5 (by decide) (s88.reg 5 + (8#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have fit : Fits a.work 8 := by
    have f := he.workFit
    have := he.workHeader
    unfold Fits at *;omega
  have rd (q) (hq : Within a.work 8 q) : Readable a q := .inr (.inr (.inl hq))
  obtain ⟨u96,s96,h96,w92,z92⟩ := load8 h92 (by decide) (by decide) (by decide)
    6 (by decide) 19 0 (by cases a.preset <;> decide) (decode92 a.preset _ h92.board) a.work fit he.workAlign (fun q z => readRam ha (rd q z))
    (by change s92.reg 19 + 0#64 = _
        rw [BitVec.add_zero,z88.other _ (by decide),z84.other _ (by decide),h.work])
  have bound : buckets n ≤ 2^32 := by unfold buckets;omega
  have size : (s96.reg 6).toNat = a.workBytes := by
    rw [z92.value,z88.mem,z84.mem,← u64At,h.original.input ha fit rd,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),he.workSize]
  have want : (s96.reg 5).toNat = 8+32*(buckets n) := by
    rw [z92.other _ (by decide),z88.value,z84.value,bc,
      BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    omega
  obtain ⟨v,t,ht,w96,mm,rr⟩ := jump96 h96 (a.workBytes < 8+32*(buckets n)) (by rw [size,want])
  refine ⟨_,_,h.carry ht (by rw [mm,z92.mem,z88.mem,z84.mem]) ?_,(((w84.join w88).join w92).join w96),?_⟩
  · intro d hd
    rcases hd with (rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl <;> rw [rr,z92.other _ (by decide),z88.other _ (by decide),z84.other _ (by decide)]
  · rw [rr,z92.other _ (by decide),z88.other _ (by decide),z84.other _ (by decide),bc]

def checkOutLog (e : Env) (a : Args) :=
  [quiet e 100,quiet e 104,rwEvent e 108 false a.out 8,quiet e 112]

theorem checkOut (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 100 n)
    (lim : n ≤ 2^40) (bc : s.reg 24 = addr (buckets n)) :
    ∃ v t, Base e m a v t (if a.outBytes < 24+8*(n) then 520 else 116) n ∧
      Segment e u s v t (checkOutLog e a) ∧ t.reg 24 = addr (buckets n) := by
  let s100 := s
  have h100 : Ready e a.preset 100 u s100 := h.toReady
  obtain ⟨u104,s104,h104,w100,z100⟩ := writeReg h100 (by decide) (by decide) (shift 5 9 3 .SLLI) (by cases a.preset <;> decide) (decode100 a.preset _ h100.board)
    (lantern_store_size.retireSll _ _ h100.agree h100.board 5 9 3) rfl 5 (by decide) (s100.reg 9 <<< 3) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  obtain ⟨u108,s108,h108,w104,z104⟩ := writeReg h104 (by decide) (by decide) (addi 5 5 24) (by cases a.preset <;> decide) (decode104 a.preset _ h104.board)
    (lantern_store_size.retireAddi _ _ h104.agree h104.board 5 5 24) rfl 5 (by decide) (s104.reg 5 + (24#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have fit : Fits a.out 8 := by
    have f := he.outFit
    have := he.outHeader
    unfold Fits at *;omega
  have rd (q) (hq : Within a.out 8 q) : Readable a q := .inr (.inr (.inr hq))
  obtain ⟨u112,s112,h112,w108,z108⟩ := load8 h108 (by decide) (by decide) (by decide)
    6 (by decide) 20 0 (by cases a.preset <;> decide) (decode108 a.preset _ h108.board) a.out fit he.outAlign (fun q z => readRam ha (rd q z))
    (by change s108.reg 20 + 0#64 = _
        rw [BitVec.add_zero,z104.other _ (by decide),z100.other _ (by decide),h.out])
  have bound : buckets n ≤ 2^32 := by unfold buckets;omega
  have size : (s112.reg 6).toNat = a.outBytes := by
    rw [z108.value,z104.mem,z100.mem,← u64At,h.original.input ha fit rd,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),he.outSize]
  have want : (s112.reg 5).toNat = 24+8*(n) := by
    rw [z108.other _ (by decide),z104.value,z100.value,h.count,
      BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    omega
  obtain ⟨v,t,ht,w112,mm,rr⟩ := jump112 h112 (a.outBytes < 24+8*(n)) (by rw [size,want])
  refine ⟨_,_,h.carry ht (by rw [mm,z108.mem,z104.mem,z100.mem]) ?_,(((w100.join w104).join w108).join w112),?_⟩
  · intro d hd
    rcases hd with (rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl <;> rw [rr,z108.other _ (by decide),z104.other _ (by decide),z100.other _ (by decide)]
  · rw [rr,z108.other _ (by decide),z104.other _ (by decide),z100.other _ (by decide),bc]


end Lantern.Proofs.RISCV64.ShuffledPermutation
