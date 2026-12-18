import LanternProofs.RISCV64.ShuffledIndex.Pack
import LanternProofs.RISCV64.ShuffledIndex.BucketCall
import LanternProofs.RISCV64.ShuffledIndex.Decode7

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
def byteEvents (e : Env) (p : Nat) := [quiet e 232,quiet e 236,quiet e 240,
  rwEvent e 244 false (low e+40+p%256/8) 1,quiet e 248,quiet e 252,quiet e 256]

theorem loadBit (ha : admitted e m a) (h : Round e m a u s 232 x j)
    (hp : p < 2^64) (pos : s.reg 22 = addr p) :
    ∃ v t, Round e m a v t 260 x j ∧ Segment e u s v t (byteEvents e p) ∧
      t.reg 20 = s.reg 20 ∧
      t.reg 5 = ((byteAt s.mem (low e+40+p%256/8)).toBitVec.zeroExtend 64 >>> (p%8) &&& 1#64) := by
  let s232 := s
  have h232 : Ready e a.preset 232 u s232 := h.toReady
  obtain ⟨u236,s236,h236,w232,z232⟩ := writeReg h232 (by decide) (by decide) (shift 5 22 3 .SRLI) (by cases a.preset <;> decide) (decode232 a.preset _ h232.board)
    (lantern_store_size.retireSrl _ _ h232.agree h232.board 5 22 3) rfl 5 (by decide) (s232.reg 22 >>> 3) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h232.pc,h232.sp,rfl,rfl⟩)
  obtain ⟨u240,s240,h240,w236,z236⟩ := writeReg h236 (by decide) (by decide) (mask 5 5 31) (by cases a.preset <;> decide) (decode236 a.preset _ h236.board)
    (lantern_node_db_envelope_put.retireANDI _ _ h236.agree h236.board 5 5 31) rfl 5 (by decide) (s236.reg 5 &&& (31#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  obtain ⟨u244,s244,h244,w240,z240⟩ := writeReg h240 (by decide) (by decide) (alu 5 2 5 .ADD) (by cases a.preset <;> decide) (decode240 a.preset _ h240.board)
    (lantern_validator_room.retireAdd _ _ h240.agree h240.board 5 2 5) rfl 5 (by decide) (s240.reg 2 + s240.reg 5) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h240.pc,h240.sp,rfl,rfl⟩)
  have ptr : s244.reg 5 + (40#12).signExtend 64 = addr (low e+40+p%256/8) := by
    rw [z240.value,z236.value,z232.value,pos,byteLocation hp,h240.sp]
    change addr (low e) + addr (p%256/8) + addr 40 = _
    rw [← BitVec.ofNat_add,← BitVec.ofNat_add,Nat.add_right_comm]
  have lim : 40+p%256/8+1 ≤ 176 := by omega
  have fit := localFit ha lim
  rw [← Nat.add_assoc] at fit
  have can (q) (z : Within (low e+40+p%256/8) 1 q) : ramWindowPred q 1 = true := by
    rw [Nat.add_assoc] at z
    rw [← ha.1.read]
    exact (ha.2.stackPerm _ (localByte ha lim z)).1
  have win := (span fit can (by decide) (by exact Nat.mod_one _) ptr).1
  obtain ⟨u248,s248,h248,w244,z244⟩ := writeReg h244 (by decide) (by decide) (loadByte 5 5 40) (by cases a.preset <;> decide) (decode244 a.preset _ h244.board)
    (byteRetired h244 win) rfl 5 (by decide) ((s244.mem (s244.reg 5 + (40#12).signExtend 64)).zeroExtend 64)
    rfl rfl (ds := [⟨false,addr (low e+40+p%256/8),1⟩])
    (Event.mk.injEq .. |>.mpr ⟨h244.pc,h244.sp,congrArg (fun q => [DataAccess.mk false q 1]) ptr,rfl⟩)
  obtain ⟨u252,s252,h252,w248,z248⟩ := writeReg h248 (by decide) (by decide) (mask 6 22 7) (by cases a.preset <;> decide) (decode248 a.preset _ h248.board)
    (lantern_node_db_envelope_put.retireANDI _ _ h248.agree h248.board 6 22 7) rfl 6 (by decide) (s248.reg 22 &&& (7#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
  obtain ⟨u256,s256,h256,w252,z252⟩ := writeReg h252 (by decide) (by decide) (alu 5 5 6 .SRL) (by cases a.preset <;> decide) (decode252 a.preset _ h252.board)
    (lantern_validator_room.retireRight _ _ h252.agree h252.board 5 5 6) rfl 5 (by decide) (s252.reg 5 >>> ((s252.reg 6).toNat % 64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h252.pc,h252.sp,rfl,rfl⟩)
  obtain ⟨u260,s260,h260,w256,z256⟩ := writeReg h256 (by decide) (by decide) (mask 5 5 1) (by cases a.preset <;> decide) (decode256 a.preset _ h256.board)
    (lantern_node_db_envelope_put.retireANDI _ _ h256.agree h256.board 5 5 1) rfl 5 (by decide) (s256.reg 5 &&& (1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h256.pc,h256.sp,rfl,rfl⟩)
  have same : Same s s260 := (show Same s s from fun _ _ => rfl) |>.put z232 (by decide) |>.put z236 (by decide) |>.put z240 (by decide) |>.put z244 (by decide) |>.put z248 (by decide) |>.put z252 (by decide) |>.put z256 (by decide)
  refine ⟨_,_,h.carry h260 (by rw [z256.mem,z252.mem,z248.mem,z244.mem,z240.mem,z236.mem,z232.mem]) same.base,((((((w232.join w236).join w240).join w244).join w248).join w252).join w256),same _ (by decide),?_⟩
  have off : s252.reg 6 = addr (p%8) := by rw [z248.value,z244.other _ (by decide),z240.other _ (by decide),z236.other _ (by decide),z232.other _ (by decide),pos,bitLocation hp]
  rw [z256.value,z252.value,off,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p%8 < 2^64),
    Nat.mod_eq_of_lt (by omega : p%8 < 64),z248.other _ (by decide),z244.value,ptr,z240.mem,z236.mem,z232.mem]
  rfl

end Lantern.Proofs.RISCV64.ShuffledIndex
