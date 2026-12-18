import LanternProofs.RISCV64.ConsolidationUpdate.Read

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}
private theorem run_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (d : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx d, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d ((imm ++ 0#12).signExtend 64)) := by
  dsimp only [executeSupported, executeScalar, Option.getD, execute_UTYPE, sign_extend, Sail.BitVec.signExtend, RETIRE_SUCCESS]
  simp only [↓run_bind, ↓run_pure, run_writeGpr]



def highBits (pr : Mode) : BitVec 20 := if pr.preset = .mainnet then 0x29c else 3
def distance (pr : Mode) : Addr := ((highBits pr) ++ 0#12).signExtend 64

theorem offset (a : Args) :
    distance (mode a) + (lower (mode a)).signExtend 64 = addr (queueOffset .consolidation a.preset a.fork) := by
  unfold mode later
  generalize a.fork = f
  generalize a.preset = pr
  cases f <;> cases pr <;> decide +kernel

theorem queueAlign (he : Entry .consolidation m a) : queue .consolidation a % 8 = 0 := by
  have al : a.state%8 = 0 := (active he).1
  unfold queue queueOffset
  simp only [ite_true,ite_eq_left (rfl : Kind.consolidation = Kind.consolidation)]
  split <;> split <;> omega

structure Data (e : Env) (m : Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop
    extends WithVerdict e m a i u s where
  loc : s.reg 5 = addr (queue .consolidation a)
  amount : s.reg 11 = addr (x m a).amount
  rate : s.reg 12 = addr (x m a).rate

def addressLog (e : Env) := [quiet e 80,quiet e 84,quiet e 88,quiet e 92,quiet e 96]

theorem address (h : Loaded e m a u s) :
    ∃ v t, Segment e u s v t (addressLog e) ∧ Data e m a 100 v t ∧
      t.reg 13 = addr (x m a).first := by
  let s80 := s
  have h80 : Ready e (mode a) 80 u s80 := h.ready

  let bits : BitVec 6 := if a.preset = .mainnet then 5 else 3
  have shift : bits.toNat = ComputeEpochAtSlot.log2SlotsPerEpoch a.preset := by
    unfold bits;cases a.preset <;> rfl
  obtain ⟨u84,s84,h84,w80,z80⟩ := writeReg h80 (by decide) (by decide) (lantern_store_size.shift 13 13 bits .SRLI) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode80 (mode a) _ h80.board)
    (lantern_store_size.retireSrl _ _ h80.agree h80.board 13 13 bits) rfl 13 (by decide)
    (s80.reg 13 >>> bits.toNat) rfl (by rfl) (ds:=[])
    (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  obtain ⟨u88,s88,h88,w84,z84⟩ := writeReg h84 (by decide) (by decide) (addi 13 13 5) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode84 (mode a) _ h84.board)
    (lantern_store_size.retireAddi _ _ h84.agree h84.board 13 13 5) rfl 13 (by decide) (s84.reg 13 + (5#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)

  obtain ⟨u92,s92,h92,w88,z88⟩ := writeReg h88 (by decide) (by decide) (upper (mode a)) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode88 (mode a) _ h88.board)
    (lantern_validator_room.retireGpr h88.agree h88.board 4 _ 5 _ (run_UTYPE_LUI _ (highBits (mode a)) 5))
    rfl 5 (by decide) (distance (mode a)) rfl (by rfl) (ds:=[])
    (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  obtain ⟨u96,s96,h96,w92,z92⟩ := writeReg h92 (by decide) (by decide) _ (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode92 (mode a) _ h92.board)
    (lantern_store_size.retireAddi _ _ h92.agree h92.board 5 5 (lower (mode a))) rfl 5 (by decide)
    (s92.reg 5 + (lower (mode a)).signExtend 64) rfl (by rfl) (ds:=[])
    (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  obtain ⟨u100,s100,h100,w96,z96⟩ := writeReg h96 (by decide) (by decide) (alu 5 10 5 .ADD) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode96 (mode a) _ h96.board)
    (lantern_validator_room.retireAdd _ _ h96.agree h96.board 5 10 5) rfl 5 (by decide) (s96.reg 10 + s96.reg 5) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)

  have mm : s100.mem = s.mem := by rw [z96.mem,z92.mem,z88.mem,z84.mem,z80.mem]
  refine ⟨_,_,((((w80.join w84).join w88).join w92).join w96),⟨⟨h.toBase.carry h100 mm ((((((h.held).put z80 (by unfold Guard;decide)).put z84 (by unfold Guard;decide)).put z88 (by unfold Guard;decide)).put z92 (by unfold Guard;decide)).put z96 (by unfold Guard;decide)),?_⟩,?_,?_,?_⟩,?_⟩
  · rw [z96.other 15 (by decide),z92.other 15 (by decide),z88.other 15 (by decide),z84.other 15 (by decide),z80.other 15 (by decide),h.verdict]
  · rw [z96.value,z92.other 10 (by decide),z88.other 10 (by decide),z84.other 10 (by decide),z80.other 10 (by decide),h.state,z92.value,z88.value,offset];exact (BitVec.ofNat_add _ _).symm
  · rw [z96.other 11 (by decide),z92.other 11 (by decide),z88.other 11 (by decide),z84.other 11 (by decide),z80.other 11 (by decide),h.amount]
  · rw [z96.other 12 (by decide),z92.other 12 (by decide),z88.other 12 (by decide),z84.other 12 (by decide),z80.other 12 (by decide),h.rate]
  · rw [z96.other 13 (by decide),z92.other 13 (by decide),z88.other 13 (by decide),z84.value,z80.value,h.slot,shift,shiftEpoch]
    exact (BitVec.ofNat_add _ 5).symm

end Lantern.Proofs.RISCV64.ConsolidationUpdate
