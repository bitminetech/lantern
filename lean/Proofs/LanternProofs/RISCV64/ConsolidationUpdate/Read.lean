import LanternProofs.RISCV64.ConsolidationUpdate.Gate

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

theorem value {p n : Nat} (h : u64At b p = n) : addr (readLE b p 8) = addr n := congrArg addr h

theorem shiftEpoch (m : Reference.Memory) (a : Args) :
    addr (u64At m (a.state+48)) >>> ComputeEpochAtSlot.log2SlotsPerEpoch a.preset = addr (current m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetTotalActiveBalance.u64At_lt _ _),
    ← ComputeEpochAtSlot.ref_eq_shift a.preset _ (GetTotalActiveBalance.u64At_lt _ _),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show current m a < 2^64 from GetTotalActiveBalance.currentEpoch_lt _ _)]
  rfl


structure Loaded (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU) : Prop
    extends WithVerdict e m a 80 u s where
  state : s.reg 10 = addr a.state
  amount : s.reg 11 = addr (x m a).amount
  rate : s.reg 12 = addr (x m a).rate
  slot : s.reg 13 = addr (u64At m (a.state+48))

def readLog (e : Env) (a : Args) :=
  [rwEvent e 60 false (low e+0) 8,rwEvent e 64 false (low e+8) 8,rwEvent e 68 false a.amount 8,
    rwEvent e 72 false (low e+32) 8,rwEvent e 76 false (a.state+48) 8]

theorem loadData (ha : admitted e m a) (he : Entry .consolidation m a) (h : WithVerdict e m a 60 u s)
    (rate : HoldsU64 s.mem (tmp e) (x m a).rate) :
    ∃ v t, Segment e u s v t (readLog e a) ∧ Loaded e m a v t := by
  let s60 := s
  have h60 : Ready e (mode a) 60 u s60 := h.ready
  obtain ⟨u64,s64,h64,w60,z60⟩ := load8 h60 (by decide) (by decide) (by decide)
    10 (by decide) 2 0 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode60 (mode a) _ h60.board) (low e+0) (localFit ha (by decide)) (by have := lowAligned ha;omega)
    (fun q hq => by rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha (by decide) hq)).1) (by rw [h60.sp];exact (BitVec.ofNat_add (low e) 0).symm)
  obtain ⟨u68,s68,h68,w64,z64⟩ := load8 h64 (by decide) (by decide) (by decide)
    11 (by decide) 2 8 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode64 (mode a) _ h64.board) (low e+8) (localFit ha (by decide)) (by have := lowAligned ha;omega)
    (fun q hq => by rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha (by decide) hq)).1) (by rw [h64.sp];exact (BitVec.ofNat_add (low e) 8).symm)

  have st : s64.reg 10 = addr a.state := by
    rw [z60.value,value h.saved.2.1,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ha.2.argRegs 0 (by change 0 < 6;decide)
  have am : s68.reg 11 = addr a.amount := by
    rw [z64.value,z60.mem,value h.saved.2.2.1,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ha.2.argRegs 1 (by change 1 < 6;decide)
  have read (q) (z : Within a.amount 8 q) : readable a q := .inr (.inr (.inr z))
  obtain ⟨u72,s72,h72,w68,z68⟩ := load8 h68 (by decide) (by decide) (by decide)
    11 (by decide) 11 0 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode68 (mode a) _ h68.board) (a.amount) he.amountFit he.amountAligned
    (fun q z => readRam ha (read q z)) (by rw [am];exact BitVec.add_zero _)
  obtain ⟨u76,s76,h76,w72,z72⟩ := load8 h72 (by decide) (by decide) (by decide)
    12 (by decide) 2 32 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode72 (mode a) _ h72.board) (low e+32) (localFit ha (by decide)) (by have := lowAligned ha;omega)
    (fun q hq => by rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha (by decide) hq)).1) (by rw [h72.sp];exact (BitVec.ofNat_add (low e) 32).symm)

  have sta : s76.reg 10 = addr a.state := by rw [z72.other 10 (by decide),z68.other 10 (by decide),z64.other 10 (by decide),st]
  have hf := stateFit he
  have hs := slotInside he
  have fit : Fits (a.state+48) 8 := by unfold Fits at *;omega
  have al : a.state%8 = 0 := (active he).1
  obtain ⟨u80,s80,h80,w76,z76⟩ := load8 h76 (by decide) (by decide) (by decide)
    13 (by decide) 10 48 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode76 (mode a) _ h76.board) (a.state+48) fit (by omega)
    (fun _ z => readRam ha (slotRead he z)) (by rw [sta];exact (BitVec.ofNat_add _ _).symm)

  have mm : s80.mem = s.mem := by rw [z76.mem,z72.mem,z68.mem,z64.mem,z60.mem]
  refine ⟨_,_,((((w60.join w64).join w68).join w72).join w76),⟨⟨h.toBase.carry h80 mm ((((((h.held).put z60 (by unfold Guard;decide)).put z64 (by unfold Guard;decide)).put z68 (by unfold Guard;decide)).put z72 (by unfold Guard;decide)).put z76 (by unfold Guard;decide)),?_⟩,?_,?_,?_,?_⟩⟩
  · rw [z76.other 15 (by decide),z72.other 15 (by decide),z68.other 15 (by decide),z64.other 15 (by decide),z60.other 15 (by decide),h.verdict]
  · rw [z76.other _ (by decide),sta]
  · rw [z76.other 11 (by decide),z72.other 11 (by decide),z68.value,z64.mem,z60.mem,value (h.original.input ha he.amountFit read)]
    rfl
  · rw [z76.other _ (by decide),z72.value,z68.mem,z64.mem,z60.mem,← show tmp e = low e+32 from rfl,value rate.2]
  · rw [z76.value,z72.mem,z68.mem,z64.mem,z60.mem,value (h.original.input ha fit (fun _ => slotRead he))]

end Lantern.Proofs.RISCV64.ConsolidationUpdate
