import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Extra

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def checkdepositLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    quiet e 88,
    quiet e 92,
    quiet e 96,
    rwEvent e 100 false (finalizedAt a) 8,
    rwEvent e 104 false (record a idx+80) 8,
    quiet e 108]


theorem runCheckDeposit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkDeposit idx))
    (orig : s.mem = m)
    (h : Ready e a.preset 88 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx)) :
    ∃ v t, Ready e a.preset (if ¬active a idx then 300 else 112) v t ∧
      Segment e u s v t (checkdepositLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.request) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) := by
  let s88 := s
  have h88 : Ready e a.preset 88 u s88 := h
  have k88 : Held e s88 := keep
  have b88 : s88.mem = s.mem := rfl
  have hi : idx < a.size := hp
  obtain ⟨u92,s92,h92,p88,z88⟩ := writeReg h88 (by decide) (by decide) (high 28 (if a.preset = .mainnet then 656 else 2))
    (by generalize a.preset = pr; cases pr <;> decide) (decode88 a.preset _ h88.board) (lantern_validator_room.retireGpr h88.agree h88.board 4 _ 28 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 656 else 2) 28)) rfl 28 (by decide)
    ((((if a.preset = .mainnet then 656 else 2) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have x88 : s92.reg 28 = addr ((((if a.preset = .mainnet then 656 else 2) : BitVec 20).toNat * 4096)) := by rw [z88.value];generalize a.preset = pr;cases pr <;> rfl
  have m88 := z88.mem
  have k92 := k88.put z88 (by unfold Guard;decide)
  have b92 : s92.mem = s.mem := by rw [m88]
  obtain ⟨u96,s96,h96,p92,z92⟩ := writeReg h92 (by decide) (by decide) (addi 28 28 (if a.preset = .mainnet then 448 else 3008))
    (by generalize a.preset = pr; cases pr <;> decide) (decode92 a.preset _ h92.board) (lantern_store_size.retireAddi _ _ h92.agree h92.board 28 28 (if a.preset = .mainnet then 448 else 3008)) rfl 28 (by decide)
    (s92.reg 28 + ((if a.preset = .mainnet then 448 else 3008) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have x92 : s96.reg 28 = addr (IsActiveBuilder.finalizedCheckpointEpochOffset a.preset) := by rw [z92.value,x88];generalize a.preset = pr;cases pr <;> rfl
  have m92 := z92.mem
  have k96 := k92.put z92 (by unfold Guard;decide)
  have b96 : s96.mem = s.mem := by rw [m92];exact b92
  obtain ⟨u100,s100,h100,p96,z96⟩ := writeReg h96 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode96 a.preset _ h96.board) (lantern_store_size.retireAdd _ _ h96.agree h96.board 28 10 28) rfl 28 (by decide)
    (s96.reg 10 + s96.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  have x96 : s100.reg 28 = addr (a.state+IsActiveBuilder.finalizedCheckpointEpochOffset a.preset) := by rw [z96.value,z92.other 10 (by decide),z88.other 10 (by decide),g10,x92];exact (plusAddr _ _ _ rfl)
  have m96 := z96.mem
  have k100 := k96.put z96 (by unfold Guard;decide)
  have b100 : s100.mem = s.mem := by rw [m96];exact b96
  obtain ⟨u104,s104,h104,p100,z100⟩ := load8 h100 (by decide) (by decide)
    6 (by decide) 28 0 (by generalize a.preset = pr; cases pr <;> decide) (decode100 a.preset _ h100.board) (finalizedAt a) (finalSpan he).fit (finalSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((finalSpan he).rd q hq))
    (by rw [x96];exact plusAddr _ 0 _ rfl)
  have x100 : s104.reg 6 = addr (a.finalized.toNat) :=
    z100.value.trans (congrArg addr (show readLE s100.mem (finalizedAt a) 8 = a.finalized.toNat from by rw [b100,orig];exact he.finalized))
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : s104.mem = s.mem := by rw [m100];exact b100
  obtain ⟨u108,s108,h108,p104,z104⟩ := load8 h104 (by decide) (by decide)
    5 (by decide) 15 80 (by generalize a.preset = pr; cases pr <;> decide) (decode104 a.preset _ h104.board) (record a idx+80) (depositSpan he hi).fit (depositSpan he hi).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((depositSpan he hi).rd q hq))
    (by rw [z100.other 15 (by decide),z96.other 15 (by decide),z92.other 15 (by decide),z88.other 15 (by decide),g15];exact plusAddr _ 80 _ rfl)
  have x104 : s108.reg 5 = addr ((a.builder idx).depositEpoch.toNat) :=
    z104.value.trans (congrArg addr (show readLE s104.mem (record a idx+80) 8 = (a.builder idx).depositEpoch.toNat from by rw [b104,orig];exact he.deposits idx hi))
  have m104 := z104.mem
  have k108 := k104.put z104 (by unfold Guard;decide)
  have b108 : s108.mem = s.mem := by rw [m104];exact b104
  obtain ⟨u112,s112,h112,p108,m108,r108⟩ := jump108 h108 (¬active a idx) (by rw [x104,z104.other 6 (by decide),x100];rw [addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)];exact Nat.not_lt.symm)
  have k112 : Held e s112 := fun d hd ne => (r108 _).trans (k108 d hd ne)
  have b112 : s112.mem = s.mem := by rw [m108];exact b108
  exact ⟨_,
    _,
    h112,
    (((((p88.join p92).join p96).join p100).join p104).join p108),
    b112,
    k112,
    (by rw [r108 10, z104.other 10 (by decide), z100.other 10 (by decide), z96.other 10 (by decide), z92.other 10 (by decide), z88.other 10 (by decide), g10]),
    (by rw [r108 11, z104.other 11 (by decide), z100.other 11 (by decide), z96.other 11 (by decide), z92.other 11 (by decide), z88.other 11 (by decide), g11]),
    (by rw [r108 12, z104.other 12 (by decide), z100.other 12 (by decide), z96.other 12 (by decide), z92.other 12 (by decide), z88.other 12 (by decide), g12]),
    (by rw [r108 14, z104.other 14 (by decide), z100.other 14 (by decide), z96.other 14 (by decide), z92.other 14 (by decide), z88.other 14 (by decide), g14]),
    (by rw [r108 15, z104.other 15 (by decide), z100.other 15 (by decide), z96.other 15 (by decide), z92.other 15 (by decide), z88.other 15 (by decide), g15]),
    (by rw [r108 16, z104.other 16 (by decide), z100.other 16 (by decide), z96.other 16 (by decide), z92.other 16 (by decide), z88.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
