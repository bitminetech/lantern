import LanternProofs.PayloadIndexArithmetic
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def roomLog (e : Env) (a : Args) : List Event := [
    rwEvent e 0 false (a.out) 8,
    quiet e 4,
    quiet e 8,
    quiet e 12]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 0 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.vote))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset (if a.capacity < need a then 236 else 16) v t ∧
      Segment e u s v t (roomLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.vote) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (a.out) := by
  let s0 := s
  have h0 : Ready e a.preset 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = s.mem := rfl
  obtain ⟨u4,s4,h4,p0,z0⟩ := load8 h0 (by decide) (by decide)
    14 (by decide) 13 0 (by generalize a.preset = pr; cases pr <;> decide) (decode0 a.preset _ h0.board) (a.out) (headerSpan he).fit (headerSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((headerSpan he).rd q hq))
    (by rw [g13];exact BitVec.add_zero _)
  have x0 : s4.reg 14 = addr (a.capacity) :=
    z0.value.trans (congrArg addr (show readLE s0.mem (a.out) 8 = a.capacity from by rw [b0,orig];exact he.size))
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : s4.mem = s.mem := by rw [m0]
  obtain ⟨u8,s8,h8,p4,z4⟩ := writeReg h4 (by decide) (by decide) (high 15 (if a.preset = .mainnet then 1 else 0))
    (by generalize a.preset = pr; cases pr <;> decide) (decode4 a.preset _ h4.board) (lantern_validator_room.retireGpr h4.agree h4.board 4 _ 15 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 1 else 0) 15)) rfl 15 (by decide)
    ((((if a.preset = .mainnet then 1 else 0) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s8.reg 15 = addr ((((if a.preset = .mainnet then 1 else 0) : BitVec 20).toNat * 4096)) := by rw [z4.value];generalize a.preset = pr;cases pr <;> rfl
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = s.mem := by rw [m4];exact b4
  obtain ⟨u12,s12,h12,p8,z8⟩ := writeReg h8 (by decide) (by decide) (addi 15 15 (if a.preset = .mainnet then 168 else 296))
    (by generalize a.preset = pr; cases pr <;> decide) (decode8 a.preset _ h8.board) (lantern_store_size.retireAddi _ _ h8.agree h8.board 15 15 (if a.preset = .mainnet then 168 else 296)) rfl 15 (by decide)
    (s8.reg 15 + ((if a.preset = .mainnet then 168 else 296) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have x8 : s12.reg 15 = addr (need a) := by rw [z8.value,x4];unfold need;generalize a.preset = pr;cases pr <;> rfl
  have m8 := z8.mem
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : s12.mem = s.mem := by rw [m8];exact b8
  obtain ⟨u16,s16,h16,p12,m12,r12⟩ := jump12 h12 (a.capacity < need a) (by rw [z8.other 14 (by decide),z4.other 14 (by decide),x0,x8,addrVal (capacityLt he),addrVal (needLt a)])
  have k16 : Held e s16 := fun d hd ne => (r12 _).trans (k12 d hd ne)
  have b16 : s16.mem = s.mem := by rw [m12];exact b12
  exact ⟨_,
    _,
    h16,
    (((p0.join p4).join p8).join p12),
    b16,
    k16,
    (by rw [r12 10, z8.other 10 (by decide), z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [r12 11, z8.other 11 (by decide), z4.other 11 (by decide), z0.other 11 (by decide), g11]),
    (by rw [r12 12, z8.other 12 (by decide), z4.other 12 (by decide), z0.other 12 (by decide), g12]),
    (by rw [r12 13, z8.other 13 (by decide), z4.other 13 (by decide), z0.other 13 (by decide), g13])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
