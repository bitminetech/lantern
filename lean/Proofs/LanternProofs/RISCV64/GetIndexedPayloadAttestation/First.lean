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
def firstLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 188 false (payloadAddr a (3 * idx)) 8,
    rwEvent e 192 false (payloadAddr a (3 * idx+1)) 8,
    rwEvent e 196 false (payloadAddr a (3 * idx+2)) 8,
    rwEvent e 200 true (dest a (3 * idx)) 8]


theorem runFirst (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem)
    (en : sufficient a)
    (hit : available a)
    (_hi : idx < 6)
    (h : Ready e a.preset 188 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.out+168))
    (g11 : s.reg 11 = addr (payloadAddr a (3 * idx)))
    (g12 : s.reg 12 = addr (dest a (3 * idx)))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (6 - idx)) :
    ∃ v t, Ready e a.preset 204 v t ∧
      Segment e u s v t (firstLog e a idx) ∧
      Wrote s.mem t.mem (dest a (3 * idx)) 8 (a.payload (3 * idx)) ∧
      Held e t ∧
      t.reg 10 = addr (a.out+168) ∧
      t.reg 11 = addr (payloadAddr a (3 * idx)) ∧
      t.reg 12 = addr (dest a (3 * idx)) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (6 - idx) ∧
      t.reg 15 = addr (a.payload (3 * idx+1)) ∧
      t.reg 17 = addr (a.payload (3 * idx+2)) := by
  let s188 := s
  have h188 : Ready e a.preset 188 u s188 := h
  have k188 : Held e s188 := keep
  have b188 : s188.mem = s.mem := rfl
  obtain ⟨u192,s192,h192,p188,z188⟩ := load8 h188 (by decide) (by decide)
    14 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode188 a.preset _ h188.board) (payloadAddr a (3 * idx)) (payloadSpan he (i:=(3 * idx)) (by omega)).fit (payloadSpan he (i:=(3 * idx)) (by omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((payloadSpan he (i:=(3 * idx)) (by omega)).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x188 : s192.reg 14 = addr (a.payload (3 * idx)) :=
    z188.value.trans (congrArg addr (show readLE s188.mem (payloadAddr a (3 * idx)) 8 = a.payload (3 * idx) from by rw [b188];exact read.readPayload he (by omega)))
  have m188 := z188.mem
  have k192 := k188.put z188 (by unfold Guard;decide)
  have b192 : s192.mem = s.mem := by rw [m188]
  obtain ⟨u196,s196,h196,p192,z192⟩ := load8 h192 (by decide) (by decide)
    15 (by decide) 11 8 (by generalize a.preset = pr; cases pr <;> decide) (decode192 a.preset _ h192.board) (payloadAddr a (3 * idx+1)) (payloadSpan he (i:=(3 * idx+1)) (by omega)).fit (payloadSpan he (i:=(3 * idx+1)) (by omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((payloadSpan he (i:=(3 * idx+1)) (by omega)).rd q hq))
    (by rw [z188.other 11 (by decide),g11];apply plusAddr (y:=8);unfold payloadAddr;omega)
  have x192 : s196.reg 15 = addr (a.payload (3 * idx+1)) :=
    z192.value.trans (congrArg addr (show readLE s192.mem (payloadAddr a (3 * idx+1)) 8 = a.payload (3 * idx+1) from by rw [b192];exact read.readPayload he (by omega)))
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : s196.mem = s.mem := by rw [m192];exact b192
  obtain ⟨u200,s200,h200,p196,z196⟩ := load8 h196 (by decide) (by decide)
    17 (by decide) 11 16 (by generalize a.preset = pr; cases pr <;> decide) (decode196 a.preset _ h196.board) (payloadAddr a (3 * idx+2)) (payloadSpan he (i:=(3 * idx+2)) (by omega)).fit (payloadSpan he (i:=(3 * idx+2)) (by omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((payloadSpan he (i:=(3 * idx+2)) (by omega)).rd q hq))
    (by rw [z192.other 11 (by decide),z188.other 11 (by decide),g11];apply plusAddr (y:=16);unfold payloadAddr;omega)
  have x196 : s200.reg 17 = addr (a.payload (3 * idx+2)) :=
    z196.value.trans (congrArg addr (show readLE s196.mem (payloadAddr a (3 * idx+2)) 8 = a.payload (3 * idx+2) from by rw [b196];exact read.readPayload he (by omega)))
  have m196 := z196.mem
  have k200 := k196.put z196 (by unfold Guard;decide)
  have b200 : s200.mem = s.mem := by rw [m196];exact b196
  obtain ⟨u204,s204,h204,p200,r200,wr200⟩ := storeOutput ha h200 (by decide) (by decide)
    14 12 0 (by generalize a.preset = pr; cases pr <;> decide) (decode200 a.preset _ h200.board)
    (destSpan he en hit (i:=(3 * idx)) (by omega)).fit ((destSpan he en hit (i:=(3 * idx)) (by omega)).aligned) (by rw [z196.other 12 (by decide),z192.other 12 (by decide),z188.other 12 (by decide),g12];exact BitVec.add_zero _)
    (destSpan he en hit (i:=(3 * idx)) (by omega)).wr (x:=a.payload (3 * idx)) (by rw [z196.other 14 (by decide), z192.other 14 (by decide), x188]) (by rw [← he.payload (3 * idx) (by omega)];exact Lantern.Reference.GetPtc.u64At_lt ..)
  have k204 : Held e s204 := fun d hd ne => (r200 _).trans (k200 d hd ne)
  rw [b200] at wr200
  have b204 := wr200
  exact ⟨_,
    _,
    h204,
    (((p188.join p192).join p196).join p200),
    b204,
    k204,
    (by rw [r200 10, z196.other 10 (by decide), z192.other 10 (by decide), z188.other 10 (by decide), g10]),
    (by rw [r200 11, z196.other 11 (by decide), z192.other 11 (by decide), z188.other 11 (by decide), g11]),
    (by rw [r200 12, z196.other 12 (by decide), z192.other 12 (by decide), z188.other 12 (by decide), g12]),
    (by rw [r200 13, z196.other 13 (by decide), z192.other 13 (by decide), z188.other 13 (by decide), g13]),
    (by rw [r200 16, z196.other 16 (by decide), z192.other 16 (by decide), z188.other 16 (by decide), g16]),
    (by rw [r200 15, z196.other 15 (by decide), x192]),
    (by rw [r200 17, x196])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
