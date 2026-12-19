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
def forkLog (e : Env) (a : Args) : List Event := [
    rwEvent e 16 false (body a+32) 8,
    rwEvent e 20 false (a.state+48) 8,
    rwEvent e 24 false (a.config+112) 8,
    quiet e 28,
    quiet e 32,
    quiet e 36]


theorem runFork (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 16 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.vote))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset (if epoch a < a.forkEpoch then 244 else 40) v t ∧
      Segment e u s v t (forkLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.vote) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (a.requested) ∧
      t.reg 15 = addr (nowEpoch a) ∧
      t.reg 17 = addr (epoch a) := by
  let s16 := s
  have h16 : Ready e a.preset 16 u s16 := h
  have k16 : Held e s16 := keep
  have b16 : s16.mem = s.mem := rfl
  obtain ⟨u20,s20,h20,p16,z16⟩ := load8 h16 (by decide) (by decide)
    14 (by decide) 11 (if a.preset = .mainnet then 96 else 40) (by generalize a.preset = pr; cases pr <;> decide) (decode16 a.preset _ h16.board) (body a+32) (payloadSpan he (i:=4) (by decide)).fit (payloadSpan he (i:=4) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((payloadSpan he (i:=4) (by decide)).rd q hq))
    (by rw [g11];apply Eq.trans _ (requestedAddr a);generalize a.preset = pr;cases pr <;> rfl)
  have x16 : s20.reg 14 = addr (a.requested) :=
    z16.value.trans (congrArg addr (show readLE s16.mem (body a+32) 8 = a.requested from by rw [b16,orig];exact he.requested))
  have m16 := z16.mem
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : s20.mem = s.mem := by rw [m16]
  obtain ⟨u24,s24,h24,p20,z20⟩ := load8 h20 (by decide) (by decide)
    15 (by decide) 10 48 (by generalize a.preset = pr; cases pr <;> decide) (decode20 a.preset _ h20.board) (a.state+48) (currentSpan he).fit (currentSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((currentSpan he).rd q hq))
    (by rw [z16.other 10 (by decide),g10];apply plusAddr (y:=48);omega)
  have x20 : s24.reg 15 = addr (a.current) :=
    z20.value.trans (congrArg addr (show readLE s20.mem (a.state+48) 8 = a.current from by rw [b20,orig];exact he.current))
  have m20 := z20.mem
  have k24 := k20.put z20 (by unfold Guard;decide)
  have b24 : s24.mem = s.mem := by rw [m20];exact b20
  obtain ⟨u28,s28,h28,p24,z24⟩ := load8 h24 (by decide) (by decide)
    16 (by decide) 12 112 (by generalize a.preset = pr; cases pr <;> decide) (decode24 a.preset _ h24.board) (a.config+112) (forkSpan he).fit (forkSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((forkSpan he).rd q hq))
    (by rw [z20.other 12 (by decide),z16.other 12 (by decide),g12];apply plusAddr (y:=112);omega)
  have x24 : s28.reg 16 = addr (a.forkEpoch) :=
    z24.value.trans (congrArg addr (show readLE s24.mem (a.config+112) 8 = a.forkEpoch from by rw [b24,orig];exact he.forkEpoch))
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : s28.mem = s.mem := by rw [m24];exact b24
  obtain ⟨u32,s32,h32,p28,z28⟩ := writeReg h28 (by decide) (by decide) (shift 17 14 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode28 a.preset _ h28.board) (lantern_store_size.retireSrl _ _ h28.agree h28.board 17 14 (if a.preset = .mainnet then 5 else 3)) rfl 17 (by decide)
    (s28.reg 14 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have x28 : s32.reg 17 = addr (epoch a) := by rw [z28.value,z24.other 14 (by decide),z20.other 14 (by decide),x16];exact Eq.trans (show _ = addr (a.requested) >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by generalize a.preset = pr;cases pr <;> rfl) (Lantern.Reference.GetPtc.quotient a.preset (requestedLt he))
  have m28 := z28.mem
  have k32 := k28.put z28 (by unfold Guard;decide)
  have b32 : s32.mem = s.mem := by rw [m28];exact b28
  obtain ⟨u36,s36,h36,p32,z32⟩ := writeReg h32 (by decide) (by decide) (shift 15 15 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode32 a.preset _ h32.board) (lantern_store_size.retireSrl _ _ h32.agree h32.board 15 15 (if a.preset = .mainnet then 5 else 3)) rfl 15 (by decide)
    (s32.reg 15 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have x32 : s36.reg 15 = addr (nowEpoch a) := by rw [z32.value,z28.other 15 (by decide),z24.other 15 (by decide),x20];exact Eq.trans (show _ = addr (a.current) >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by generalize a.preset = pr;cases pr <;> rfl) (Lantern.Reference.GetPtc.quotient a.preset (currentLt he))
  have m32 := z32.mem
  have k36 := k32.put z32 (by unfold Guard;decide)
  have b36 : s36.mem = s.mem := by rw [m32];exact b32
  obtain ⟨u40,s40,h40,p36,m36,r36⟩ := jump36 h36 (epoch a < a.forkEpoch) (by rw [z32.other 17 (by decide),x28,z32.other 16 (by decide),z28.other 16 (by decide),x24,addrVal (epochLt he),addrVal (forkLt he)])
  have k40 : Held e s40 := fun d hd ne => (r36 _).trans (k36 d hd ne)
  have b40 : s40.mem = s.mem := by rw [m36];exact b36
  exact ⟨_,
    _,
    h40,
    (((((p16.join p20).join p24).join p28).join p32).join p36),
    b40,
    k40,
    (by rw [r36 10, z32.other 10 (by decide), z28.other 10 (by decide), z24.other 10 (by decide), z20.other 10 (by decide), z16.other 10 (by decide), g10]),
    (by rw [r36 11, z32.other 11 (by decide), z28.other 11 (by decide), z24.other 11 (by decide), z20.other 11 (by decide), z16.other 11 (by decide), g11]),
    (by rw [r36 13, z32.other 13 (by decide), z28.other 13 (by decide), z24.other 13 (by decide), z20.other 13 (by decide), z16.other 13 (by decide), g13]),
    (by rw [r36 14, z32.other 14 (by decide), z28.other 14 (by decide), z24.other 14 (by decide), z20.other 14 (by decide), x16]),
    (by rw [r36 15, x32]),
    (by rw [r36 17, z32.other 17 (by decide), x28])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
