import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def roomLog (e : Env) (a : Args) : List Event := [
    quiet e 0,
    quiet e 4,
    quiet e 8,
    rwEvent e 12 false (header a) 8,
    rwEvent e 16 false (header a+8) 8,
    rwEvent e 20 false (header a+16) 8,
    quiet e 24,
    quiet e 28,
    quiet e 32,
    quiet e 36,
    quiet e 40,
    quiet e 44,
    quiet e 48]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 0 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (_g11 : s.reg 11 = addr (a.config))
    (g12 : s.reg 12 = addr (a.scratch))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset (if room a < 40*slots a then 356 else 52) v t ∧
      Segment e u s v t (roomLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (used a) ∧
      t.reg 16 = addr (a.count) ∧
      t.reg 28 = addr (header a) ∧
      t.reg 12 = addr (a.scratch) := by
  let s0 := s
  have h0 : Ready e a.preset 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = s.mem := rfl
  obtain ⟨u4,s4,h4,p0,z0⟩ := writeReg h0 (by decide) (by decide) (high 28 (if a.preset = .mainnet then 669 else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode0 a.preset _ h0.board) (lantern_validator_room.retireGpr h0.agree h0.board 4 _ 28 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 669 else 3) 28)) rfl 28 (by decide)
    ((((if a.preset = .mainnet then 669 else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s4.reg 28 = addr ((((if a.preset = .mainnet then 669 else 3) : BitVec 20).toNat * 4096)) := by rw [z0.value];generalize a.preset = pr;cases pr <;> rfl
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : s4.mem = s.mem := by rw [m0]
  obtain ⟨u8,s8,h8,p4,z4⟩ := writeReg h4 (by decide) (by decide) (addi 28 28 (if a.preset = .mainnet then 1808 else 3352))
    (by generalize a.preset = pr; cases pr <;> decide) (decode4 a.preset _ h4.board) (lantern_store_size.retireAddi _ _ h4.agree h4.board 28 28 (if a.preset = .mainnet then 1808 else 3352)) rfl 28 (by decide)
    (s4.reg 28 + ((if a.preset = .mainnet then 1808 else 3352) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s8.reg 28 = addr (payOffset a.preset+112*slots a) := by rw [z4.value,x0];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = s.mem := by rw [m4];exact b4
  obtain ⟨u12,s12,h12,p8,z8⟩ := writeReg h8 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode8 a.preset _ h8.board) (lantern_store_size.retireAdd _ _ h8.agree h8.board 28 10 28) rfl 28 (by decide)
    (s8.reg 10 + s8.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have x8 : s12.reg 28 = addr (header a) := by rw [z8.value,z4.other 10 (by decide),z0.other 10 (by decide),g10,x4];exact plusAddr (a.state) (payOffset a.preset+112*slots a) (header a) (by unfold header pay;omega)
  have m8 := z8.mem
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : s12.mem = s.mem := by rw [m8];exact b8
  obtain ⟨u16,s16,h16,p12,z12⟩ := load8 h12 (by decide) (by decide)
    15 (by decide) 28 0 (by generalize a.preset = pr; cases pr <;> decide) (decode12 a.preset _ h12.board) (header a) (headerSpan he (off:=0) (by decide)).fit (headerSpan he (off:=0) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((headerSpan he (off:=0) (by decide)).rd q hq))
    (by rw [x8];exact BitVec.add_zero _)
  have x12 : s16.reg 15 = addr (a.start) :=
    z12.value.trans (congrArg addr (show readLE s12.mem (header a) 8 = a.start from by rw [b12,orig];exact he.start))
  have m12 := z12.mem
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : s16.mem = s.mem := by rw [m12];exact b12
  obtain ⟨u20,s20,h20,p16,z16⟩ := load8 h16 (by decide) (by decide)
    16 (by decide) 28 8 (by generalize a.preset = pr; cases pr <;> decide) (decode16 a.preset _ h16.board) (header a+8) (headerSpan he (off:=8) (by decide)).fit (headerSpan he (off:=8) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((headerSpan he (off:=8) (by decide)).rd q hq))
    (by rw [z12.other 28 (by decide),x8];apply plusAddr (y:=8);omega)
  have x16 : s20.reg 16 = addr (a.count) :=
    z16.value.trans (congrArg addr (show readLE s16.mem (header a+8) 8 = a.count from by rw [b16,orig];exact he.count))
  have m16 := z16.mem
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : s20.mem = s.mem := by rw [m16];exact b16
  obtain ⟨u24,s24,h24,p20,z20⟩ := load8 h20 (by decide) (by decide)
    14 (by decide) 28 16 (by generalize a.preset = pr; cases pr <;> decide) (decode20 a.preset _ h20.board) (header a+16) (headerSpan he (off:=16) (by decide)).fit (headerSpan he (off:=16) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((headerSpan he (off:=16) (by decide)).rd q hq))
    (by rw [z16.other 28 (by decide),z12.other 28 (by decide),x8];apply plusAddr (y:=16);omega)
  have x20 : s24.reg 14 = addr (a.stop) :=
    z20.value.trans (congrArg addr (show readLE s20.mem (header a+16) 8 = a.stop from by rw [b20,orig];exact he.stop))
  have m20 := z20.mem
  have k24 := k20.put z20 (by unfold Guard;decide)
  have b24 : s24.mem = s.mem := by rw [m20];exact b20
  obtain ⟨u28,s28,h28,p24,z24⟩ := writeReg h24 (by decide) (by decide) (shift 5 16 5 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode24 a.preset _ h24.board) (lantern_store_size.retireSll _ _ h24.agree h24.board 5 16 5) rfl 5 (by decide)
    (s24.reg 16 <<< (5:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have x24 : s28.reg 5 = addr (32*(a.count)) := by rw [z24.value,z20.other 16 (by decide),x16,leftShift,Nat.mul_comm]
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : s28.mem = s.mem := by rw [m24];exact b24
  obtain ⟨u32,s32,h32,p28,z28⟩ := writeReg h28 (by decide) (by decide) (alu 15 15 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode28 a.preset _ h28.board) (lantern_store_size.retireAdd _ _ h28.agree h28.board 15 15 5) rfl 15 (by decide)
    (s28.reg 15 + s28.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have x28 : s32.reg 15 = addr (a.start+32*a.count) := by rw [z28.value,z24.other 15 (by decide),z20.other 15 (by decide),z16.other 15 (by decide),x12,x24];exact plusAddr (a.start) (32*(a.count)) (a.start+32*a.count) (by omega)
  have m28 := z28.mem
  have k32 := k28.put z28 (by unfold Guard;decide)
  have b32 : s32.mem = s.mem := by rw [m28];exact b28
  obtain ⟨u36,s36,h36,p32,z32⟩ := writeReg h32 (by decide) (by decide) (shift 5 16 3 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode32 a.preset _ h32.board) (lantern_store_size.retireSll _ _ h32.agree h32.board 5 16 3) rfl 5 (by decide)
    (s32.reg 16 <<< (3:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have x32 : s36.reg 5 = addr (8*(a.count)) := by rw [z32.value,z28.other 16 (by decide),z24.other 16 (by decide),z20.other 16 (by decide),x16,leftShift,Nat.mul_comm]
  have m32 := z32.mem
  have k36 := k32.put z32 (by unfold Guard;decide)
  have b36 : s36.mem = s.mem := by rw [m32];exact b32
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by decide) (by decide) (alu 15 15 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode36 a.preset _ h36.board) (lantern_store_size.retireAdd _ _ h36.agree h36.board 15 15 5) rfl 15 (by decide)
    (s36.reg 15 + s36.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have x36 : s40.reg 15 = addr (used a) := by rw [z36.value,z32.other 15 (by decide),x28,x32];exact plusAddr (a.start+32*a.count) (8*(a.count)) (used a) (by unfold used;omega)
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : s40.mem = s.mem := by rw [m36];exact b36
  obtain ⟨u44,s44,h44,p40,z40⟩ := writeReg h40 (by decide) (by decide) (alu 14 14 15 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode40 a.preset _ h40.board) (lantern_validator_room.retireGpr h40.agree h40.board 4 _ 14 _ (exec_RTYPE _ s40 (h40.agree.regs.next _) 15 14 14 .SUB)) rfl 14 (by decide)
    (s40.reg 14 - s40.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have x40 : s44.reg 14 = addr (room a) := by rw [z40.value,z36.other 14 (by decide),z32.other 14 (by decide),z28.other 14 (by decide),z24.other 14 (by decide),x20,x36,addrDiff he.live];rfl
  have m40 := z40.mem
  have k44 := k40.put z40 (by unfold Guard;decide)
  have b44 : s44.mem = s.mem := by rw [m40];exact b40
  obtain ⟨u48,s48,h48,p44,z44⟩ := writeReg h44 (by decide) (by decide) (addi 5 0 (if a.preset = .mainnet then 1280 else 320))
    (by generalize a.preset = pr; cases pr <;> decide) (decode44 a.preset _ h44.board) (lantern_store_size.retireAddi _ _ h44.agree h44.board 5 0 (if a.preset = .mainnet then 1280 else 320)) rfl 5 (by decide)
    (s44.reg 0 + ((if a.preset = .mainnet then 1280 else 320) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have x44 : s48.reg 5 = addr (40*slots a) := by rw [z44.value,show s44.reg 0 = 0 from rfl];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  have m44 := z44.mem
  have k48 := k44.put z44 (by unfold Guard;decide)
  have b48 : s48.mem = s.mem := by rw [m44];exact b44
  obtain ⟨u52,s52,h52,p48,m48,r48⟩ := jump48 h48 (room a < 40*slots a) (by rw [z44.other 14 (by decide),x40,x44,addrVal (roomLt he),addrVal (slotsLt a)])
  have k52 : Held e s52 := fun d hd ne => (r48 _).trans (k48 d hd ne)
  have b52 : s52.mem = s.mem := by rw [m48];exact b48
  exact ⟨_,
    _,
    h52,
    ((((((((((((p0.join p4).join p8).join p12).join p16).join p20).join p24).join p28).join p32).join p36).join p40).join p44).join p48),
    b52,
    k52,
    (by rw [r48 10, z44.other 10 (by decide), z40.other 10 (by decide), z36.other 10 (by decide), z32.other 10 (by decide), z28.other 10 (by decide), z24.other 10 (by decide), z20.other 10 (by decide), z16.other 10 (by decide), z12.other 10 (by decide), z8.other 10 (by decide), z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [r48 13, z44.other 13 (by decide), z40.other 13 (by decide), z36.other 13 (by decide), z32.other 13 (by decide), z28.other 13 (by decide), z24.other 13 (by decide), z20.other 13 (by decide), z16.other 13 (by decide), z12.other 13 (by decide), z8.other 13 (by decide), z4.other 13 (by decide), z0.other 13 (by decide), g13]),
    (by rw [r48 15, z44.other 15 (by decide), z40.other 15 (by decide), x36]),
    (by rw [r48 16, z44.other 16 (by decide), z40.other 16 (by decide), z36.other 16 (by decide), z32.other 16 (by decide), z28.other 16 (by decide), z24.other 16 (by decide), z20.other 16 (by decide), x16]),
    (by rw [r48 28, z44.other 28 (by decide), z40.other 28 (by decide), z36.other 28 (by decide), z32.other 28 (by decide), z28.other 28 (by decide), z24.other 28 (by decide), z20.other 28 (by decide), z16.other 28 (by decide), z12.other 28 (by decide), x8]),
    (by rw [r48 12, z44.other 12 (by decide), z40.other 12 (by decide), z36.other 12 (by decide), z32.other 12 (by decide), z28.other 12 (by decide), z24.other 12 (by decide), z20.other 12 (by decide), z16.other 12 (by decide), z12.other 12 (by decide), z8.other 12 (by decide), z4.other 12 (by decide), z0.other 12 (by decide), g12])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
