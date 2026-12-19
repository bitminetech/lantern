import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def roomLog (e : Env) (a : Args) : List Event := [
    quiet e 64,
    quiet e 68,
    quiet e 72,
    rwEvent e 76 false (stop a) 8,
    quiet e 80,
    quiet e 84,
    quiet e 88,
    quiet e 92]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 64 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.version))
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g17 : s.reg 17 = addr (field a))
    (g5 : s.reg 5 = addr (pos a a.count)) :
    ∃ v t, Ready e a.preset (if gap a < 96 then 364 else 96) v t ∧
      Segment e u s v t (roomLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.version) ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 17 = addr (field a) ∧
      t.reg 5 = addr (pos a a.count) := by
  let s64 := s
  have h64 : Ready e a.preset 64 u s64 := h
  have k64 : Held e s64 := keep
  have b64 : s64.mem = m := orig
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by decide) (by decide) (high 7 (if a.preset = .mainnet then 0x29d else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode64 a.preset _ h64.board) (lantern_validator_room.retireGpr h64.agree h64.board 4 _ 7 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 0x29d else 3) 7)) rfl 7 (by decide)
    ((((if a.preset = .mainnet then 0x29d else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have x64 : s68.reg 7 = addr (if a.preset = .mainnet then 0x29d000 else 0x3000) := by rw [z64.value];cases a.preset <;> rfl
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : s68.mem = m := by rw [m64];exact b64
  obtain ⟨u72,s72,h72,p68,z68⟩ := writeReg h68 (by decide) (by decide) (addi 7 7 (if a.preset = .mainnet then 1808 else 3352))
    (by generalize a.preset = pr; cases pr <;> decide) (decode68 a.preset _ h68.board) (lantern_store_size.retireAddi _ _ h68.agree h68.board 7 7 (if a.preset = .mainnet then 1808 else 3352)) rfl 7 (by decide)
    (s68.reg 7 + ((if a.preset = .mainnet then 1808 else 3352) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have x68 : s72.reg 7 = addr (lastField a.preset) := by rw [z68.value,x64];cases a.preset <;> rfl
  have m68 := z68.mem
  have k72 := k68.put z68 (by unfold Guard;decide)
  have b72 : s72.mem = m := by rw [m68];exact b68
  obtain ⟨u76,s76,h76,p72,z72⟩ := writeReg h72 (by decide) (by decide) (alu 7 10 7 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board) (lantern_store_size.retireAdd _ _ h72.agree h72.board 7 10 7) rfl 7 (by decide)
    (s72.reg 10 + s72.reg 7) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have x72 : s76.reg 7 = addr (stop a) := by rw [z72.value,z68.other 10 (by decide),z64.other 10 (by decide),g10,x68];exact (BitVec.ofNat_add (a.state) (lastField a.preset)).symm
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = m := by rw [m72];exact b72
  obtain ⟨u80,s80,h80,p76,z76⟩ := load8 h76 (by decide) (by decide)
    7 (by decide) 7 0 (by generalize a.preset = pr; cases pr <;> decide) (decode76 a.preset _ h76.board) (stop a) (endSpan he).fit (endSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((endSpan he).rd q hq))
    (by rw [x72];exact BitVec.add_zero _)
  have x76 : s80.reg 7 = addr (a.endOffset) :=
    z76.value.trans (congrArg addr (show readLE s76.mem (stop a) 8 = a.endOffset from by rw [b76];exact he.stop))
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : s80.mem = m := by rw [m76];exact b76
  obtain ⟨u84,s84,h84,p80,z80⟩ := writeReg h80 (by decide) (by decide) (alu 7 10 7 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode80 a.preset _ h80.board) (lantern_store_size.retireAdd _ _ h80.agree h80.board 7 10 7) rfl 7 (by decide)
    (s80.reg 10 + s80.reg 7) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  have x80 : s84.reg 7 = addr (a.state+a.endOffset) := by rw [z80.value,z76.other 10 (by decide),z72.other 10 (by decide),z68.other 10 (by decide),z64.other 10 (by decide),g10,x76];exact (BitVec.ofNat_add (a.state) (a.endOffset)).symm
  have m80 := z80.mem
  have k84 := k80.put z80 (by unfold Guard;decide)
  have b84 : s84.mem = m := by rw [m80];exact b80
  obtain ⟨u88,s88,h88,p84,z84⟩ := writeReg h84 (by decide) (by decide) (alu 7 7 5 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode84 a.preset _ h84.board) (lantern_validator_room.retireSub _ _ h84.agree h84.board 7 7 5) rfl 7 (by decide)
    (s84.reg 7 - s84.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have x84 : s88.reg 7 = addr (gap a) := by rw [z84.value,x80,z80.other 5 (by decide),z76.other 5 (by decide),z72.other 5 (by decide),z68.other 5 (by decide),z64.other 5 (by decide),g5];exact gapSub he
  have m84 := z84.mem
  have k88 := k84.put z84 (by unfold Guard;decide)
  have b88 : s88.mem = m := by rw [m84];exact b84
  obtain ⟨u92,s92,h92,p88,z88⟩ := writeReg h88 (by decide) (by decide) (addi 6 0 96)
    (by generalize a.preset = pr; cases pr <;> decide) (decode88 a.preset _ h88.board) (lantern_store_size.retireAddi _ _ h88.agree h88.board 6 0 96) rfl 6 (by decide)
    (s88.reg 0 + (96 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have x88 : s92.reg 6 = addr (96) := by rw [z88.value];rfl
  have m88 := z88.mem
  have k92 := k88.put z88 (by unfold Guard;decide)
  have b92 : s92.mem = m := by rw [m88];exact b88
  obtain ⟨u96,s96,h96,p92,m92,r92⟩ := jump92 h92 (gap a < 96) (by rw [z88.other 7 (by decide),x84,x88,addrVal (gapLt he)];rfl)
  have k96 : Held e s96 := fun d hd ne => (r92 _).trans (k92 d hd ne)
  have b96 : s96.mem = m := by rw [m92];exact b92
  exact ⟨_,
    _,
    h96,
    (((((((p64.join p68).join p72).join p76).join p80).join p84).join p88).join p92),
    b96,
    k96,
    (by rw [r92 10, z88.other 10 (by decide), z84.other 10 (by decide), z80.other 10 (by decide), z76.other 10 (by decide), z72.other 10 (by decide), z68.other 10 (by decide), z64.other 10 (by decide), g10]),
    (by rw [r92 11, z88.other 11 (by decide), z84.other 11 (by decide), z80.other 11 (by decide), z76.other 11 (by decide), z72.other 11 (by decide), z68.other 11 (by decide), z64.other 11 (by decide), g11]),
    (by rw [r92 12, z88.other 12 (by decide), z84.other 12 (by decide), z80.other 12 (by decide), z76.other 12 (by decide), z72.other 12 (by decide), z68.other 12 (by decide), z64.other 12 (by decide), g12]),
    (by rw [r92 13, z88.other 13 (by decide), z84.other 13 (by decide), z80.other 13 (by decide), z76.other 13 (by decide), z72.other 13 (by decide), z68.other 13 (by decide), z64.other 13 (by decide), g13]),
    (by rw [r92 14, z88.other 14 (by decide), z84.other 14 (by decide), z80.other 14 (by decide), z76.other 14 (by decide), z72.other 14 (by decide), z68.other 14 (by decide), z64.other 14 (by decide), g14]),
    (by rw [r92 15, z88.other 15 (by decide), z84.other 15 (by decide), z80.other 15 (by decide), z76.other 15 (by decide), z72.other 15 (by decide), z68.other 15 (by decide), z64.other 15 (by decide), g15]),
    (by rw [r92 17, z88.other 17 (by decide), z84.other 17 (by decide), z80.other 17 (by decide), z76.other 17 (by decide), z72.other 17 (by decide), z68.other 17 (by decide), z64.other 17 (by decide), g17]),
    (by rw [r92 5, z88.other 5 (by decide), z84.other 5 (by decide), z80.other 5 (by decide), z76.other 5 (by decide), z72.other 5 (by decide), z68.other 5 (by decide), z64.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
