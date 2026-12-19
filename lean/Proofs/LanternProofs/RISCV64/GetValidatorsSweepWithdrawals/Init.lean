import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}

open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)

def initLog (e : Env) (a : Args) : List Event := [
    rwEvent e 24 false (a.number) 8,
    rwEvent e 28 true (a.out+0) 8,
    rwEvent e 32 true (a.out+8) 8,
    quiet e 36,
    rwEvent e 40 true (a.out+16) 8,
    quiet e 44,
    rwEvent e 48 true (a.out+24) 8,
    rwEvent e 52 true (a.out+32) 8]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 24 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.number))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a-1)) :
    ∃ v t, Ready e a.mode 56 v t ∧
      Segment e u s v t (initLog e a) ∧
      Published m a t.mem #[] (UInt64.ofNat a.first) 0 ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a-1) := by
  let s24 := s
  have h24 : Ready e a.mode 24 u s24 := h
  have k24 : Held e s24 := keep
  have b24 : s24.mem = m := orig
  obtain ⟨u28,s28,h28,p24,z24⟩ := load8 h24 (by decide) (by decide)
    5 (by decide) 11 0 (by generalize a.mode = pr; cases pr <;> decide) (decode24 a.mode _ h24.board) (a.number) (indexSpan he).fit (indexSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((indexSpan he).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x24 : s28.reg 5 = addr (a.first) :=
    z24.value.trans (congrArg addr (show readLE s24.mem (a.number) 8 = a.first from by rw [b24];exact he.index))
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : s28.mem = m := by rw [m24];exact b24
  obtain ⟨u32,s32,h32,p28,r28,wr28⟩ := storeOutput ha h28 (by decide) (by decide)
    5 14 0 (by generalize a.mode = pr; cases pr <;> decide) (decode28 a.mode _ h28.board)
    (outSpan he (off:=0) (by decide) (by decide)).fit ((outSpan he (off:=0) (by decide) (by decide)).aligned rfl) (by rw [z24.other 14 (by decide),g14];exact BitVec.add_zero _)
    (outSpan he (off:=0) (by decide) (by decide)).wr (x:=a.first) x24 he.firstLt
  have k32 : Held e s32 := fun d hd ne => (r28 _).trans (k28 d hd ne)
  rw [b28] at wr28
  have b32 := (beginChange m).push wr28 (by simp) (by simp)
  obtain ⟨u36,s36,h36,p32,r32,wr32⟩ := storeOutput ha h32 (by decide) (by decide)
    0 14 8 (by generalize a.mode = pr; cases pr <;> decide) (decode32 a.mode _ h32.board)
    (outSpan he (off:=8) (by decide) (by decide)).fit ((outSpan he (off:=8) (by decide) (by decide)).aligned rfl) (by rw [r28 14,z24.other 14 (by decide),g14];exact (BitVec.ofNat_add (a.out) 8).symm)
    (outSpan he (off:=8) (by decide) (by decide)).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k36 : Held e s36 := fun d hd ne => (r32 _).trans (k32 d hd ne)
  have b36 := b32.push wr32 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by decide) (by decide) (addi 5 0 (if a.mode.preset = .mainnet then 792 else 216))
    (by generalize a.mode = pr; cases pr <;> decide) (decode36 a.mode _ h36.board) (lantern_store_size.retireAddi _ _ h36.agree h36.board 5 0 (if a.mode.preset = .mainnet then 792 else 216)) rfl 5 (by decide)
    (s36.reg 0 + ((if a.mode.preset = .mainnet then 792 else 216) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have x36 : s40.reg 5 = addr (listBytes a.preset) := by rw [z36.value,show s36.reg 0 = 0 from rfl];unfold listBytes maxCount;unfold Args.mode;cases a.preset <;> cases a.era <;> rfl
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 := b36
  rw [← show s40.mem = s36.mem by rw [m36]] at b40
  obtain ⟨u44,s44,h44,p40,r40,wr40⟩ := storeOutput ha h40 (by decide) (by decide)
    5 14 16 (by generalize a.mode = pr; cases pr <;> decide) (decode40 a.mode _ h40.board)
    (outSpan he (off:=16) (by decide) (by decide)).fit ((outSpan he (off:=16) (by decide) (by decide)).aligned rfl) (by rw [z36.other 14 (by decide),r32 14,r28 14,z24.other 14 (by decide),g14];exact (BitVec.ofNat_add (a.out) 16).symm)
    (outSpan he (off:=16) (by decide) (by decide)).wr (x:=listBytes a.preset) x36 (sizeLt a)
  have k44 : Held e s44 := fun d hd ne => (r40 _).trans (k40 d hd ne)
  have b44 := b40.push wr40 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  obtain ⟨u48,s48,h48,p44,z44⟩ := writeReg h44 (by decide) (by decide) (addi 5 0 24)
    (by generalize a.mode = pr; cases pr <;> decide) (decode44 a.mode _ h44.board) (lantern_store_size.retireAddi _ _ h44.agree h44.board 5 0 24) rfl 5 (by decide)
    (s44.reg 0 + (24 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have x44 : s48.reg 5 = addr (24) := by rw [z44.value,show s44.reg 0 = 0 from rfl];rfl
  have m44 := z44.mem
  have k48 := k44.put z44 (by unfold Guard;decide)
  have b48 := b44
  rw [← show s48.mem = s44.mem by rw [m44]] at b48
  obtain ⟨u52,s52,h52,p48,r48,wr48⟩ := storeOutput ha h48 (by decide) (by decide)
    5 14 24 (by generalize a.mode = pr; cases pr <;> decide) (decode48 a.mode _ h48.board)
    (outSpan he (off:=24) (by decide) (by decide)).fit ((outSpan he (off:=24) (by decide) (by decide)).aligned rfl) (by rw [z44.other 14 (by decide),r40 14,z36.other 14 (by decide),r32 14,r28 14,z24.other 14 (by decide),g14];exact (BitVec.ofNat_add (a.out) 24).symm)
    (outSpan he (off:=24) (by decide) (by decide)).wr (x:=24) x44 (by decide)
  have k52 : Held e s52 := fun d hd ne => (r48 _).trans (k48 d hd ne)
  have b52 := b48.push wr48 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  obtain ⟨u56,s56,h56,p52,r52,wr52⟩ := storeOutput ha h52 (by decide) (by decide)
    0 14 32 (by generalize a.mode = pr; cases pr <;> decide) (decode52 a.mode _ h52.board)
    (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl) (by rw [r48 14,z44.other 14 (by decide),r40 14,z36.other 14 (by decide),r32 14,r28 14,z24.other 14 (by decide),g14];exact (BitVec.ofNat_add (a.out) 32).symm)
    (outSpan he (off:=32) (by decide) (by decide)).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k56 : Held e s56 := fun d hd ne => (r52 _).trans (k52 d hd ne)
  have b56 := b52.push wr52 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  exact ⟨_,
    _,
    h56,
    (((((((p24.join p28).join p32).join p36).join p40).join p44).join p48).join p52),
    initial he b56,
    k56,
    (by rw [r52 10, r48 10, z44.other 10 (by decide), r40 10, z36.other 10 (by decide), r32 10, r28 10, z24.other 10 (by decide), g10]),
    (by rw [r52 12, r48 12, z44.other 12 (by decide), r40 12, z36.other 12 (by decide), r32 12, r28 12, z24.other 12 (by decide), g12]),
    (by rw [r52 14, r48 14, z44.other 14 (by decide), r40 14, z36.other 14 (by decide), r32 14, r28 14, z24.other 14 (by decide), g14]),
    (by rw [r52 28, r48 28, z44.other 28 (by decide), r40 28, z36.other 28 (by decide), r32 28, r28 28, z24.other 28 (by decide), g28]),
    (by rw [r52 31, r48 31, z44.other 31 (by decide), r40 31, z36.other 31 (by decide), r32 31, r28 31, z24.other 31 (by decide), g31])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
