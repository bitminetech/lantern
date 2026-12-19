import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def startLog (e : Env) (a : Args) : List Event := [
    rwEvent e 56 false (field a+0) 8,
    quiet e 60,
    quiet e 64,
    rwEvent e 68 true (a.out+0) 8,
    rwEvent e 72 true (a.out+8) 8,
    quiet e 76,
    rwEvent e 80 true (a.out+16) 8,
    quiet e 84,
    rwEvent e 88 true (a.out+24) 8,
    rwEvent e 92 true (a.out+32) 8,
    quiet e 96,
    quiet e 100]


theorem runStart (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 56 u s) (orig : Bank m a (0) s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.first))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (field a))
    (g12 : s.reg 12 = addr (count a)) :
    ∃ v t, Ready e a.preset 104 v t ∧
      Segment e u s v t (startLog e a) ∧
      Bank m a (5) t.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a 0) ∧
      t.reg 11 = addr (a.first) ∧
      t.reg 12 = addr (count a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (2^40) := by
  let s56 := s
  have h56 : Ready e a.preset 56 u s56 := h
  have k56 : Held e s56 := keep
  have b56 : Bank m a (0) s56.mem := orig
  obtain ⟨u60,s60,h60,p56,z56⟩ := load8 h56 (by decide) (by decide)
    14 (by decide) 15 0 (by generalize a.preset = pr; cases pr <;> decide) (decode56 a.preset _ h56.board) (field a+0) (fieldSpan he 0 (.inl rfl)).fit (fieldSpan he 0 (.inl rfl)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he 0 (.inl rfl)).rd q hq))
    (by rw [g15];exact BitVec.add_zero _)
  have x56 : s60.reg 14 = addr (a.offset) :=
    z56.value.trans (congrArg addr (show readLE s56.mem (field a+0) 8 = a.offset from (b56.read he (fieldSpan he 0 (.inl rfl))).trans he.start))
  have m56 := z56.mem
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : Bank m a (0) s60.mem := by rw [m56];exact b56
  obtain ⟨u64,s64,h64,p60,z60⟩ := writeReg h60 (by decide) (by decide) (alu 10 10 14 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode60 a.preset _ h60.board) (lantern_store_size.retireAdd _ _ h60.agree h60.board 10 10 14) rfl 10 (by decide)
    (s60.reg 10 + s60.reg 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have x60 : s64.reg 10 = addr (source a 0) := by rw [z60.value,z56.other 10 (by decide),g10,x56];exact (BitVec.ofNat_add (a.state) (a.offset)).symm
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : Bank m a (0) s64.mem := by rw [m60];exact b60
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by decide) (by decide) (alu 14 11 12 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode64 a.preset _ h64.board) (lantern_store_size.retireAdd _ _ h64.agree h64.board 14 11 12) rfl 14 (by decide)
    (s64.reg 11 + s64.reg 12) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have x64 : s68.reg 14 = addr (a.first+count a) := by rw [z64.value,z60.other 11 (by decide),z56.other 11 (by decide),g11,z60.other 12 (by decide),z56.other 12 (by decide),g12];exact (BitVec.ofNat_add (a.first) (count a)).symm
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : Bank m a (0) s68.mem := by rw [m64];exact b64
  obtain ⟨u72,s72,h72,p68,r68,wr68⟩ := storeOutput ha h68 (by decide) (by decide)
    14 13 0 (by generalize a.preset = pr; cases pr <;> decide) (decode68 a.preset _ h68.board)
    (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).aligned (by rw [z64.other 13 (by decide),z60.other 13 (by decide),z56.other 13 (by decide),g13];exact BitVec.add_zero _)
    (outSpan he (off:=0) (by decide) (by decide)).wr (x:=a.first+count a) x64 (headerLt b68.ok 0)
  have k72 : Held e s72 := fun d hd ne => (r68 _).trans (k68 d hd ne)
  have b72 := b68.head he (by decide) wr68
  obtain ⟨u76,s76,h76,p72,r72,wr72⟩ := storeOutput ha h72 (by decide) (by decide)
    12 13 8 (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board)
    (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).aligned (by rw [r68 13,z64.other 13 (by decide),z60.other 13 (by decide),z56.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.out) 8).symm)
    (outSpan he (off:=8) (by decide) (by decide)).wr (x:=count a) (by rw [r68 12, z64.other 12 (by decide), z60.other 12 (by decide), z56.other 12 (by decide), g12]) (headerLt b72.ok 1)
  have k76 : Held e s76 := fun d hd ne => (r72 _).trans (k72 d hd ne)
  have b76 := b72.head he (by decide) wr72
  obtain ⟨u80,s80,h80,p76,z76⟩ := writeReg h76 (by decide) (by decide) (addi 14 0 (if a.preset = .mainnet then 792 else 216))
    (by generalize a.preset = pr; cases pr <;> decide) (decode76 a.preset _ h76.board) (lantern_store_size.retireAddi _ _ h76.agree h76.board 14 0 (if a.preset = .mainnet then 792 else 216)) rfl 14 (by decide)
    (s76.reg 0 + ((if a.preset = .mainnet then 792 else 216) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have x76 : s80.reg 14 = addr (listBytes a.preset) := by rw [z76.value,show s76.reg 0 = 0 from rfl];unfold listBytes maxCount;cases a.preset <;> rfl
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : Bank m a (2) s80.mem := by rw [m76];exact b76
  obtain ⟨u84,s84,h84,p80,r80,wr80⟩ := storeOutput ha h80 (by decide) (by decide)
    14 13 16 (by generalize a.preset = pr; cases pr <;> decide) (decode80 a.preset _ h80.board)
    (outSpan he (off:=16) (by decide) (by decide)).fit (outSpan he (off:=16) (by decide) (by decide)).aligned (by rw [z76.other 13 (by decide),r72 13,r68 13,z64.other 13 (by decide),z60.other 13 (by decide),z56.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.out) 16).symm)
    (outSpan he (off:=16) (by decide) (by decide)).wr (x:=listBytes a.preset) x76 (headerLt b80.ok 2)
  have k84 : Held e s84 := fun d hd ne => (r80 _).trans (k80 d hd ne)
  have b84 := b80.head he (by decide) wr80
  obtain ⟨u88,s88,h88,p84,z84⟩ := writeReg h84 (by decide) (by decide) (addi 14 0 24)
    (by generalize a.preset = pr; cases pr <;> decide) (decode84 a.preset _ h84.board) (lantern_store_size.retireAddi _ _ h84.agree h84.board 14 0 24) rfl 14 (by decide)
    (s84.reg 0 + (24 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have x84 : s88.reg 14 = addr (24) := by rw [z84.value,show s84.reg 0 = 0 from rfl];rfl
  have m84 := z84.mem
  have k88 := k84.put z84 (by unfold Guard;decide)
  have b88 : Bank m a (3) s88.mem := by rw [m84];exact b84
  obtain ⟨u92,s92,h92,p88,r88,wr88⟩ := storeOutput ha h88 (by decide) (by decide)
    14 13 24 (by generalize a.preset = pr; cases pr <;> decide) (decode88 a.preset _ h88.board)
    (outSpan he (off:=24) (by decide) (by decide)).fit (outSpan he (off:=24) (by decide) (by decide)).aligned (by rw [z84.other 13 (by decide),r80 13,z76.other 13 (by decide),r72 13,r68 13,z64.other 13 (by decide),z60.other 13 (by decide),z56.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.out) 24).symm)
    (outSpan he (off:=24) (by decide) (by decide)).wr (x:=24) x84 (headerLt b88.ok 3)
  have k92 : Held e s92 := fun d hd ne => (r88 _).trans (k88 d hd ne)
  have b92 := b88.head he (by decide) wr88
  obtain ⟨u96,s96,h96,p92,r92,wr92⟩ := storeOutput ha h92 (by decide) (by decide)
    12 13 32 (by generalize a.preset = pr; cases pr <;> decide) (decode92 a.preset _ h92.board)
    (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).aligned (by rw [r88 13,z84.other 13 (by decide),r80 13,z76.other 13 (by decide),r72 13,r68 13,z64.other 13 (by decide),z60.other 13 (by decide),z56.other 13 (by decide),g13];exact (BitVec.ofNat_add (a.out) 32).symm)
    (outSpan he (off:=32) (by decide) (by decide)).wr (x:=count a) (by rw [r88 12, z84.other 12 (by decide), r80 12, z76.other 12 (by decide), r72 12, r68 12, z64.other 12 (by decide), z60.other 12 (by decide), z56.other 12 (by decide), g12]) (headerLt b92.ok 4)
  have k96 : Held e s96 := fun d hd ne => (r92 _).trans (k92 d hd ne)
  have b96 := b92.head he (by decide) wr92
  obtain ⟨u100,s100,h100,p96,z96⟩ := writeReg h96 (by decide) (by decide) (addi 15 0 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode96 a.preset _ h96.board) (lantern_store_size.retireAddi _ _ h96.agree h96.board 15 0 1) rfl 15 (by decide)
    (s96.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  have x96 : s100.reg 15 = addr (1) := by rw [z96.value,show s96.reg 0 = 0 from rfl];rfl
  have m96 := z96.mem
  have k100 := k96.put z96 (by unfold Guard;decide)
  have b100 : Bank m a (5) s100.mem := by rw [m96];exact b96
  obtain ⟨u104,s104,h104,p100,z100⟩ := writeReg h100 (by decide) (by decide) (shift 15 15 40 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode100 a.preset _ h100.board) (lantern_store_size.retireSll _ _ h100.agree h100.board 15 15 40) rfl 15 (by decide)
    (s100.reg 15 <<< (40:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  have x100 : s104.reg 15 = addr (2^40) := by rw [z100.value,x96];rfl
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : Bank m a (5) s104.mem := by rw [m100];exact b100
  exact ⟨_,
    _,
    h104,
    (((((((((((p56.join p60).join p64).join p68).join p72).join p76).join p80).join p84).join p88).join p92).join p96).join p100),
    b104,
    k104,
    (by rw [z100.other 10 (by decide), z96.other 10 (by decide), r92 10, r88 10, z84.other 10 (by decide), r80 10, z76.other 10 (by decide), r72 10, r68 10, z64.other 10 (by decide), x60]),
    (by rw [z100.other 11 (by decide), z96.other 11 (by decide), r92 11, r88 11, z84.other 11 (by decide), r80 11, z76.other 11 (by decide), r72 11, r68 11, z64.other 11 (by decide), z60.other 11 (by decide), z56.other 11 (by decide), g11]),
    (by rw [z100.other 12 (by decide), z96.other 12 (by decide), r92 12, r88 12, z84.other 12 (by decide), r80 12, z76.other 12 (by decide), r72 12, r68 12, z64.other 12 (by decide), z60.other 12 (by decide), z56.other 12 (by decide), g12]),
    (by rw [z100.other 13 (by decide), z96.other 13 (by decide), r92 13, r88 13, z84.other 13 (by decide), r80 13, z76.other 13 (by decide), r72 13, r68 13, z64.other 13 (by decide), z60.other 13 (by decide), z56.other 13 (by decide), g13]),
    x100⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
