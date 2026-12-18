import LanternProofs.UpgradeBid
import LanternProofs.RISCV64.UpgradeBid.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeBid

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeBid
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.UpgradeBid

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

def log1 (e : Env) (a : Args) := [
    rwEvent e 28 false (header a + 8) 8,
    rwEvent e 32 true (a.bid+1*8) 8,
    rwEvent e 36 false (header a + 16) 8,
    rwEvent e 40 true (a.bid+2*8) 8,
    rwEvent e 44 false (header a + 24) 8,
    rwEvent e 48 true (a.bid+3*8) 8,
    rwEvent e 52 false (header a + 32) 8,
    rwEvent e 56 true (a.bid+4*8) 8]

theorem run1 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 28 u s) (bank : Copied m a 1 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 60 v t ∧
      Segment e u s v t (log1 e a) ∧
      Copied m a 5 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s28 := s
  have h28 : Ready e a.preset 28 u s28 := h
  have k28 : Held e s28 := keep
  have b28 : Copied m a 1 s28.mem := bank
  have span28 : Input a (header a + 8) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u32,s32,h32,p28,z28⟩ := load8 h28 (by decide) (by decide)
    13 (by decide) 11 8 (by generalize a.preset = pr; cases pr <;> decide) (decode28 a.preset _ h28.board) (header a + 8) (span28.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span28.read q hq))
    (by rw [g11];exact (BitVec.ofNat_add _ (8)).symm)
  have x28 : s32.reg 13 = addr (u64At m (header a + 8)) :=
    z28.value.trans (congrArg addr (show readLE s28.mem (header a + 8) 8 = u64At m (header a + 8) from (fromPre he span28 b28)))
  have m28 := z28.mem
  have k32 := k28.put z28 (by unfold Guard;decide)
  have b32 : Copied m a 1 s32.mem := by rw [m28]; exact b28
  obtain ⟨u36,s36,h36,p32,r32,wr32⟩ := storeOutput ha h32 (by decide) (by decide)
    13 12 8 (by generalize a.preset = pr; cases pr <;> decide) (decode32 a.preset _ h32.board)
    (he.wordFits (d:=1*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z28.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (8)).symm)
    (output (a:=a) (j:=1) (by decide)) (x:=u64At m (header a + 8)) x28 (ComputeForkVersion.u64At_lt _ _)
  have k36 : Held e s36 := fun d hd ne => (r32 _).trans (k32 d hd ne)
  have b36 := record b32 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr32 (by rfl)
  have span36 : Input a (header a + 16) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u40,s40,h40,p36,z36⟩ := load8 h36 (by decide) (by decide)
    13 (by decide) 11 16 (by generalize a.preset = pr; cases pr <;> decide) (decode36 a.preset _ h36.board) (header a + 16) (span36.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span36.read q hq))
    (by rw [r32 11,z28.other 11 (by decide),g11];exact (BitVec.ofNat_add _ (16)).symm)
  have x36 : s40.reg 13 = addr (u64At m (header a + 16)) :=
    z36.value.trans (congrArg addr (show readLE s36.mem (header a + 16) 8 = u64At m (header a + 16) from (fromPre he span36 b36)))
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : Copied m a 2 s40.mem := by rw [m36]; exact b36
  obtain ⟨u44,s44,h44,p40,r40,wr40⟩ := storeOutput ha h40 (by decide) (by decide)
    13 12 16 (by generalize a.preset = pr; cases pr <;> decide) (decode40 a.preset _ h40.board)
    (he.wordFits (d:=2*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z36.other 12 (by decide),r32 12,z28.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (16)).symm)
    (output (a:=a) (j:=2) (by decide)) (x:=u64At m (header a + 16)) x36 (ComputeForkVersion.u64At_lt _ _)
  have k44 : Held e s44 := fun d hd ne => (r40 _).trans (k40 d hd ne)
  have b44 := record b40 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr40 (by rfl)
  have span44 : Input a (header a + 24) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u48,s48,h48,p44,z44⟩ := load8 h44 (by decide) (by decide)
    13 (by decide) 11 24 (by generalize a.preset = pr; cases pr <;> decide) (decode44 a.preset _ h44.board) (header a + 24) (span44.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span44.read q hq))
    (by rw [r40 11,z36.other 11 (by decide),r32 11,z28.other 11 (by decide),g11];exact (BitVec.ofNat_add _ (24)).symm)
  have x44 : s48.reg 13 = addr (u64At m (header a + 24)) :=
    z44.value.trans (congrArg addr (show readLE s44.mem (header a + 24) 8 = u64At m (header a + 24) from (fromPre he span44 b44)))
  have m44 := z44.mem
  have k48 := k44.put z44 (by unfold Guard;decide)
  have b48 : Copied m a 3 s48.mem := by rw [m44]; exact b44
  obtain ⟨u52,s52,h52,p48,r48,wr48⟩ := storeOutput ha h48 (by decide) (by decide)
    13 12 24 (by generalize a.preset = pr; cases pr <;> decide) (decode48 a.preset _ h48.board)
    (he.wordFits (d:=3*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z44.other 12 (by decide),r40 12,z36.other 12 (by decide),r32 12,z28.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (24)).symm)
    (output (a:=a) (j:=3) (by decide)) (x:=u64At m (header a + 24)) x44 (ComputeForkVersion.u64At_lt _ _)
  have k52 : Held e s52 := fun d hd ne => (r48 _).trans (k48 d hd ne)
  have b52 := record b48 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr48 (by rfl)
  have span52 : Input a (header a + 32) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨u56,s56,h56,p52,z52⟩ := load8 h52 (by decide) (by decide)
    13 (by decide) 11 32 (by generalize a.preset = pr; cases pr <;> decide) (decode52 a.preset _ h52.board) (header a + 32) (span52.fit he) (by have := he.preAligned;have := he.aligned;unfold header;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span52.read q hq))
    (by rw [r48 11,z44.other 11 (by decide),r40 11,z36.other 11 (by decide),r32 11,z28.other 11 (by decide),g11];exact (BitVec.ofNat_add _ (32)).symm)
  have x52 : s56.reg 13 = addr (u64At m (header a + 32)) :=
    z52.value.trans (congrArg addr (show readLE s52.mem (header a + 32) 8 = u64At m (header a + 32) from (fromPre he span52 b52)))
  have m52 := z52.mem
  have k56 := k52.put z52 (by unfold Guard;decide)
  have b56 : Copied m a 4 s56.mem := by rw [m52]; exact b52
  obtain ⟨u60,s60,h60,p56,r56,wr56⟩ := storeOutput ha h56 (by decide) (by decide)
    13 12 32 (by generalize a.preset = pr; cases pr <;> decide) (decode56 a.preset _ h56.board)
    (he.wordFits (d:=4*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z52.other 12 (by decide),r48 12,z44.other 12 (by decide),r40 12,z36.other 12 (by decide),r32 12,z28.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (32)).symm)
    (output (a:=a) (j:=4) (by decide)) (x:=u64At m (header a + 32)) x52 (ComputeForkVersion.u64At_lt _ _)
  have k60 : Held e s60 := fun d hd ne => (r56 _).trans (k56 d hd ne)
  have b60 := record b56 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr56 (by rfl)
  exact ⟨_,
    _,
    h60,
    (((((((p28.join p32).join p36).join p40).join p44).join p48).join p52).join p56),
    b60,
    k60,
    (by rw [r56 10, z52.other 10 (by decide), r48 10, z44.other 10 (by decide), r40 10, z36.other 10 (by decide), r32 10, z28.other 10 (by decide), g10]),
    (by rw [r56 12, z52.other 12 (by decide), r48 12, z44.other 12 (by decide), r40 12, z36.other 12 (by decide), r32 12, z28.other 12 (by decide), g12]),
    (by rw [r56 11, z52.other 11 (by decide), r48 11, z44.other 11 (by decide), r40 11, z36.other 11 (by decide), r32 11, z28.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid
