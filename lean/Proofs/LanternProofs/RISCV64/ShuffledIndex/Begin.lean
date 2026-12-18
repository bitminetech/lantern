import LanternProofs.RISCV64.ShuffledIndex.Seed

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 2200000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

def seedEvents (e : Env) (a : Args) :=
  [quiet e 76,
    rwEvent e 80 false (a.seed+0) 8,
    rwEvent e 84 false (a.seed+8) 8,
    rwEvent e 88 true (low e+0) 8,
    rwEvent e 92 true (low e+8) 8,
    rwEvent e 96 false (a.seed+16) 8,
    rwEvent e 100 false (a.seed+24) 8,
    rwEvent e 104 true (low e+16) 8,
    rwEvent e 108 true (low e+24) 8,quiet e 112]

theorem beginRounds (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 76 x)
    (src : s.reg 12 = addr a.seed) :
    ∃ v t, Round e m a v t 116 x 0 ∧ Segment e u s v t (seedEvents e a) := by
  let s76 := s
  have h76 : Ready e a.preset 76 u s76 := h.toReady
  have orig76 : Original e m s76.mem := h.original
  have sv76 : Saved e s76.mem := h.saved
  have same76 : Same s s76 := fun _ _ => rfl
  obtain ⟨u80,s80,h80,w76,z76⟩ := writeReg h76 (by decide) (by decide) (addi 5 2 0) (by cases a.preset <;> decide) (decode76 a.preset _ h76.board)
    (lantern_store_size.retireAddi _ _ h76.agree h76.board 5 2 0) rfl 5 (by decide) (s76.reg 2) (by change cpuPut (cpuAdvance s76 4) 5 (s76.reg 2 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have orig80 : Original e m s80.mem := z76.mem.symm ▸ orig76
  have sv80 : Saved e s80.mem := z76.mem.symm ▸ sv76
  have same80 := same76.put z76 (by decide)
  have fit80 : Fits (a.seed+0) 8 := by have := he.seedFit;unfold Fits at *;omega
  have rd80 (q) (hq : Within (a.seed+0) 8 q) : Readable a q := .inr (.inr (.inl (by unfold Within at *;omega)))
  obtain ⟨u84,s84,h84,w80,z80⟩ := load8 h80 (by decide) (by decide) (by decide)
    16 (by decide) 12 0 (by cases a.preset <;> decide) (decode80 a.preset _ h80.board) (a.seed+0) fit80
    (by have := he.seedAlign;omega) (fun q hq => readRam ha (rd80 q hq))
    (by rw [z76.other _ (by decide),src];exact (BitVec.ofNat_add a.seed 0).symm)
  have orig84 : Original e m s84.mem := z80.mem.symm ▸ orig80
  have sv84 : Saved e s84.mem := z80.mem.symm ▸ sv80
  have same84 := same80.put z80 (by decide)
  have fit84 : Fits (a.seed+8) 8 := by have := he.seedFit;unfold Fits at *;omega
  have rd84 (q) (hq : Within (a.seed+8) 8 q) : Readable a q := .inr (.inr (.inl (by unfold Within at *;omega)))
  obtain ⟨u88,s88,h88,w84,z84⟩ := load8 h84 (by decide) (by decide) (by decide)
    17 (by decide) 12 8 (by cases a.preset <;> decide) (decode84 a.preset _ h84.board) (a.seed+8) fit84
    (by have := he.seedAlign;omega) (fun q hq => readRam ha (rd84 q hq))
    (by rw [z80.other _ (by decide),z76.other _ (by decide),src];exact (BitVec.ofNat_add a.seed 8).symm)
  have orig88 : Original e m s88.mem := z84.mem.symm ▸ orig84
  have sv88 : Saved e s88.mem := z84.mem.symm ▸ sv84
  have same88 := same84.put z84 (by decide)
  obtain ⟨u92,s92,h92,w88,r88,m88⟩ := saveSeed ha h88 (by decide) (by decide) (by decide)
    16 0 (by cases a.preset <;> decide) (decode88 a.preset _ h88.board) 0 (by decide) (by decide) (by
      rw [z84.other _ (by decide),z80.other _ (by decide),z76.value,h76.sp];exact (BitVec.ofNat_add (low e) 0).symm)
  have orig92 : Original e m s92.mem := fun q ns =>
    (m88.frame q (fun z => ns (localByte ha (i := 0) (n := 8) (by decide) z))).trans (orig88 q ns)
  have sv92 : Saved e s92.mem := sv88.keep ha (by decide)
    (fun q z => m88.frame q (by unfold Within at *;omega))
  have same92 := same88.regs r88
  have val88 : u64At s92.mem (low e+0) = u64At m (a.seed+0) := by
    have eq : s88.reg 16 = addr (u64At m (a.seed+0)) := by
      rw [z84.other _ (by decide),z80.value]
      exact congrArg addr (orig80.input ha fit80 rd80)
    rw [u64At,m88.value,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  obtain ⟨u96,s96,h96,w92,r92,m92⟩ := saveSeed ha h92 (by decide) (by decide) (by decide)
    17 8 (by cases a.preset <;> decide) (decode92 a.preset _ h92.board) 8 (by decide) (by decide) (by
      rw [r88 _,z84.other _ (by decide),z80.other _ (by decide),z76.value,h76.sp];exact (BitVec.ofNat_add (low e) 8).symm)
  have orig96 : Original e m s96.mem := fun q ns =>
    (m92.frame q (fun z => ns (localByte ha (i := 8) (n := 8) (by decide) z))).trans (orig92 q ns)
  have sv96 : Saved e s96.mem := sv92.keep ha (by decide)
    (fun q z => m92.frame q (by unfold Within at *;omega))
  have same96 := same92.regs r92
  have val92 : u64At s96.mem (low e+8) = u64At m (a.seed+8) := by
    have eq : s92.reg 17 = addr (u64At m (a.seed+8)) := by
      rw [r88 _,z84.value]
      exact congrArg addr (orig84.input ha fit84 rd84)
    rw [u64At,m92.value,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  have fit96 : Fits (a.seed+16) 8 := by have := he.seedFit;unfold Fits at *;omega
  have rd96 (q) (hq : Within (a.seed+16) 8 q) : Readable a q := .inr (.inr (.inl (by unfold Within at *;omega)))
  obtain ⟨u100,s100,h100,w96,z96⟩ := load8 h96 (by decide) (by decide) (by decide)
    16 (by decide) 12 16 (by cases a.preset <;> decide) (decode96 a.preset _ h96.board) (a.seed+16) fit96
    (by have := he.seedAlign;omega) (fun q hq => readRam ha (rd96 q hq))
    (by rw [r92 _,r88 _,z84.other _ (by decide),z80.other _ (by decide),z76.other _ (by decide),src];exact (BitVec.ofNat_add a.seed 16).symm)
  have orig100 : Original e m s100.mem := z96.mem.symm ▸ orig96
  have sv100 : Saved e s100.mem := z96.mem.symm ▸ sv96
  have same100 := same96.put z96 (by decide)
  have fit100 : Fits (a.seed+24) 8 := by have := he.seedFit;unfold Fits at *;omega
  have rd100 (q) (hq : Within (a.seed+24) 8 q) : Readable a q := .inr (.inr (.inl (by unfold Within at *;omega)))
  obtain ⟨u104,s104,h104,w100,z100⟩ := load8 h100 (by decide) (by decide) (by decide)
    17 (by decide) 12 24 (by cases a.preset <;> decide) (decode100 a.preset _ h100.board) (a.seed+24) fit100
    (by have := he.seedAlign;omega) (fun q hq => readRam ha (rd100 q hq))
    (by rw [z96.other _ (by decide),r92 _,r88 _,z84.other _ (by decide),z80.other _ (by decide),z76.other _ (by decide),src];exact (BitVec.ofNat_add a.seed 24).symm)
  have orig104 : Original e m s104.mem := z100.mem.symm ▸ orig100
  have sv104 : Saved e s104.mem := z100.mem.symm ▸ sv100
  have same104 := same100.put z100 (by decide)
  obtain ⟨u108,s108,h108,w104,r104,m104⟩ := saveSeed ha h104 (by decide) (by decide) (by decide)
    16 16 (by cases a.preset <;> decide) (decode104 a.preset _ h104.board) 16 (by decide) (by decide) (by
      rw [z100.other _ (by decide),z96.other _ (by decide),r92 _,r88 _,z84.other _ (by decide),z80.other _ (by decide),z76.value,h76.sp];exact (BitVec.ofNat_add (low e) 16).symm)
  have orig108 : Original e m s108.mem := fun q ns =>
    (m104.frame q (fun z => ns (localByte ha (i := 16) (n := 8) (by decide) z))).trans (orig104 q ns)
  have sv108 : Saved e s108.mem := sv104.keep ha (by decide)
    (fun q z => m104.frame q (by unfold Within at *;omega))
  have same108 := same104.regs r104
  have val104 : u64At s108.mem (low e+16) = u64At m (a.seed+16) := by
    have eq : s104.reg 16 = addr (u64At m (a.seed+16)) := by
      rw [z100.other _ (by decide),z96.value]
      exact congrArg addr (orig96.input ha fit96 rd96)
    rw [u64At,m104.value,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  obtain ⟨u112,s112,h112,w108,r108,m108⟩ := saveSeed ha h108 (by decide) (by decide) (by decide)
    17 24 (by cases a.preset <;> decide) (decode108 a.preset _ h108.board) 24 (by decide) (by decide) (by
      rw [r104 _,z100.other _ (by decide),z96.other _ (by decide),r92 _,r88 _,z84.other _ (by decide),z80.other _ (by decide),z76.value,h76.sp];exact (BitVec.ofNat_add (low e) 24).symm)
  have orig112 : Original e m s112.mem := fun q ns =>
    (m108.frame q (fun z => ns (localByte ha (i := 24) (n := 8) (by decide) z))).trans (orig108 q ns)
  have sv112 : Saved e s112.mem := sv108.keep ha (by decide)
    (fun q z => m108.frame q (by unfold Within at *;omega))
  have same112 := same108.regs r108
  have val108 : u64At s112.mem (low e+24) = u64At m (a.seed+24) := by
    have eq : s108.reg 17 = addr (u64At m (a.seed+24)) := by
      rw [r104 _,z100.value]
      exact congrArg addr (orig100.input ha fit100 rd100)
    rw [u64At,m108.value,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  obtain ⟨u116,s116,h116,w112,z112⟩ := writeReg h112 (by decide) (by decide) (addi 19 0 0) (by cases a.preset <;> decide) (decode112 a.preset _ h112.board)
    (lantern_store_size.retireAddi _ _ h112.agree h112.board 19 0 0) rfl 19 (by decide) (s112.reg 0) (by change cpuPut (cpuAdvance s112 4) 19 (s112.reg 0 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
  have orig116 : Original e m s116.mem := z112.mem.symm ▸ orig112
  have sv116 : Saved e s116.mem := z112.mem.symm ▸ sv112
  have keep (d) (hd : Guard d ∨ d = 9 ∨ d = 18 ∨ d = 21) : s116.reg d = s.reg d := by
    have ne : d ≠ 19 := by rcases hd with (rfl|rfl|rfl|rfl)|rfl|rfl|rfl <;> decide
    exact (z112.other d ne).trans (same112.base d (by rcases hd with h0|h0|h0|h0 <;> first | exact .inl h0 | exact .inr (.inl h0) | exact .inr (.inr (.inl h0)) | exact .inr (.inr (.inr (.inl h0))) ))
  refine ⟨_,_,⟨⟨h116,sv116,orig116,fun d hd => (keep _ (.inl hd)).trans (h.held d hd),
    (keep _ (by decide)).trans h.idx,(keep _ (by decide)).trans h.count,
    (keep _ (by decide)).trans h.out⟩,z112.value,?_⟩,(((((((((w76.join w80).join w84).join w88).join w92).join w96).join w100).join w104).join w108).join w112)⟩
  apply MerkleBranch.foldZero.mp
  simp only [MerkleBranch.fold,MerkleBranch.diffZero,MerkleBranch.chunkEq,true_and]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · refine Eq.trans (b := u64At s92.mem (low e+0)) ?_ val88
    apply wordEq (localFit ha (i := 0) (by decide))
    intro q hq
    rw [z112.mem,m108.frame q (by unfold Within at *;omega),m104.frame q (by unfold Within at *;omega),z100.mem,z96.mem,m92.frame q (by unfold Within at *;omega)]
  · refine Eq.trans (b := u64At s96.mem (low e+8)) ?_ val92
    apply wordEq (localFit ha (i := 8) (by decide))
    intro q hq
    rw [z112.mem,m108.frame q (by unfold Within at *;omega),m104.frame q (by unfold Within at *;omega),z100.mem,z96.mem]
  · refine Eq.trans (b := u64At s108.mem (low e+16)) ?_ val104
    apply wordEq (localFit ha (i := 16) (by decide))
    intro q hq
    rw [z112.mem,m108.frame q (by unfold Within at *;omega)]
  · refine Eq.trans (b := u64At s112.mem (low e+24)) ?_ val108
    apply wordEq (localFit ha (i := 24) (by decide))
    intro q hq
    rw [z112.mem]

end Lantern.Proofs.RISCV64.ShuffledIndex
