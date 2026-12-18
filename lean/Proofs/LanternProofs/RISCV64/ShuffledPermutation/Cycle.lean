import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Seed

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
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
  [quiet e 160,quiet e 164,
    rwEvent e 168 false (a.seed+0) 8,
    rwEvent e 172 false (a.seed+8) 8,
    rwEvent e 176 true (low e+0) 8,
    rwEvent e 180 true (low e+8) 8,
    rwEvent e 184 false (a.seed+16) 8,
    rwEvent e 188 false (a.seed+24) 8,
    rwEvent e 192 true (low e+16) 8,
    rwEvent e 196 true (low e+24) 8,quiet e 200]

theorem beginRounds (l : Layout m a n) (ha : admitted e m a) (h160 : Ready e a.preset 160 u s160)
    (h : Prepared e m a s160 n) (init : Init a s160.mem n) :
    ∃ v t, Round e m a v t 204 n 0 ∧ Segment e u s160 v t (seedEvents e a) ∧
      Table a t.mem (seedAt m a.seed) n 0 0 := by
  have he := l.entry
  have src := h.seed
  have orig160 : Outside e s160.mem s160.mem := fun _ _ => rfl
  have sv160 : Saved e s160.mem := h.saved
  obtain ⟨u164,s164,h164,w160,z160⟩ := writeReg h160 (by decide) (by decide) (addi 25 19 8) (by cases a.preset <;> decide) (decode160 a.preset _ h160.board)
    (lantern_store_size.retireAddi _ _ h160.agree h160.board 25 19 8) rfl 25 (by decide) (s160.reg 19 + (8#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)

  have orig164 : Outside e s160.mem s164.mem := z160.mem.symm ▸ orig160
  have sv164 : Saved e s164.mem := z160.mem.symm ▸ sv160
  have same164 : Same s164 s164 := fun _ _ => rfl
  obtain ⟨u168,s168,h168,w164,z164⟩ := writeReg h164 (by decide) (by decide) (addi 5 2 0) (by cases a.preset <;> decide) (decode164 a.preset _ h164.board)
    (lantern_store_size.retireAddi _ _ h164.agree h164.board 5 2 0) rfl 5 (by decide) (s164.reg 2) (by change cpuPut (cpuAdvance s164 4) 5 (s164.reg 2 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  have orig168 : Outside e s160.mem s168.mem := z164.mem.symm ▸ orig164
  have sv168 : Saved e s168.mem := z164.mem.symm ▸ sv164
  have same168 := same164.put z164 (by decide)
  have fit168 : Fits (a.seed+0) 8 := by have := he.seedFit;unfold Fits at *;omega
  have sub168 (q) (hq : Within (a.seed+0) 8 q) : Within a.seed 32 q := by unfold Within at *;omega
  have rd168 (q) (hq : Within (a.seed+0) 8 q) : Readable a q := .inr (.inl (sub168 q hq))
  obtain ⟨u172,s172,h172,w168,z168⟩ := load8 h168 (by decide) (by decide) (by decide)
    16 (by decide) 18 0 (by cases a.preset <;> decide) (decode168 a.preset _ h168.board) (a.seed+0) fit168
    (by have := he.seedAlign;omega) (fun q hq => readRam ha (rd168 q hq))
    (by rw [z164.other _ (by decide),z160.other _ (by decide),src];exact (BitVec.ofNat_add a.seed 0).symm)
  have orig172 : Outside e s160.mem s172.mem := z168.mem.symm ▸ orig168
  have sv172 : Saved e s172.mem := z168.mem.symm ▸ sv168
  have same172 := same168.put z168 (by decide)
  have fit172 : Fits (a.seed+8) 8 := by have := he.seedFit;unfold Fits at *;omega
  have sub172 (q) (hq : Within (a.seed+8) 8 q) : Within a.seed 32 q := by unfold Within at *;omega
  have rd172 (q) (hq : Within (a.seed+8) 8 q) : Readable a q := .inr (.inl (sub172 q hq))
  obtain ⟨u176,s176,h176,w172,z172⟩ := load8 h172 (by decide) (by decide) (by decide)
    17 (by decide) 18 8 (by cases a.preset <;> decide) (decode172 a.preset _ h172.board) (a.seed+8) fit172
    (by have := he.seedAlign;omega) (fun q hq => readRam ha (rd172 q hq))
    (by rw [z168.other _ (by decide),z164.other _ (by decide),z160.other _ (by decide),src];exact (BitVec.ofNat_add a.seed 8).symm)
  have orig176 : Outside e s160.mem s176.mem := z172.mem.symm ▸ orig172
  have sv176 : Saved e s176.mem := z172.mem.symm ▸ sv172
  have same176 := same172.put z172 (by decide)
  obtain ⟨u180,s180,h180,w176,r176,m176⟩ := saveSeed ha h176 (by decide) (by decide) (by decide)
    16 0 (by cases a.preset <;> decide) (decode176 a.preset _ h176.board) 0 (by decide) (by decide) (by
      rw [z172.other _ (by decide),z168.other _ (by decide),z164.value,h164.sp];exact (BitVec.ofNat_add (low e) 0).symm)
  have orig180 : Outside e s160.mem s180.mem := fun q ns =>
    (m176.frame q (fun z => ns (localByte ha (i := 0) (n := 8) (by decide) z))).trans (orig176 q ns)
  have sv180 : Saved e s180.mem := sv176.keep ha (by decide)
    (fun q z => m176.frame q (by unfold Within at *;omega))
  have same180 := same176.regs r176
  have val176 : u64At s180.mem (low e+0) = u64At m (a.seed+0) := by
    have eq : s176.reg 16 = addr (u64At m (a.seed+0)) := by
      rw [z172.other _ (by decide),z168.value]
      exact congrArg addr (orig168.seed l ha h.frame fit168 sub168)
    rw [u64At,m176.value,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  obtain ⟨u184,s184,h184,w180,r180,m180⟩ := saveSeed ha h180 (by decide) (by decide) (by decide)
    17 8 (by cases a.preset <;> decide) (decode180 a.preset _ h180.board) 8 (by decide) (by decide) (by
      rw [r176 _,z172.other _ (by decide),z168.other _ (by decide),z164.value,h164.sp];exact (BitVec.ofNat_add (low e) 8).symm)
  have orig184 : Outside e s160.mem s184.mem := fun q ns =>
    (m180.frame q (fun z => ns (localByte ha (i := 8) (n := 8) (by decide) z))).trans (orig180 q ns)
  have sv184 : Saved e s184.mem := sv180.keep ha (by decide)
    (fun q z => m180.frame q (by unfold Within at *;omega))
  have same184 := same180.regs r180
  have val180 : u64At s184.mem (low e+8) = u64At m (a.seed+8) := by
    have eq : s180.reg 17 = addr (u64At m (a.seed+8)) := by
      rw [r176 _,z172.value]
      exact congrArg addr (orig172.seed l ha h.frame fit172 sub172)
    rw [u64At,m180.value,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  have fit184 : Fits (a.seed+16) 8 := by have := he.seedFit;unfold Fits at *;omega
  have sub184 (q) (hq : Within (a.seed+16) 8 q) : Within a.seed 32 q := by unfold Within at *;omega
  have rd184 (q) (hq : Within (a.seed+16) 8 q) : Readable a q := .inr (.inl (sub184 q hq))
  obtain ⟨u188,s188,h188,w184,z184⟩ := load8 h184 (by decide) (by decide) (by decide)
    16 (by decide) 18 16 (by cases a.preset <;> decide) (decode184 a.preset _ h184.board) (a.seed+16) fit184
    (by have := he.seedAlign;omega) (fun q hq => readRam ha (rd184 q hq))
    (by rw [r180 _,r176 _,z172.other _ (by decide),z168.other _ (by decide),z164.other _ (by decide),z160.other _ (by decide),src];exact (BitVec.ofNat_add a.seed 16).symm)
  have orig188 : Outside e s160.mem s188.mem := z184.mem.symm ▸ orig184
  have sv188 : Saved e s188.mem := z184.mem.symm ▸ sv184
  have same188 := same184.put z184 (by decide)
  have fit188 : Fits (a.seed+24) 8 := by have := he.seedFit;unfold Fits at *;omega
  have sub188 (q) (hq : Within (a.seed+24) 8 q) : Within a.seed 32 q := by unfold Within at *;omega
  have rd188 (q) (hq : Within (a.seed+24) 8 q) : Readable a q := .inr (.inl (sub188 q hq))
  obtain ⟨u192,s192,h192,w188,z188⟩ := load8 h188 (by decide) (by decide) (by decide)
    17 (by decide) 18 24 (by cases a.preset <;> decide) (decode188 a.preset _ h188.board) (a.seed+24) fit188
    (by have := he.seedAlign;omega) (fun q hq => readRam ha (rd188 q hq))
    (by rw [z184.other _ (by decide),r180 _,r176 _,z172.other _ (by decide),z168.other _ (by decide),z164.other _ (by decide),z160.other _ (by decide),src];exact (BitVec.ofNat_add a.seed 24).symm)
  have orig192 : Outside e s160.mem s192.mem := z188.mem.symm ▸ orig188
  have sv192 : Saved e s192.mem := z188.mem.symm ▸ sv188
  have same192 := same188.put z188 (by decide)
  obtain ⟨u196,s196,h196,w192,r192,m192⟩ := saveSeed ha h192 (by decide) (by decide) (by decide)
    16 16 (by cases a.preset <;> decide) (decode192 a.preset _ h192.board) 16 (by decide) (by decide) (by
      rw [z188.other _ (by decide),z184.other _ (by decide),r180 _,r176 _,z172.other _ (by decide),z168.other _ (by decide),z164.value,h164.sp];exact (BitVec.ofNat_add (low e) 16).symm)
  have orig196 : Outside e s160.mem s196.mem := fun q ns =>
    (m192.frame q (fun z => ns (localByte ha (i := 16) (n := 8) (by decide) z))).trans (orig192 q ns)
  have sv196 : Saved e s196.mem := sv192.keep ha (by decide)
    (fun q z => m192.frame q (by unfold Within at *;omega))
  have same196 := same192.regs r192
  have val192 : u64At s196.mem (low e+16) = u64At m (a.seed+16) := by
    have eq : s192.reg 16 = addr (u64At m (a.seed+16)) := by
      rw [z188.other _ (by decide),z184.value]
      exact congrArg addr (orig184.seed l ha h.frame fit184 sub184)
    rw [u64At,m192.value,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  obtain ⟨u200,s200,h200,w196,r196,m196⟩ := saveSeed ha h196 (by decide) (by decide) (by decide)
    17 24 (by cases a.preset <;> decide) (decode196 a.preset _ h196.board) 24 (by decide) (by decide) (by
      rw [r192 _,z188.other _ (by decide),z184.other _ (by decide),r180 _,r176 _,z172.other _ (by decide),z168.other _ (by decide),z164.value,h164.sp];exact (BitVec.ofNat_add (low e) 24).symm)
  have orig200 : Outside e s160.mem s200.mem := fun q ns =>
    (m196.frame q (fun z => ns (localByte ha (i := 24) (n := 8) (by decide) z))).trans (orig196 q ns)
  have sv200 : Saved e s200.mem := sv196.keep ha (by decide)
    (fun q z => m196.frame q (by unfold Within at *;omega))
  have same200 := same196.regs r196
  have val196 : u64At s200.mem (low e+24) = u64At m (a.seed+24) := by
    have eq : s196.reg 17 = addr (u64At m (a.seed+24)) := by
      rw [r192 _,z188.value]
      exact congrArg addr (orig188.seed l ha h.frame fit188 sub188)
    rw [u64At,m196.value,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  obtain ⟨u204,s204,h204,w200,z200⟩ := writeReg h200 (by decide) (by decide) (addi 22 0 0) (by cases a.preset <;> decide) (decode200 a.preset _ h200.board)
    (lantern_store_size.retireAddi _ _ h200.agree h200.board 22 0 0) rfl 22 (by decide) (s200.reg 0) (by change cpuPut (cpuAdvance s200 4) 22 (s200.reg 0 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  have orig204 : Outside e s160.mem s204.mem := z200.mem.symm ▸ orig200
  have sv204 : Saved e s204.mem := z200.mem.symm ▸ sv200
  have keeps := orig204.keep ha
  have stay (d) (hd : Keep d) (ne : d ≠ 25 ∧ d ≠ 22) : s204.reg d = s160.reg d :=
    (z200.other d ne.2).trans ((same200 d hd).trans (z160.other _ ne.1))
  have fr : Frame e a m s204.mem := fun q nw ns => (orig204 q ns).trans (h.frame q nw ns)
  refine ⟨_,_,⟨h204,⟨⟨⟨sv204,fr,fun d hd => (stay d (.inl hd)
    (by rcases hd with rfl|rfl|rfl|rfl <;> decide)).trans (h.held d hd),keepHeaders l h.heads keeps⟩,
    (stay _ (by decide) (by decide)).trans h.count,(stay _ (by decide) (by decide)).trans h.seed,
    (stay _ (by decide) (by decide)).trans h.work,(stay _ (by decide) (by decide)).trans h.out,
    (stay _ (by decide) (by decide)).trans h.bc⟩,z200.value,?_,?_⟩⟩,((((((((((w160.join w164).join w168).join w172).join w176).join w180).join w184).join w188).join w192).join w196).join w200),
    (init.done _).keep l (fun q hq => keeps q (.inr hq))⟩
  · rw [z200.other _ (by decide),same200 _ (by decide),z160.value,h.work];exact (BitVec.ofNat_add _ 8).symm
  apply MerkleBranch.foldZero.mp
  simp only [MerkleBranch.fold,MerkleBranch.diffZero,MerkleBranch.chunkEq,true_and]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · refine Eq.trans (b := u64At s180.mem (low e+0)) ?_ val176
    apply wordEq (localFit ha (i := 0) (by decide))
    intro q hq
    rw [z200.mem,m196.frame q (by unfold Within at *;omega),m192.frame q (by unfold Within at *;omega),z188.mem,z184.mem,m180.frame q (by unfold Within at *;omega)]
  · refine Eq.trans (b := u64At s184.mem (low e+8)) ?_ val180
    apply wordEq (localFit ha (i := 8) (by decide))
    intro q hq
    rw [z200.mem,m196.frame q (by unfold Within at *;omega),m192.frame q (by unfold Within at *;omega),z188.mem,z184.mem]
  · refine Eq.trans (b := u64At s196.mem (low e+16)) ?_ val192
    apply wordEq (localFit ha (i := 16) (by decide))
    intro q hq
    rw [z200.mem,m196.frame q (by unfold Within at *;omega)]
  · refine Eq.trans (b := u64At s200.mem (low e+24)) ?_ val196
    apply wordEq (localFit ha (i := 24) (by decide))
    intro q hq
    rw [z200.mem]

end Lantern.Proofs.RISCV64.ShuffledPermutation
