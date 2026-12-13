import LanternProofs.RISCV64.lantern_merkle_add.DigestCopy
import LanternProofs.RISCV64.lantern_merkle_add.Carry

/-! Compose the actual even iteration with the linked SHA wrapper. -/
noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_merkle_add

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd

abbrev localSP (e : Env) : Addr := e.cpu.reg 2#5 - 208#64

def evenEvents (e : Env) (a : Args) (lvl : Nat) (hash : List Event) : List Event :=
  (loopHeaderEvents (caller e) (e.cpu.reg 2#5) ++
    [⟨caller e + 0x58#64, localSP e, [], none⟩, ⟨caller e + 0x5c#64, localSP e, [], none⟩,
      ⟨caller e + 0x5e#64, localSP e, [], none⟩, ⟨caller e + 0x60#64, localSP e, [], none⟩] ++
    copy32Events (caller e) (localSP e) (addr (a.tree + 8 + 32 * lvl)) (localSP e) 0x62) ++
  setupEvents e (localSP e) ++ hash ++ digestEvents e (localSP e) ++ carryEvents e (localSP e) lvl

def HashExecution (e : Env) (evs : List Event) : Prop :=
  ∃ (ms : SailMachine) (s : CPU) (f : Final),
    s.reg 2#5 = localSP e ∧
    (shortArgs (s.reg 2#5)).byteCount s.mem = 64 ∧
    Lantern.Reference.Sha256Short.entry s.mem (shortArgs (s.reg 2#5)) ∧
    Lantern.RISCV64.lantern_sha256_short.machine.admissible (shortEnv e ms s) s.mem (shortArgs (s.reg 2#5)) ∧
    Lantern.RISCV64.lantern_sha256_short.SailWalk e.textBytes e.base (SHA e) ms s f.sail f.cpu evs ∧
    Lantern.Reference.Sha256Short.spec.Guarantees .riscv64 Lantern.RISCV64.lantern_sha256_short.stepBound
      (stack (shortEnv e ms s)) s.mem (shortArgs (s.reg 2#5)) (project (shortEnv e ms s) f.cpu evs)

theorem u64Frame {m₁ m₂ : Memory} {b n : Nat}
    (fits : b + 8 ≤ 2 ^ 64)
    (frame : ∀ p, Within b 8 p → m₂ p = m₁ p) (hold : HoldsU64 m₁ b n) :
    HoldsU64 m₂ b n := by
  refine ⟨hold.1, ?_⟩
  rw [u64At_congr (m2 := m₁) (a := b) fun j hj => frame _ (by
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)]
  exact hold.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1250000 in
theorem runEven {e : Env} {m a lvl size node ms s}
    (hr : RunEnv e m a) (board : ScalarBoard ms) (agree : StateAgrees ramWindowPred ms s)
    (loop : LoopState e m a lvl size node s)
    (level : lvl < MERKLE_DEPTH) (even : size % 2 = 0) (sz : size < 2 ^ 64) :
    ∃ next u hash, ScalarBoard next ∧ StateAgrees ramWindowPred next u ∧
      LoopState e m a (lvl + 1) (size / 2)
        (EthLib.Consensus.DepositMerkleTree.hashPair (rootAt m (a.tree + 8 + 32 * lvl)) node) u
        (if lvl + 1 < MERKLE_DEPTH then 0x50 else 0xf4) ∧
      HashExecution e hash ∧
      (∀ mf sf tail, SailWalk e.textBytes (SHA e) e.base next u mf sf tail →
        SailWalk e.textBytes (SHA e) e.base ms s mf sf (evenEvents e a lvl hash ++ tail)) := by
  obtain ⟨m1, s1, b1, a1, pc1, sp1, tree1, size1, lvl1, gp1, tp1, s01, s111, load1, left1, mem1, walk1⟩ :=
    stepEvenCopy hr board agree loop level even sz
  obtain ⟨m2, s2, b2, a2, pc2, ra2, sp2old, arg0, arg1, arg2, mem2old, keep2, walk2⟩ :=
    setupCall hr m1 s1 b1 a1 load1 pc1
  have sp2 : s2.reg 2#5 = localSP e := sp2old.trans sp1
  have mem2 p (hp : ¬Within (localSP e).toNat 32 p) : s2.mem p = s.mem p := by rw [mem2old, mem1 _ hp]
  obtain ⟨baseLo, baseHi⟩ := runEnv_stackRAM hr
  have localNat : (localSP e).toNat = (e.cpu.reg 2#5).toNat - 208 := by
    change (e.cpu.reg 2#5 - 208#64).toNat = _
    simpa using stack_sub_add_toNat (e.cpu.reg 2#5) 208 0 (by omega) (by decide)
  have localNat' : (e.cpu.reg 2#5 - 208#64).toNat = (e.cpu.reg 2#5).toNat - 208 := localNat
  have frame2 (off len : Nat) (endIn : off + len ≤ 208) :
      ∀ p, Within ((localSP e).toNat + off) len p → stack e p :=
    within_sp1_stack hr endIn
  have leftStack p (hp : Within (localSP e).toNat 32 p) : stack e p :=
    frame2 0 32 (by decide) p (by simpa using hp)
  have load2 : Lantern.RISCV64.lantern_sha256_short.CodeLoaded e.base e.textBytes s2.mem := by
    apply codeLoaded_of_image_frame hr
    intro p hp
    have noStack : ¬stack e p := fun h => (hr.hadm.stackApart p h).1 hp
    have noTree : ¬Within a.tree TREE_BYTES p := fun h => hr.hadm.dataApart p h hp
    exact (mem2 p (mt (leftStack p) noStack)).trans
      ((loop.outside p noTree noStack).trans (hr.hadm.memory p).symm)
  have left2 : HoldsRoot s2.mem (s2.reg 2#5).toNat (rootAt m (a.tree + 8 + 32 * lvl)) := by
    rw [mem2old, sp2]; exact left1
  have right2 : HoldsRoot s2.mem ((s2.reg 2#5).toNat + 32) node := by
    rw [sp2]
    apply holdsRoot_congr (m₁ := s.mem) _ loop.holdsNode
    intro j hj
    exact (mem2 _ (by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have len2 : HoldsU64 s2.mem ((s2.reg 2#5).toNat + 96) 64 := by
    rw [sp2]
    apply u64Frame (m₁ := s.mem) (by omega) _ loop.holdsLen
    intro p hp
    exact mem2 p (by unfold Within at *; omega)
  have in0 : s2.reg 10#5 = s2.reg 2#5 := arg0.trans sp2old.symm
  have in1 : s2.reg 11#5 = s2.reg 2#5 + 96#64 := by rw [sp2old]; exact arg1
  have in2 : s2.reg 12#5 = s2.reg 2#5 + 64#64 := by rw [sp2old]; exact arg2
  obtain ⟨ens, adm⟩ := shortAdmission hr m2 s2 b2 a2 load2 pc2 sp2 ra2 in0 in1 in2 len2
  obtain ⟨f, hash, shaWalk, b3, a3, ret, hold3, mem3, guar⟩ := runHash m2 s2 _ _ left2 right2 len2 ens adm
  have pc3 : f.cpu.pc = caller e + 0x90#64 := ret.1.trans ra2
  have reg3 (r : Nat) (rmem : r ∈ lp64dPreservedRegs)
      (h1 : BitVec.ofNat 5 r ≠ 1#5) (h10 : BitVec.ofNat 5 r ≠ 10#5)
      (h11 : BitVec.ofNat 5 r ≠ 11#5) (h12 : BitVec.ofNat 5 r ≠ 12#5) :
      f.cpu.reg (BitVec.ofNat 5 r) = s1.reg (BitVec.ofNat 5 r) :=
    (ret.2 r rmem).trans (keep2 _ h1 h10 h11 h12)
  have sp3 : f.cpu.reg 2#5 = localSP e := (reg3 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sp1
  have shaStack p (hp : stack (shortEnv e m2 s2) p) : stack e p := by
    change (s2.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (s2.reg 2#5).toNat at hp
    unfold stack; rw [hr.hadm.stackBound]
    change (e.cpu.reg 2#5).toNat - 832 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat
    rw [sp2] at hp; omega
  have hold3' : HoldsRoot f.cpu.mem ((f.cpu.reg 2#5).toNat + 64)
      (EthLib.Consensus.DepositMerkleTree.hashPair (rootAt m (a.tree + 8 + 32 * lvl)) node) := by
    rw [sp3, ← sp2]; exact hold3
  have load3 : CallerLoaded (caller e) e.base f.cpu.mem := by
    apply preserveCaller hr.callerPlaced (mem2old ▸ load1)
    intro p hp
    have noStack : ¬stack e p := fun h => (hr.hadm.stackApart p h).1 (hr.callerImage hp)
    exact mem3 p (by rw [sp2]; exact mt (frame2 64 32 (by decide) p) noStack) (mt (shaStack p) noStack)
  obtain ⟨m4, s4, b4, a4, pc4, load4, digest, mem4, reg4, walk4⟩ :=
    copyDigest hr f.sail f.cpu b3 a3 load3 pc3 sp3 _ hold3'
  have size4 : s4.reg 18#5 = BitVec.ofNat 64 size := by
    rw [reg4 18#5 (by decide) (by decide) (by decide) (by decide)]
    exact (reg3 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans size1
  have lvl4 : s4.reg 19#5 = BitVec.ofNat 64 lvl := by
    rw [reg4 19#5 (by decide) (by decide) (by decide) (by decide)]
    exact (reg3 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans lvl1
  obtain ⟨next, u, bu, au, pcu, sizeu, lvlu, regu, memu, walku⟩ :=
    runCarry hr m4 s4 b4 a4 load4 pc4 size lvl sz level size4 lvl4
  have regOld (r : Nat) (pres : r ∈ lp64dPreservedRegs)
      (h : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 27) :
      u.reg (BitVec.ofNat 5 r) = s1.reg (BitVec.ofNat 5 r) := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [regu _ (by decide) (by decide) (by decide), reg4 _ (by decide) (by decide) (by decide) (by decide),
        reg3 _ pres (by decide) (by decide) (by decide) (by decide)]
  have spu : u.reg 2#5 = localSP e := (regOld 2 (by decide) (by simp)).trans sp1
  have untouched p (lo : ¬Within (localSP e).toNat 32 p)
      (right : ¬Within ((localSP e).toNat + 32) 32 p)
      (dig : ¬Within ((localSP e).toNat + 64) 32 p)
      (below : (localSP e).toNat ≤ p.toNat ∨ ¬stack e p) : u.mem p = s.mem p := by
    have hs : ¬ stack (shortEnv e m2 s2) p := by
      intro h
      rcases below with hlow | hnon
      · change _ ∧ p.toNat < (s2.reg 2#5).toNat at h; rw [sp2] at h; omega
      · exact hnon (shaStack p h)
    rw [memu, mem4 p (by rwa [sp3]), mem3 p (by rwa [sp2]) hs, mem2 p lo]
  have below p (h : ¬stack e p) : u.mem p = s.mem p :=
    untouched p (mt (leftStack p) h) (mt (frame2 32 32 (by decide) p) h)
      (mt (frame2 64 32 (by decide) p) h) (Or.inr h)
  have save (off : Nat) (hlo : 112 ≤ off) (hhi : off ≤ 192) :
      read64Mem u.mem (u.reg 2#5 + BitVec.ofNat 64 off) =
        read64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 off) := by
    rw [spu, loop.sp]
    apply congrArg_read64Mem
    intro j hj
    have ad : localSP e + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
        addr ((localSP e).toNat + off + j) := by
      unfold addr; rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ad]
    apply untouched
    all_goals
      try unfold Within
      unfold addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      first | exact Or.inl (by omega) | omega
  have treeNoStack p (h : Within a.tree TREE_BYTES p) : ¬ stack e p :=
    fun hs => (hr.hadm.stackApart p hs).2.2 h
  have countU : HoldsU64 u.mem a.tree (expectedSize m a.tree) := by
    apply u64Frame (m₁ := s.mem) (by have h := hr.hentry.2.1; unfold Fits TREE_BYTES MERKLE_DEPTH at h; omega) _ loop.holdsSize
    intro p hp
    exact below p (treeNoStack p (by unfold Within at *; change a.tree ≤ p.toNat ∧ p.toNat < a.tree + 1288; omega))
  have branchU (i : Fin MERKLE_DEPTH) :
      HoldsRoot u.mem (a.tree + 8 + 32 * i.val) (readBranch m a.tree)[i] := by
    apply holdsRoot_congr (m₁ := s.mem) _ (loop.holdsBranch i)
    intro j hj
    apply Eq.symm; apply below; apply treeNoStack
    have fits := hr.hentry.2.1
    have il := i.isLt
    change i.val < 40 at il
    unfold Fits TREE_BYTES MERKLE_DEPTH at fits
    unfold TREE_BYTES MERKLE_DEPTH
    unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨next, u, hash, bu, au, ?_, ⟨m2, s2, f, sp2, len2.2, ens, adm, shaWalk, guar⟩, ?_⟩
  · refine ⟨pcu, spu, (regOld 9 (by decide) (by simp)).trans tree1, sizeu, lvlu,
      (regOld 3 (by decide) (by simp)).trans gp1, (regOld 4 (by decide) (by simp)).trans tp1,
      (regOld 8 (by decide) (by simp)).trans s01, (regOld 27 (by decide) (by simp)).trans s111,
      memu ▸ load4,
      (save 112 (by decide) (by decide)).trans loop.savedRa,
      (save 120 (by decide) (by decide)).trans loop.savedS1,
      (save 128 (by decide) (by decide)).trans loop.savedS2,
      (save 136 (by decide) (by decide)).trans loop.savedS3,
      (save 144 (by decide) (by decide)).trans loop.savedS4,
      (save 152 (by decide) (by decide)).trans loop.savedS5,
      (save 160 (by decide) (by decide)).trans loop.savedS6,
      (save 168 (by decide) (by decide)).trans loop.savedS7,
      (save 176 (by decide) (by decide)).trans loop.savedS8,
      (save 184 (by decide) (by decide)).trans loop.savedS9,
      (save 192 (by decide) (by decide)).trans loop.savedS10, ?_, ?_, countU, branchU, ?_⟩
    · simpa only [memu, sp3] using digest
    · apply u64Frame (m₁ := s.mem) (by omega) _ loop.holdsLen
      intro p h
      apply untouched p <;> unfold Within at * <;> first | exact Or.inl (by omega) | omega
    · intro p htree hstack
      exact (below p hstack).trans (loop.outside p htree hstack)
  · intro mf sf tail rest
    have ws4 := walku _ _ _ rest
    have ws3 := walk4 _ _ _ ws4
    have ws2 := SailWalk.callSha pc2 shaWalk ws3
    have ws1 := walk2 _ _ _ ws2
    have ws0 := walk1 _ _ _ ws1
    simpa only [evenEvents, List.append_assoc, sp1, sp3,
      reg4 2#5 (by decide) (by decide) (by decide) (by decide)] using ws0

end Lantern.Proofs.RISCV64.lantern_merkle_add
