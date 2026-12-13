import LanternProofs.X86_64.lantern_merkle_add.Trace
import LanternProofs.X86_64.lantern_merkle_add.Prologue

/-!
Instructions shared by the odd exit and the hash iterations of Merkle-add.
-/
namespace Lantern.Proofs.X86_64.lantern_merkle_add

open X86
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd


abbrev i34 : Instr := ⟨.bin .test .q (.reg .rbp) (.imm 1#64), 7⟩
abbrev i3b : Instr := ⟨.jcc .ne 0x64#64, 2⟩
private abbrev i82 : Instr := ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
private abbrev i85 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩
private abbrev i89 : Instr := ⟨.lea .q .rax { base := some .rbx, index := some .rax, scale := .s1, disp := 8#64 }, 5⟩
private abbrev i8e : Instr := ⟨.lea .q .rcx { base := some .rsp, disp := 0x40#64 }, 5⟩

private theorem closes_append_no_call {l1 l2 : List (Val × Instr)}
    (hnc : ∀ p ∈ l1, isCall p.2 = false ∧ isReturn p.2 = false) :
    closes 0 (l1 ++ l2) = closes 0 l2 := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    have hh := hnc hd (List.mem_cons_self ..)
    simp only [List.cons_append, closes, hh.2, hh.1, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => hnc q (List.mem_cons_of_mem _ hq))

theorem step_test_q_imm1 {s : Cpu} {len : Nat} (r : GPR) (h : s.ms = none) :
    let s1 := X86.step ⟨.bin .test .q (.reg r) (.imm 1#64), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs = s.regs ∧ s1.mem = s.mem ∧ s1.xmm = s.xmm ∧
    s1.flags.df = s.flags.df ∧
    s1.flags.zf = decide ((s.regs.get r &&& 1#64) == 0#64) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, h]
  have heq : X86.step ⟨.bin .test .q (.reg r) (.imm 1#64), len⟩ s =
      { s with
        flags := Flags.logic .q (s.getReg .q r &&& 1#64) (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := s.oracle.draw.2,
        rip := s.rip + BitVec.ofNat 64 len } := by
    simp [X86.step, hstop, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  dsimp only
  rw [heq]
  refine ⟨h, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.logic, Flags.fromResult]
  · simp [Flags.logic, Flags.fromResult, getReg_q, Value.isZero]; apply Bool.eq_iff_iff.mpr; simp

theorem step_shl_5 {s : Cpu} {len : Nat} (r : GPR) (h : s.ms = none) :
    let s1 := X86.step ⟨.shift .shl .q (.reg r) (.imm8 5#8), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get r = s.regs.get r <<< 5 ∧
    (∀ g, g ≠ r → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem ∧ s1.flags.df = s.flags.df ∧ s1.xmm = s.xmm := by
  have heq := X86.step_shift_reg_nonzero (s := s) .shl .q r 5#8 (len := len) (by simpa [Live] using h) (by decide)
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · rw [Regs.get_set_same, getReg_q, Value.writeView, trunc_q]
    simp [Flags.shiftCount]
  · intro g hg; exact Regs.get_set_ne _ _ _ _ hg.symm
  · unfold Flags.shiftFlags; simp [Flags.fromResult]

theorem step_jcc_inst {s : Cpu} {len : Nat} (c : Cc) (d : Val) (h : s.ms = none)
    (hcan : Cc.eval c s.flags = true → canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s1 := X86.step ⟨.jcc c d, len⟩ s
    s1.ms = none ∧
    s1.rip = (if Cc.eval c s.flags then s.rip + BitVec.ofNat 64 len + d else s.rip + BitVec.ofNat 64 len) ∧
    s1.regs = s.regs ∧ s1.mem = s.mem ∧ s1.flags = s.flags ∧ s1.xmm = s.xmm := by
  have heq := X86.step_jcc (s := s) c d (len := len) (by simpa [Live] using h) hcan
  dsimp only
  rw [heq]
  exact ⟨h, rfl, rfl, rfl, rfl, rfl⟩

structure LoopState (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (branch : Vector Root MERKLE_DEPTH) (size level rem : Nat) (node : Root) (s : Cpu) : Prop where
  rem_pos : 1 ≤ rem
  level_rem : level + rem = MERKLE_DEPTH
  size_lt : size < 2 ^ 64
  live : s.ms = none
  rip : s.rip = caller e + 0x43#64
  rsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 200#64
  rbx : s.regs.get .rbx = addr a.tree
  rbp : s.regs.get .rbp = BitVec.ofNat 64 size
  r12 : s.regs.get .r12 = BitVec.ofNat 64 level
  df : s.flags.df = false
  retSlot : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)
  savedRbx : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 192#64) = e.cpu.regs.get .rbx
  savedRbp : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 184#64) = e.cpu.regs.get .rbp
  savedR12 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 176#64) = e.cpu.regs.get .r12
  savedR13 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 168#64) = e.cpu.regs.get .r13
  savedR14 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 160#64) = e.cpu.regs.get .r14
  savedR15 : s.mem.readSize .q (e.cpu.regs.get .rsp - 200#64 + 152#64) = e.cpu.regs.get .r15
  loadCaller : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s.mem
  loadSha : bytesLoaded (lantern_sha256_short.linkedBytes (cryptoDisp e)) e.base s.mem
  loadCrypto : Crypto.X86_64.ImageLoaded (crypto e) s.mem
  lengthOk : u64At s.mem.read ((e.cpu.regs.get .rsp - 200#64).toNat + 128) = 64
  treeSize : HoldsU64 s.mem.read a.tree (expectedSize m a.tree)
  nodeOk : HoldsRoot s.mem.read ((e.cpu.regs.get .rsp - 200#64).toNat + 64) node
  branchOk : ∀ i : Fin MERKLE_DEPTH, HoldsRoot s.mem.read (a.tree + 8 + 32 * i.val) branch[i]
  outsideOk : ∀ p, ¬Within a.tree TREE_BYTES p →
    ¬Lantern.Proofs.X86_64.Contract.stack e p →
    s.mem.read p = e.cpu.mem.read p




theorem accessWithinBuffer {w : Bool} {base bytes off width : Nat} {p : Val}
    (fit : Fits base bytes) (bounded : off + width ≤ bytes) (positive : 0 < width)
    (hp : p ∈ (DataAccess.mk w (addr (base + off)) width).addresses) : Within base bytes p := by
  have start : (addr (base + off)).toNat = base + off := by
    unfold Fits at fit
    unfold addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have safe : Fits (addr (base + off)).toNat width := by
    unfold Fits at fit ⊢
    rw [start]
    omega
  have point := dataAccess_addresses_within safe hp
  unfold Within at point ⊢
  rw [start] at point
  omega

def prologueView (e : Env) (a : Args) : PublicView :=
  ⟨(([⟨false, addr a.leaf, 16⟩, ⟨false, addr (a.leaf + 16), 16⟩].flatMap DataAccess.addresses) ++
      (DataAccess.mk false (addr a.tree) 8).addresses).filter (visible e),
    ((DataAccess.mk true (addr a.tree) 8).addresses).filter (visible e), [], 18⟩

/-- Establish the carry-loop invariant from the refreshed caller prologue. -/
theorem startLoop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (entry : spec.entry m a) (hfix : HasLinkedCode e)
    (adm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 864) :
    ∃ s tr, Run e.fetch e.cpu tr s ∧ tr.length = 18 ∧
      (∀ p ∈ tr, isCall p.2 = false ∧ isReturn p.2 = false) ∧
      TraceSafe e m a (observe e.cpu (tr.map Prod.snd)) ∧
      publicView e e.cpu tr = prologueView e a ∧
      LoopState e m a (readBranch m a.tree) (expectedSize m a.tree) 0 MERKLE_DEPTH
        (rootAt m a.leaf) s := by
  obtain ⟨s, tr, ran, live, pc, rsp, rbx, rbp, r12, df, ret, saveRbx, saveRbp, saveR12,
    saveR13, saveR14, saveR15, loadedCaller, loadedShort, loadedCrypto, count, lengthWord,
    node, branch, outside, steps, beneath, stackSeen, reads, writes⟩ := runPrologue e m a entry hfix adm hbound
  have fits := adm.stackFits
  rw [hbound] at fits
  have stackHas := stack_sub_range (e := e) fits rfl hbound
  let frame := e.cpu.regs.get .rsp - 200#64
  have frameNat : frame.toNat = (e.cpu.regs.get .rsp).toNat - 200 :=
    addr_sub_eq _ 200 (by omega)
  have observations : TraceSafe e m a (observe e.cpu (tr.map Prod.snd)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [reads] at hp
      simp only [List.mem_filter, List.mem_append, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with ⟨⟨d, rfl | rfl, h⟩ | h, _⟩
      · exact Or.inr (accessWithinBuffer (off := 0) entry.2.2.2.1 (by decide) (by decide) h)
      · exact Or.inr (accessWithinBuffer entry.2.2.2.1 (by decide) (by decide) h)
      · exact Or.inl (accessWithinBuffer (off := 0) entry.2.1 (by decide) (by decide) h)
    · intro p hp
      rw [writes, List.mem_filter] at hp
      exact accessWithinBuffer (off := 0) entry.2.1 (by decide) (by decide) hp.1
    · intro c hc
      rw [noCallsObserved e e.cpu tr beneath] at hc
      cases hc
    · intro x hx
      obtain ⟨lo, hi⟩ := stackSeen x hx
      rw [frameNat] at lo
      exact localStackDepth _ _ fits.2 lo hi
  refine ⟨s, tr, ran, steps, beneath, observations, ?_, {
    rem_pos := by decide
    level_rem := rfl
    size_lt := Nat.mod_lt _ (by decide)
    live := live
    rip := pc
    rsp := rsp
    rbx := rbx
    rbp := rbp
    r12 := r12
    df := df
    retSlot := ?_
    savedRbx := saveRbx
    savedRbp := saveRbp
    savedR12 := saveR12
    savedR13 := saveR13
    savedR14 := saveR14
    savedR15 := saveR15
    loadCaller := loadedCaller
    loadSha := loadedShort
    loadCrypto := loadedCrypto
    lengthOk := lengthWord
    treeSize := count
    nodeOk := node
    branchOk := branch
    outsideOk := ?_ }⟩
  · unfold publicView
    dsimp only
    rw [reads, writes, noCallsObserved e e.cpu tr beneath, steps]
    rfl
  · rw [show frame + 200#64 = e.cpu.regs.get .rsp from rsp_sub_add_eq _ 200] at ret
    exact ret
  · intro p awayTree awayStack
    exact outside p
      (fun h => awayTree (by unfold Within TREE_BYTES MERKLE_DEPTH at *; omega))
      (fun h => awayStack (stackHas p (by change Within (frame.toNat + 64) 32 p at h; unfold Within at h; rw [frameNat] at h; omega)))
      (fun h => awayStack (stackHas p (by change Within (frame.toNat + 152) 48 p at h; unfold Within at h; rw [frameNat] at h; omega)))
      (fun h => awayStack (stackHas p (by change Within (frame.toNat + 128) 8 p at h; unfold Within at h; rw [frameNat] at h; omega)))

set_option maxHeartbeats 2000000 in
theorem runOddExit
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : HasLinkedCode e)
    (hadm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a)
      (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 864)
    (branch : Vector Root MERKLE_DEPTH) (size level rem : Nat) (node : Root) (s : Cpu)
    (hls : LoopState e m a branch size level rem node s)
    (hodd : size % 2 = 1) :
    ∃ f tr,
      Run e.fetch s tr f ∧
      closes 0 tr = true ∧
      Returned e f ∧
      f.ms = none ∧
      f.regs.get .rax = 0#64 ∧
      HoldsU64 f.mem.read a.tree (expectedSize m a.tree) ∧
      (∀ i : Fin MERKLE_DEPTH, HoldsRoot f.mem.read (a.tree + 8 + 32 * i.val)
        (climbLoop branch level rem size node)[i]) ∧
      (∀ p, ¬Within a.tree TREE_BYTES p → ¬Lantern.Proofs.X86_64.Contract.stack e p →
        f.mem.read p = e.cpu.mem.read p) ∧
      tr.length = 19 ∧
      (∀ x ∈ observe s (tr.map Prod.snd),
        (e.cpu.regs.get .rsp).toNat - 200 ≤ (x.1.regs.get .rsp).toNat ∧
          (x.1.regs.get .rsp).toNat ≤ (e.cpu.regs.get .rsp).toNat) ∧
      fnDataBytes e false (observe s (tr.map Prod.snd)) = [] ∧
      fnDataBytes e true (observe s (tr.map Prod.snd)) =
        ([⟨true, addr (a.tree + 8 + 32 * level), 16⟩,
          ⟨true, addr (a.tree + 8 + 32 * level + 16), 16⟩].flatMap DataAccess.addresses).filter
          (fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
            !(decide (Lantern.Proofs.X86_64.Contract.code e p))) ∧
      calls e (observe s (tr.map Prod.snd)) = [] := by
  let rsp0 := e.cpu.regs.get .rsp
  let rspFrame := rsp0 - 200#64
  have hrsp0_def : rsp0 = e.cpu.regs.get .rsp := rfl
  have hstkFits := hadm.stackFits
  rw [hbound, ← hrsp0_def] at hstkFits
  have hstkSub := stack_sub_range hstkFits hrsp0_def.symm hbound
  have hrsp_ge : 856 ≤ rsp0.toNat := by omega
  have hrsp_le : rsp0.toNat ≤ 2 ^ 64 - 8 := by omega
  have hrspF_nat : rspFrame.toNat = rsp0.toNat - 200 := addr_sub_eq rsp0 200 (by omega)
  have hstk_of_within : ∀ {lo n : Nat}, rsp0.toNat - 856 ≤ lo → lo + n ≤ rsp0.toNat + 8 →
      ∀ p, Within lo n p → Lantern.Proofs.X86_64.Contract.stack e p := by
    intro lo n h1 h2 p hp
    unfold Within at hp
    exact hstkSub p ⟨by omega, by omega⟩
  have hlv40 : level < 40 := by have := hls.rem_pos; have := hls.level_rem; unfold MERKLE_DEPTH at *; omega
  have htree_tb : a.tree + 1288 ≤ 2 ^ 64 := hent.2.1
  have hdst_fit : Fits (a.tree + 8 + 32 * level) 32 := by unfold Fits; omega
  have hsrc_fit : Fits (rspFrame.toNat + 64) 32 := by unfold Fits; omega
  have hc_caller := (codeRanges e hfix).1
  -- Step 1: test $1, %rbp (0x43)
  have hf0 : e.fetch s = some i34 := by
    exact callerFetch hfix s 0x43 i34 hls.loadCaller hls.rip rfl (by decide) (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i34 s := ⟨_, rfl⟩
  have ⟨hlive1, hrip1, hrg1, hmem1, _, hdf1, hzf1⟩ := hs1_eq ▸ step_test_q_imm1 .rbp hls.live
  have hs1_rip : s1.rip = caller e + 0x4a#64 := by rw [hrip1, hls.rip, BitVec.add_assoc]; rfl
  have hs1_zf : s1.flags.zf = false := by
    rw [hzf1, hls.rbp]
    have hand : ((BitVec.ofNat 64 size &&& 1#64) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      have h1 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hls.size_lt,
        show (1#64 : Val).toNat = 1 from rfl, Nat.and_one_is_mod, show (0#64 : Val).toNat = 0 from rfl] at h1
      omega
    simp [hand]
  -- Step 2: jne 0xb0 (0x4a)
  have hf1 : e.fetch s1 = some i3b := by
    exact callerFetch hfix s1 0x4a i3b (hmem1 ▸ hls.loadCaller) hs1_rip rfl (by decide) (by decide)
  have hcan1 : Cc.eval .ne s1.flags = true → canonical (s1.rip + 2#64 + 0x64#64) = true := by
    intro _
    rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]
    have hload_canon : ∀ off < 231, canonical (caller e + BitVec.ofNat 64 off) = true := by
      intro off hoff
      have hl := (hmem1 ▸ hls.loadCaller).2 ⟨off, by rw [linkedBytes_size]; exact hoff⟩
      exact hl.1
    simpa using hload_canon 0xb0 (by omega)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i3b s1 := ⟨_, rfl⟩
  have ⟨hlive2, hrip2, hrg2, hmem2, hfl2, _⟩ := hs2_eq ▸ step_jcc_inst .ne 0x64#64 hlive1 hcan1
  have hs2_rip : s2.rip = caller e + 0xb0#64 := by
    have hne : Cc.eval .ne s1.flags = true := by simp [Cc.eval, hs1_zf]
    rw [hrip2, hne]; simp only [↓reduceIte, hs1_rip, BitVec.add_assoc]; rfl
  have hs2_regs : s2.regs = s.regs := by rw [hrg2, hrg1]
  have hs2_mem : s2.mem = s.mem := by rw [hmem2, hmem1]
  have hs2_df : s2.flags.df = false := by rw [hfl2, hdf1, hls.df]
  -- Step 3: mov %r12, %rax (0xb0)
  have hf2 : e.fetch s2 = some i82 := by
    exact callerFetch hfix s2 0xb0 i82 (hs2_mem ▸ hls.loadCaller) hs2_rip rfl (by decide) (by decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i82 s2 := ⟨_, rfl⟩
  have ⟨hlive3, hrip3, hrax3, hrg3, hmem3, hfl3, _⟩ := hs3_eq ▸ step_mov_rr_q .rax .r12 hlive2
  have hs3_rip : s3.rip = caller e + 0xb3#64 := by rw [hrip3, hs2_rip, BitVec.add_assoc]; rfl
  -- Step 4: shl $5, %rax (0xb3)
  have hf3 : e.fetch s3 = some i85 := by
    exact callerFetch hfix s3 0xb3 i85 (hmem3 ▸ hs2_mem ▸ hls.loadCaller) hs3_rip rfl (by decide) (by decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i85 s3 := ⟨_, rfl⟩
  have ⟨hlive4, hrip4, hrax4, hrg4, hmem4, hfl4, _⟩ := hs4_eq ▸ step_shl_5 .rax hlive3
  have hs4_rip : s4.rip = caller e + 0xb7#64 := by rw [hrip4, hs3_rip, BitVec.add_assoc]; rfl
  have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (32 * level) := by
    rw [hrax4, hrax3, hs2_regs, hls.r12]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  -- Step 5: lea 8(%rbx,%rax,1), %rax (0xb7)
  have hf4 : e.fetch s4 = some i89 := by
    exact callerFetch hfix s4 0xb7 i89 (hmem4 ▸ hmem3 ▸ hs2_mem ▸ hls.loadCaller) hs4_rip rfl (by decide) (by decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i89 s4 := ⟨_, rfl⟩
  have ⟨hlive5, hrip5, hrax5, hrg5, hmem5, hfl5, _⟩ :=
    hs5_eq ▸ step_lea_q .rax { base := some .rbx, index := some .rax, scale := .s1, disp := 8#64 } hlive4 rfl
  have hs5_rip : s5.rip = caller e + 0xbc#64 := by rw [hrip5, hs4_rip, BitVec.add_assoc]; rfl
  have hs5_rax : s5.regs.get .rax = addr (a.tree + 8 + 32 * level) := by
    rw [hrax5]
    have hrbx4 : s4.regs.get .rbx = addr a.tree := by
      rw [hrg4 .rbx (by decide), hrg3 .rbx (by decide), hs2_regs, hls.rbx]
    simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hrbx4, hs4_rax, Scale.toVal,
      addr, BitVec.ofNat_add]
    bv_omega
  -- Step 6: lea 0x40(%rsp), %rcx (0xbc)
  have hf5 : e.fetch s5 = some i8e := by
    exact callerFetch hfix s5 0xbc i8e
      (hmem5 ▸ hmem4 ▸ hmem3 ▸ hs2_mem ▸ hls.loadCaller) hs5_rip rfl (by decide) (by decide)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i8e s5 := ⟨_, rfl⟩
  have ⟨hlive6, hrip6, hrcx6, hrg6, hmem6, hfl6, _⟩ :=
    hs6_eq ▸ step_lea_q .rcx { base := some .rsp, disp := 0x40#64 } hlive5 rfl
  have hs6_rip : s6.rip = caller e + 0xc1#64 := by rw [hrip6, hs5_rip, BitVec.add_assoc]; rfl
  have hs6_rsp : s6.regs.get .rsp = rspFrame := by
    rw [hrg6 .rsp (by decide), hrg5 .rsp (by decide), hrg4 .rsp (by decide), hrg3 .rsp (by decide),
      hs2_regs, hls.rsp]
  have hs6_rax : s6.regs.get .rax = addr (a.tree + 8 + 32 * level) := by
    rw [hrg6 .rax (by decide), hs5_rax]
  have hs6_rcx : s6.regs.get .rcx = addr (rspFrame.toNat + 64) := by
    rw [hrcx6]
    have hrsp5 : s5.regs.get .rsp = rspFrame := by
      rw [hrg5 .rsp (by decide), hrg4 .rsp (by decide), hrg3 .rsp (by decide), hs2_regs, hls.rsp]
    simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hrsp5]
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, hrspF_nat]
  have hs6_mem : s6.mem = s.mem := by rw [hmem6, hmem5, hmem4, hmem3, hs2_mem]
  have hs6_df : s6.flags.df = false := by rw [hfl6, hfl5, hfl4, hfl3, hs2_df]
  -- Steps 7-10: COPY32 %rax, %rcx (0xc1..0xd3)
  have hdst_away : Apart (a.tree + 8 + 32 * level) 32 (caller e).toNat 231 := by
    by_cases hle : (caller e).toNat + 231 ≤ a.tree + 8 + 32 * level
    · exact Or.inr hle
    · apply Or.inl; by_contra hlt
      simp only [not_le] at hlt
      have hmax_lt1 : max (a.tree + 8 + 32 * level) (caller e).toNat < a.tree + 8 + 32 * level + 32 := by omega
      have hmax_lt2 : max (a.tree + 8 + 32 * level) (caller e).toNat < (caller e).toNat + 231 := by omega
      have hmax_nat : (addr (max (a.tree + 8 + 32 * level) (caller e).toNat)).toNat = max (a.tree + 8 + 32 * level) (caller e).toNat := by
        simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      exact hadm.dataApart (addr (max (a.tree + 8 + 32 * level) (caller e).toNat)) (by
        change Within a.tree TREE_BYTES _; unfold Within TREE_BYTES MERKLE_DEPTH; rw [hmax_nat]; omega)
        (hc_caller _ (by unfold Within; rw [hmax_nat]; omega))
  obtain ⟨s10, trCopy, hrunCopy, hlive10, hs10_rip, hs10_regs, hs10_fl, hs10_copy, hs10_pres,
      hloadCaller10, hlenCopy, hncCopy, hrspCopy, hrdCopy, hwrCopy⟩ :=
    runCopy32 e hfix s6 0xc1 .rcx .rax (rspFrame.toNat + 64) (a.tree + 8 + 32 * level)
      hs6_rcx hs6_rax hsrc_fit hdst_fit hlive6 hs6_rip (hs6_mem ▸ hls.loadCaller)
      (by decide) rfl rfl rfl rfl hdst_away
  have hs10_rip' : s10.rip = caller e + 0xd3#64 := by simpa using hs10_rip
  have hs10_rsp : s10.regs.get .rsp = rspFrame := by rw [hs10_regs]; exact hs6_rsp
  have hs10_df : s10.flags.df = false := by rw [hs10_fl]; exact hs6_df
  have hs10_slot_eq : ∀ (offK : Nat), 152 ≤ offK → offK + 8 ≤ 208 →
      s10.mem.readSize .q (rspFrame + BitVec.ofNat 64 offK) =
        s.mem.readSize .q (rspFrame + BitVec.ofNat 64 offK) := by
    intro offK h1 h2
    apply readSize_q_congr (by unfold Fits; rw [addr_add_eq _ offK (by omega), hrspF_nat]; omega)
    intro j hj
    have hnat : ((rspFrame + BitVec.ofNat 64 offK) + BitVec.ofNat 64 j).toNat =
        rspFrame.toNat + offK + j := by
      rw [addr_add_eq _ j (by rw [addr_add_eq _ offK (by omega), hrspF_nat]; omega),
        addr_add_eq _ offK (by omega)]
    have hstk := hstkSub _ (by rw [hnat]; omega)
    have hnw : ¬Within (a.tree + 8 + 32 * level) 32 ((rspFrame + BitVec.ofNat 64 offK) + BitVec.ofNat 64 j) := fun hw =>
      (hadm.stackApart _ hstk).2.2 (show spec.writable m a _ by
        change Within a.tree TREE_BYTES _; unfold Within at hw; unfold Within TREE_BYTES MERKLE_DEPTH; rw [hnat] at hw; omega)
    rw [hs10_pres _ hnw, hs6_mem]
  have hs10_ret : s10.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 := by
    rw [show rsp0 = rspFrame + BitVec.ofNat 64 200 from (rsp_sub_add_eq rsp0 200).symm]
    rw [hs10_slot_eq 200 (by omega) (by omega), rsp_sub_add_eq rsp0 200]
    exact hls.retSlot
  obtain ⟨f, trEpi, hrunEpi, hclEpi, hretEpi, hlivef, hf_mem, status, hlenEpi, hobs_rsp_epi,
      hrdEpi, hwrEpi, hcallsEpi⟩ :=
    runEpilogue e m a hfix hadm hbound s10 hlive10 hs10_rip' hs10_rsp hs10_df hloadCaller10 hs10_ret
      (hs10_slot_eq 192 (by omega) (by omega) ▸ hls.savedRbx)
      (hs10_slot_eq 184 (by omega) (by omega) ▸ hls.savedRbp)
      (hs10_slot_eq 176 (by omega) (by omega) ▸ hls.savedR12)
      (hs10_slot_eq 168 (by omega) (by omega) ▸ hls.savedR13)
      (hs10_slot_eq 160 (by omega) (by omega) ▸ hls.savedR14)
      (hs10_slot_eq 152 (by omega) (by omega) ▸ hls.savedR15)
  let trPre : List (Val × Instr) :=
    [(s.rip, i34), (s1.rip, i3b), (s2.rip, i82), (s3.rip, i85), (s4.rip, i89), (s5.rip, i8e)]
  let tr := trPre ++ trCopy ++ trEpi
  have hrunPre : Run e.fetch s trPre s6 :=
    .step hls.live hf0 (hs1_eq ▸ .step hlive1 hf1 (hs2_eq ▸ .step hlive2 hf2
      (hs3_eq ▸ .step hlive3 hf3 (hs4_eq ▸ .step hlive4 hf4 (hs5_eq ▸ .step hlive5 hf5 (hs6_eq ▸ .nil s6))))))
  have hrun : Run e.fetch s tr f := by
    dsimp only [tr]; rw [List.append_assoc]; exact Run.append hrunPre (Run.append hrunCopy hrunEpi)
  have hcl_pre : ∀ p ∈ trPre, isCall p.2 = false ∧ isReturn p.2 = false := fun p hp => by
    simp only [trPre, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hcl : closes 0 tr = true := by
    dsimp only [tr]; rw [List.append_assoc, closes_append_no_call hcl_pre,
      closes_append_no_call (fun p hp => ⟨(hncCopy p hp).1, (hncCopy p hp).2⟩)]
    exact hclEpi
  have hobs_pre : observe s (trPre.map Prod.snd) =
      [(s, i34), (s1, i3b), (s2, i82), (s3, i85), (s4, i89), (s5, i8e)] := by
    simp only [trPre, List.map_cons, List.map_nil, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
  have hobs_full : observe s (tr.map Prod.snd) =
      observe s (trPre.map Prod.snd) ++ observe s6 (trCopy.map Prod.snd) ++ observe s10 (trEpi.map Prod.snd) := by
    dsimp only [tr]
    rw [List.append_assoc, List.map_append, List.map_append, observe_append, run_foldl_eq hrunPre,
      observe_append, run_foldl_eq hrunCopy, ← List.append_assoc]
  have hpre_rd0 : fnDataBytes e false (observe s (trPre.map Prod.snd)) = [] := by
    rw [hobs_pre]
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i34, i3b, i82, i85, i89, i8e, operandAccess]
  have hpre_wr0 : fnDataBytes e true (observe s (trPre.map Prod.snd)) = [] := by
    rw [hobs_pre]
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i34, i3b, i82, i85, i89, i8e, operandAccess]
  have hcopy_rd0 : fnDataBytes e false (observe s6 (trCopy.map Prod.snd)) = [] := by
    rw [hrdCopy, List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨da, rfl | rfl, hpa⟩
    · have hw := dataAccess_addresses_within (by unfold Fits; simp only [addr, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega) hpa
      have hstk := hstkSub p (by unfold Within at hw; simp only [addr, BitVec.toNat_ofNat] at hw; rw [Nat.mod_eq_of_lt (by omega)] at hw; omega)
      simp [hstk]
    · have hw := dataAccess_addresses_within (by unfold Fits; simp only [addr, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega) hpa
      have hstk := hstkSub p (by unfold Within at hw; simp only [addr, BitVec.toNat_ofNat] at hw; rw [Nat.mod_eq_of_lt (by omega)] at hw; omega)
      simp [hstk]
  have hcalls_pre : calls e (observe s (trPre.map Prod.snd)) = [] := by
    rw [hobs_pre]
    exact calls_eq_nil_of_no_call e _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have hcalls_copy : calls e (observe s6 (trCopy.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    have : x.2 ∈ trCopy.map Prod.snd := by
      have hm := observe_mem_snd hx; exact hm
    simp only [List.mem_map] at this
    rcases this with ⟨p, hp, hpeq⟩
    rw [← hpeq]; exact (hncCopy p hp).1
  refine ⟨f, tr, hrun, hcl, hretEpi, hlivef, status, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(hls.treeSize).1, ?_⟩
    have htree8_eq : ∀ j < 8, f.mem.read (addr (a.tree + j)) = s.mem.read (addr (a.tree + j)) := by
      intro j hj
      rw [hf_mem]
      have hnat : (addr (a.tree + j)).toNat = a.tree + j := by
        simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [hs10_pres _ (by unfold Within; rw [hnat]; omega), hs6_mem]
    have hread : readLE f.mem.read a.tree 8 = readLE s.mem.read a.tree 8 := by
      have hrec (off k : Nat) (hk : off + k ≤ 8) :
          readLE f.mem.read (a.tree + off) k = readLE s.mem.read (a.tree + off) k := by
        induction k generalizing off with
        | zero => rfl
        | succ k ih =>
          unfold readLE
          have hb : byteAt f.mem.read (a.tree + off) = byteAt s.mem.read (a.tree + off) := by
            unfold byteAt; exact congrArg UInt8.ofBitVec (htree8_eq off (by omega))
          have ht := ih (off + 1) (by omega)
          rw [Nat.add_assoc, hb, ht]
      exact hrec 0 8 (by omega)
    change readLE f.mem.read a.tree 8 = expectedSize m a.tree
    rw [hread]; exact (hls.treeSize).2
  · intro i
    have hrem_eq : rem = (rem - 1) + 1 := by have := hls.rem_pos; omega
    have hlvM : level < MERKLE_DEPTH := by unfold MERKLE_DEPTH; exact hlv40
    rw [hrem_eq, climbLoop_step_odd branch level (rem - 1) size node hlvM hodd]
    by_cases heq : i.val = level
    · have hi_fin : i = ⟨level, hlvM⟩ := Fin.ext heq
      subst hi_fin
      change HoldsRoot f.mem.read (a.tree + 8 + 32 * level) (branch.set level node hlvM)[level]
      rw [Vector.getElem_set_self]
      intro k
      have hk : k.val < 32 := by have := k.isLt; simpa [ByteArray.size] using this
      unfold byteAt; rw [hf_mem, hs10_copy k.val hk, hs6_mem]
      exact hls.nodeOk k
    · have hne : level ≠ i.val := fun h => heq h.symm
      change HoldsRoot f.mem.read (a.tree + 8 + 32 * i.val) (branch.set level node hlvM)[i.val]
      rw [Vector.getElem_set_ne (hi := hlvM) (hj := i.isLt) hne]
      apply holdsRoot_congr (m₁ := s.mem.read) _ (hls.branchOk i)
      intro j hj
      have hi40 : i.val < 40 := i.isLt
      have hp_nat : (addr (a.tree + 8 + 32 * i.val + j)).toNat = a.tree + 8 + 32 * i.val + j := by
        simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hnw : ¬Within (a.tree + 8 + 32 * level) 32 (addr (a.tree + 8 + 32 * i.val + j)) := by
        unfold Within; rw [hp_nat]; omega
      rw [hf_mem, hs10_pres _ hnw, hs6_mem]
  · intro p hnt hns
    rw [hf_mem]
    have hnw : ¬Within (a.tree + 8 + 32 * level) 32 p := fun hw =>
      hnt (by unfold Within at hw; unfold Within TREE_BYTES MERKLE_DEPTH; omega)
    rw [hs10_pres p hnw, hs6_mem]
    exact hls.outsideOk p hnt hns
  · simp [tr, trPre, hlenCopy, hlenEpi]
  · intro x hx
    rw [hobs_full] at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · rw [hobs_pre] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hls.rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hrg1, hls.rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hs2_regs, hls.rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hrg3 .rsp (by decide), hs2_regs, hls.rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hrg4 .rsp (by decide), hrg3 .rsp (by decide), hs2_regs, hls.rsp, hrspF_nat, ← hrsp0_def]; omega
      · rw [hrg5 .rsp (by decide), hrg4 .rsp (by decide), hrg3 .rsp (by decide), hs2_regs, hls.rsp, hrspF_nat, ← hrsp0_def]; omega
    · rw [hrspCopy x hx, hs6_rsp, hrspF_nat, ← hrsp0_def]; omega
    · exact hobs_rsp_epi x hx
  · rw [hobs_full, fnDataBytes_append, fnDataBytes_append, hpre_rd0, hcopy_rd0, hrdEpi]; rfl
  · rw [hobs_full, fnDataBytes_append, fnDataBytes_append, hpre_wr0, hwrCopy, hwrEpi, List.nil_append, List.append_nil]
  · rw [hobs_full, calls_append, calls_append, hcalls_pre, hcalls_copy, hcallsEpi]; rfl




/-- Replay the complete routine on the path that inserts at frontier level 0. -/
theorem runFirstOdd (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (entry : spec.entry m a) (hfix : HasLinkedCode e)
    (adm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 864) (odd : expectedSize m a.tree % 2 = 1) :
    ∃ f tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ Returned e f ∧
      f.ms = none ∧ result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ p, ¬Within a.tree TREE_BYTES p → ¬stack e p → f.mem.read p = e.cpu.mem.read p) ∧
      tr.length = 37 := by
  obtain ⟨s, prologue, ran, stepsBefore, noCalls, _, _, invariant⟩ := startLoop e m a entry hfix adm hbound
  obtain ⟨f, rest, ranRest, closed, returned, live, status, count, branch, outside, stepsAfter, _, _, _, _⟩ :=
    runOddExit e m a entry hfix adm hbound _ _ _ _ _ s invariant odd
  have closesBoth : closes 0 (prologue ++ rest) = true := by
    rw [closes_append_no_call noCalls, closed]
  exact ⟨f, prologue ++ rest, Run.append ran ranRest, closesBoth, returned, live,
    ⟨by rw [status]; rfl, count, branch⟩, outside, by rw [List.length_append, stepsBefore, stepsAfter]⟩

end Lantern.Proofs.X86_64.lantern_merkle_add
