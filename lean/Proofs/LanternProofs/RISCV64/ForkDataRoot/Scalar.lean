import LanternProofs.RISCV64.ForkDataRoot.Decode0
import LanternProofs.RISCV64.ForkDataRoot.Walk

noncomputable section
namespace Lantern.Proofs.RISCV64.ForkDataRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
open StateCopySize (putOther putSelf advanceAt)

structure Put (s t : CPU) (d : Reg) (x : Addr) : Prop where
  value : t.reg d = x
  other : ∀ k, k ≠ d → t.reg k = s.reg k
  mem : t.mem = s.mem

theorem writeReg (h : Ready e m a i u s) (even : i%2 = 0) (lim : i+4 ≤ 128)
    (ins : instruction) (wide : isRVC (half i) = false) (dec : Dec32 u i ins)
    (rt : Retired u s ins) (nr : isRetIns ins = false)
    (d : Reg) (ok : d ≠ 0 ∧ ¬Keep d) (x : Addr) (eq : cpuStep s ins = cpuPut (cpuAdvance s 4) d x)
    {ds : List DataAccess} (obs : lantern_sha256_at.Steps.instrAccesses s ins = ds) :
    ∃ v t, Ready e m a (i+4) v t ∧ Segment e u s v t [row e i ds] ∧ Put s t d x := by
  obtain ⟨v,l,w⟩ := execute h even lim ins wide dec rt nr eq (by rw [cpuPut_mem];exact h.code)
    (fun k hk => (putOther _ _ _ _ _ (by intro eq';exact ok.2 (eq' ▸ hk))).trans (h.held k hk))
    (by rw [cpuPut_mem];exact h.memory) obs
  exact ⟨_,_,⟨l,by rw [cpuPut_pc];exact advanceAt h.pc 4⟩,w,
    putSelf _ _ _ _ ok.1,fun _ hn => putOther _ _ _ _ _ hn, cpuPut_mem ..⟩

private theorem run_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (d : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx d, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d ((imm ++ 0#12).signExtend 64)) := by
  dsimp only [executeSupported, executeScalar, Option.getD, execute_UTYPE, sign_extend, Sail.BitVec.signExtend, RETIRE_SUCCESS]
  simp only [↓run_bind, ↓run_pure, run_writeGpr]


theorem retireUpper (h : Ready e m a i u s) : Retired u s upper :=
  lantern_validator_room.retireGpr h.agree h.board 4 _ 6 _ (run_UTYPE_LUI _ 256 6)

theorem span (he : Entry m a) (ha : admitted e m a) (g : Inside a p n) (hn : 0 < n)
    (al : p%n = 0) {x : Addr} (ptr : x = addr p) :
    RAMWindow x n ∧ x.toNat % n = 0 ∧ canReadSpan ramWindowPred x n = true := by
  have fit := g.fits he
  have can (q : Addr) (hq : Within p n q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read]; exact ha.2.readPerm _ (g.rd he _ hq)
  subst x
  refine ⟨lantern_sha256_at.readWindow fit hn can,?_,?_⟩
  · unfold Fits at fit
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),al]
  · apply bytePermissions
    intro j hj
    rw [← BitVec.ofNat_add]
    exact can _ (lantern_sha256_at.addrWithin _ _ _ fit hj)

theorem loadInput (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity)
    (h : Ready e m a i u s) (even : i%2 = 0) (lim : i+4 ≤ 128)
    (rs : Reg) (imm : BitVec 12) (wide : isRVC (half i) = false) (dec : Dec32 u i (lwu 5 rs imm))
    (pre : Prefix m a k s.mem) (hi : k ≤ 64)
    (p : Nat) (g : Inside a p 4) (al : p%4 = 0) (ptr : s.reg rs + imm.signExtend 64 = addr p) :
    ∃ v t, Ready e m a (i+4) v t ∧ Segment e u s v t [rwEvent e i false p 4] ∧
      Put s t 5 (addr (u32At m p)) := by
  obtain ⟨win,aligned,perm⟩ := span he ha g (by decide) al ptr
  have rt : Retired u s (lwu 5 rs imm) :=
    lantern_node_aggregate.retire_load_4 u s h.agree h.board 4 rs 5 imm win aligned perm
  apply writeReg h even lim _ wide dec rt rfl 5 (by decide)
  · change cpuPut (cpuAdvance s 4) 5 ((read32Mem s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64) = _
    rw [ptr]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,lantern_node_aggregate.readOffsetNat s.mem p (g.fits he),
      BitVec.toNat_ofNat,show u32At s.mem p = u32At m p from pre.input he space hi g]
  · exact congrArg (fun q => [DataAccess.mk false q 4]) ptr

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]




theorem guardStep (he : Entry m a) (h : Ready e m a 8 u s) (x : s.reg 5 = addr a.capacity)
    (y : s.reg 6 = addr required) (taken : (a.capacity < required) ↔ j = 120)
    (loc : j = 120 ∨ j = 12) :
    ∃ v t, Ready e m a j v t ∧ Segment e u s v t [quiet e 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ t.mem = s.mem := by
  have target : s.pc + (112#13).signExtend 64 = start e + addr 120 := by
    rw [h.pc,BitVec.add_assoc];rfl
  have rt : Retired u s (br 5 6 112 .BLTU) :=
    lantern_store_size.retireBltu _ s h.agree h.board 5 6 112 (by
      apply access0_of_mod2
      change (s.pc + (112#13).signExtend 64).toNat % 2 = 0
      rw [target,pcNat h.code (by decide)]
      have := h.code.aligned
      omega)
  have fit : a.capacity < 2^64 := by rw [← he.count]; exact GetMaxPayloadGasLimit.readLE_lt m a.work 8
  have cmp : (s.reg 5).toNat < (s.reg 6).toNat ↔ j = 120 := by
    rw [x,y,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.capacity < 2^64)]
    exact taken
  have eq : cpuStep s (br 5 6 112 .BLTU) = {s with pc := start e + addr j} := by
    change (if decide ((s.reg 5).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (112#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,cmp,target]
    split
    · subst j; rfl
    · have : j = 12 := by omega
      subst j
      exact congrArg (fun p => {s with pc := p}) (advanceAt h.pc 4)
  obtain ⟨v,l,w⟩ := execute h (by decide) (by decide) _ (by decide) (decode8 _ h.board) rt rfl eq
    h.code h.held h.memory (ds := []) rfl
  exact ⟨_,_,⟨l,rfl⟩,w,fun _ => rfl,rfl⟩

end Lantern.Proofs.RISCV64.ForkDataRoot
