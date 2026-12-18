import LanternProofs.ARM64.ComputeCommittee.Program

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

abbrev rd (p n : Nat) : List DataAccess := [⟨false,addr p,n⟩]
abbrev wr (p n : Nat) : List DataAccess := [⟨true,addr p,n⟩]
abbrev slots (e : Env) (write : Bool) (i : Nat) : List DataAccess :=
  [⟨write,addr (low e+i),8⟩,⟨write,addr (low e+(i+8)),8⟩]
def ev (e : Env) (i : Nat) (ds : List DataAccess := []) : Event :=
  ⟨atPC e i,addr (low e),ds,none⟩
def startEvent (e : Env) : Event := ⟨atPC e 0,e.state.sp,slots e true 0,none⟩
def endEvent (e : Env) : Event := ⟨atPC e 61,e.state.sp,[],none⟩

def Segment (e : Env) (s t : State) (l : List Event) :=
  ∀ ⦃f log⦄, DWalk e.prog e.mkEvent 0 t f log →
    DWalk e.prog e.mkEvent 0 s f (l ++ log)

theorem Segment.join {u : State} {xs ys : List Event}
    (x : Segment e s t xs) (y : Segment e t u ys) : Segment e s u (xs++ys) := by
  intro f l w
  rw [List.append_assoc]
  exact x (y w)

theorem one (ha : admitted e m a) (h : Ready e i s) (hi : i < 68)
    {op : Instr} (code : (ops a.preset)[i]! = op) (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (kind : List DataAccess)
    (obs : mkEvent op s = ⟨atPC e i,addr (low e),kind,none⟩) :
    Segment e s t [ev e i kind] := by
  intro f l w
  have fetch := (fetch ha.1 (h.loaded ha) ⟨i,hi⟩ h.pc).trans (congrArg some code)
  have walk := dwalk_flat_step (mkEv := e.mkEvent) h.running fetch nr nc (cpu.symm ▸ w)
  rw [ha.1.mkEvent] at walk ⊢
  rw [obs] at walk
  exact walk

theorem register (ha : admitted e m a) (h : Ready e i s) (hi : i < 68)
    {op : Instr} (code : (ops a.preset)[i]! = op) (nr : isReturn op = false) (nc : isCall op = false)
    (j : Nat) (small : j < 18 ∨ 19 ≤ j ∧ j ≤ 24 ∨ j = 29) (v : BitVec 64)
    (cpu : e.prog.evalInst op s = (put s j v).advancePC)
    (kind : List DataAccess) (obs : mkEvent op s = ⟨atPC e i,addr (low e),kind,none⟩) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i kind] ∧ get t j = v ∧
      (∀ b, b < 31 → b ≠ j → get t b = get s b) ∧ t.mem = s.mem := by
  have same (b : Nat) (hb : b < 31) (hne : b ≠ j) :
      get (put s j v).advancePC b = get s b := by
    have ne : BitVec.ofNat 5 b ≠ BitVec.ofNat 5 j := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [getNext,getPutOther _ _ _ _ ne]
  refine ⟨_,⟨forward (s := put s j v) h.pc,h.running,h.sp,h.fp,?_,h.stable⟩,one ha h hi code nr nc cpu kind obs,?_,same,rfl⟩
  · intro r l u
    exact (same r (by omega) (by omega)).trans (h.saved r l u)
  · rw [getNext,getPutSame _ _ _ (by intro hh;have := congrArg BitVec.toNat hh;simp only [BitVec.toNat_ofNat] at this;omega)]



theorem aligned (hs : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  change (s.sp.toNat &&& 15) = 0
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact hs

theorem Ready.alignedSP (h : Ready e i s) (ha : admitted e m a) : s.spAligned = true := by
  apply aligned
  rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := lowFit ha; unfold Fits at this;omega : low e < 2^64)]
  exact lowAligned ha

theorem canPut (ha : admitted e m a) {b : Arm64.Memory} (h : Stable e b) (hi : i+8 ≤ 128) :
    b.canWrite (addr (low e+i)) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  exact h.write (ha.2.stackPerm _ (localByte ha hi (ForkDataRoot.byteIn (localFit ha hi) hj))).2

theorem canGet (ha : admitted e m a) {b : Arm64.Memory} (h : Stable e b) (hi : i+8 ≤ 128) :
    b.canRead (addr (low e+i)) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  exact h.read (ha.2.stackPerm _ (localByte ha hi (ForkDataRoot.byteIn (localFit ha hi) hj))).1

theorem stableWrite {b : Arm64.Memory} (h : Stable e b) (fit : Fits p 8)
    (safe : ∀ q, Within p 8 q → ¬image e q) (x : BitVec 64) :
    Stable e (b.write64 (addr p) x) :=
  ⟨fun q im => (read8_write64_outside b p fit x q (fun z => safe q z im)).trans (h.unchanged q im),
    fun q => (perm_write64 b _ q x).trans (h.perm q),
    fun q hz => isLazyFree_write64_false b _ q x (h.lazy q hz)⟩

def pairStore (b : Arm64.Memory) (p : Nat) (x y : BitVec 64) :=
  (b.write64 (addr p) x).write64 (addr (p+8)) y

theorem pairStable (ha : admitted e m a) {b : Arm64.Memory} (h : Stable e b)
    (hi : i+16 ≤ 128) (x y : BitVec 64) : Stable e (pairStore b (low e+i) x y) := by
  have ok (j : Nat) (hj : j+8 ≤ 128) (q : Reference.Address) (hq : Within (low e+j) 8 q) :=
    (ha.2.stackApart q (localByte ha hj hq)).1
  exact stableWrite (stableWrite h (localFit ha (by omega : i+8 ≤ 128)) (ok i (by omega)) x)
    (localFit ha (i := i+8) hi) (ok _ hi) y

theorem wordEq {b c : Reference.Memory} (fit : Fits p 8)
    (same : ∀ q, Within p 8 q → b q = c q) : u64At b p = u64At c p :=
  GetMaxPayloadGasLimit.readLE_congr (fun _ hj => same _ (inside fit hj))

theorem pairResult (b : Arm64.Memory) (x y : BitVec 64) (fit : Fits p 16) :
    let c := pairStore b p x y
    u64At c.read8 p = x.toNat ∧ u64At c.read8 (p+8) = y.toNat ∧
      ∀ q, ¬Within p 16 q → c.read8 q = b.read8 q := by
  have h1 : Fits p 8 := by unfold Fits at *;omega
  have h2 : Fits (p+8) 8 := fit
  have same := read8_write64_outside (b.write64 (addr p) x) _ h2 y
  refine ⟨(wordEq h1 ?_).trans (readLE_write64 b p x h1),readLE_write64 _ _ _ h2,?_⟩
  · intro q hq;exact same q (by unfold Within at *;omega)
  · intro q hq
    exact (same q (by unfold Within at *;omega)).trans
      (read8_write64_outside b _ h1 x q (by unfold Within at *;omega))

theorem readWord {b : Arm64.Memory} {x : BitVec 64} (h : u64At b.read8 p = x.toNat) :
    b.read64 (addr p) = x :=
  BitVec.eq_of_toNat_eq ((read64_toNat_eq_u64At b b.read8 (fun _ => rfl) p).trans h)

theorem exec_stp_pre_29_30 (svc : Arm64.State → Arm64.State) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcw0 : s.mem.canWrite (s.sp + off) 8 = true)
    (hcw1 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) s =
      ((s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 (.gpr 29#5))).write64
        (s.sp + off + 8#64) (s.readReg64 (.gpr 30#5)))).writeReg64 .sp (s.sp + off)).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp off) = (s.sp + off, some (.sp, s.sp + off)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw0, hcw1, Bool.and_self, Arm64.Memory.writeSized]

theorem exec_add_add_0 (svc : Arm64.State → Arm64.State) (rd rn : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.addSubImm .W64 .ADD rd rn 0#12 false) s =
      (s.writeReg64 rd (s.readReg64 rn)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]

theorem exec_ldp_post_29_30 (svc : Arm64.State → Arm64.State) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcr0 : s.mem.canRead s.sp 8 = true)
    (hcr1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) s =
      ((((s.writeReg64 (.gpr 29#5) (s.mem.read64 s.sp)).writeReg64 (.gpr 30#5)
        (s.mem.read64 (s.sp + 8#64))).writeReg64 .sp (s.sp + off)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PostIndex .sp off) = (s.sp, some (.sp, s.sp + off)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr0, hcr1, Bool.and_self, Arm64.Memory.readSized, State.writeReg]
  rfl


theorem addSP (prog : Program) (s : State) (d : Nat) (off : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .ADD (r d) .sp off false) s =
      (put s d (s.sp + off.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,addWithCarry64_false_res]

theorem move (prog : Program) (s : State) (d b : Nat) :
    prog.evalInst (mv d b) s = (put s d (get s b)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,mv,State.readReg,State.writeReg,evalLogical,shiftVal,shift64]

end Lantern.ARM64.ComputeCommittee
