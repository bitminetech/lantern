import LanternProofs.ARM64.ShuffledPermutation.Buckets

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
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



open ShuffledIndex (candidate candidateValue position)
variable {x y j : Nat}
theorem subAddr {a b : Nat} (h : b ≤ a) : addr a - addr b = addr (a-b) := by
  have eq : addr a = addr (a-b) + addr b := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  rw [eq,BitVec.add_sub_cancel]


def firstLoad (e : Env) (a : Args) (k : Nat) := [ev e 70 (rd (slot a k) 8),ev e 71,ev e 72]
theorem loadIndex (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 70 n j)
    (hk : k < n) (ix : get s 9 = addr k) (pv : get s 25 = addr p)
    (lt : x < n) (val : u64At s.mem.read8 (slot a k) = x) :
    ∃ t, Round e m a t 73 n j ∧ Segment e s t (firstLoad e a k) ∧
      get t 10 = addr x ∧ get t 11 = addr (p+n-x) ∧
      get t 9 = addr k ∧ get t 25 = addr p ∧ t.mem = s.mem := by
  have loc := elemLoc s h.base ix
  have perm : s.mem.canRead (addr (slot a k)) 8 = true :=
    canRead8_of_canRead1 _ _ (fun _ hj => h.stable.read
      (ha.2.writePerm _ (.inr (l.slotRange hk (ForkDataRoot.byteIn (l.slotFit hk) hj)))).1)
  have word : s.mem.read64 (addr (slot a k)) = addr x := by
    apply BitVec.eq_of_toNat_eq
    have := l.limit
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨u,hu,p70,x70,r70,m70⟩ := h.write ha (by decide)
    (op := .ldr .W64 .X64 false (r 10) element) rfl rfl rfl 10 (by decide) (addr x) (by
      simp only [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
        AddrMode.baseReg,loc,MemWidth.bytes,perm,Bool.not_true,Bool.false_eq_true,ite_false,
        Arm64.Memory.readSized,word]
      rfl) _ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,
        congrArg (fun p => [DataAccess.mk false p 8]) (congrArg Prod.fst loc),rfl⟩)
  obtain ⟨w,hw,p71,x71,r71,m71⟩ := hu.write ha (by decide)
    (op := regOp .ADD (r 11) (r 25) (r 19)) rfl rfl rfl 11 (by decide) (addr (p+n)) (by
      rw [addRegStep,r70 _ (by decide) (by decide),pv,hu.args.count,← BitVec.ofNat_add])
    [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  obtain ⟨t,ht,p72,x72,r72,m72⟩ := hw.write ha (by decide)
    (op := regOp .SUB (r 11) (r 11) (r 10)) rfl rfl rfl 11 (by decide) (addr (p+n-x)) (by
      rw [subRegStep,x71,r71 _ (by decide) (by decide),x70,subAddr (by omega)])
    [] (Event.mk.injEq .. |>.mpr ⟨hw.pc,hw.sp,rfl,rfl⟩)
  have same (d) (hd : d = 9 ∨ d = 25) : get t d = get s d := by
    rw [r72 _ (by omega) (by omega),r71 _ (by omega) (by omega),r70 _ (by omega) (by omega)]
  exact ⟨_,ht,(p70.join p71).join p72,by rw [r72 _ (by decide) (by decide),r71 _ (by decide) (by decide),x70],
    x72,(same _ (by decide)).trans ix,(same _ (by decide)).trans pv,by rw [m72,m71,m70]⟩

def flipEvents (e : Env) (z n : Nat) :=
  [ev e 73,ev e 74] ++ if z < n then [] else [ev e 75]

theorem flipStep (ha : admitted e m a) (h : Round e m a s 73 n j)
    (lt : x < n) (bound : n ≤ 2^40) (hp : p < n) (v : get s 11 = addr (p+n-x)) :
    ∃ t, Round e m a t 76 n j ∧ Segment e s t (flipEvents e (p+n-x) n) ∧
      get t 11 = addr (candidate x n p) ∧ t.mem = s.mem ∧
      ∀ d, d = 9 ∨ d = 10 ∨ d = 25 → get t d = get s d := by
  obtain ⟨u,hu,path,mem,regs⟩ := compareBranch ha h.toReady (by decide)
    (cmp 11 19) rfl rfl rfl (x := p+n-x) (y := n) (by omega) (by omega)
    (by rw [← v,← h.args.count];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) .CC 8 76 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if p+n-x < n then 76 else 75)
    (.inr (.inl ⟨rfl,fun lt => ite_eq_left lt,fun ge => ite_eq_right (by omega)⟩))
  have mid := h.carry hu mem (fun k _ _ _ => regs k)
  have eq := (regs 11).trans v
  rw [candidateValue lt hp,flipEvents]
  by_cases small : p+n-x < n
  · rw [ite_eq_left small] at mid ⊢
    rw [ite_eq_left small]
    exact ⟨u,mid,path,eq,mem,fun d _ => regs d⟩
  · rw [ite_eq_right small] at mid ⊢
    rw [ite_eq_right small]
    obtain ⟨t,ht,p75,x75,r75,m75⟩ := mid.write ha (by decide)
      (op := regOp .SUB (r 11) (r 11) (r 19)) rfl rfl rfl 11 (by decide) (addr (p+n-x-n)) (by
        rw [subRegStep,eq,mid.args.count,subAddr (by omega)])
      [] (Event.mk.injEq .. |>.mpr ⟨mid.pc,mid.sp,rfl,rfl⟩)
    exact ⟨_,ht,path.join p75,x75,m75.trans mem,fun d hd => (r75 d (by omega) (by omega)).trans (regs d)⟩

theorem larger (ha : admitted e m a) (h : Round e m a s 76 n j)
    (hx : x < 2^64) (hy : y < 2^64) (ix : get s 10 = addr x) (v : get s 11 = addr y) :
    ∃ t, Round e m a t 78 n j ∧ Segment e s t [ev e 76,ev e 77] ∧
      get t 12 = addr (max x y) ∧ get t 11 = addr y ∧ t.mem = s.mem ∧
      ∀ d, d = 9 ∨ d = 10 ∨ d = 25 → get t d = get s d := by
  let flags := (AddWithCarry64 (addr x) (~~~addr y) true).2
  let u := (s.setPState flags).advancePC
  have ready : Ready e 77 u := ⟨forward (s := s.setPState flags) h.pc,h.running,h.sp,h.fp,h.saved,h.stable⟩
  have hu : Round e m a u 77 n j := h.carry ready rfl (fun _ _ _ _ => rfl)
  have cmpCPU : e.prog.evalInst (cmp 10 11) s = u := by
    unfold u flags;rw [← ix,← v];exact cmpStep _ _ _ _
  have path := one ha h.toReady (by decide) (op := cmp 10 11) rfl rfl rfl cmpCPU []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have choose : ConditionHolds .HI u.pstate = decide (y < x) := by
    change ConditionHolds .HI flags = _
    unfold flags
    rw [higher,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hx]
  obtain ⟨t,ht,p39,x39,r39,m39⟩ := hu.write ha (by decide)
    (op := .condSelect .W64 .CSEL (r 12) (r 10) (r 11) .HI) rfl rfl rfl 12 (by decide)
    (addr (max x y)) (by
      change (put u 12 (if ConditionHolds .HI u.pstate then get u 10 else get u 11)).advancePC = _
      rw [choose,show get u 10 = addr x from ix,show get u 11 = addr y from v]
      by_cases lt : y < x
      · rw [decide_eq_true lt,ite_eq_left rfl,Nat.max_eq_left (by omega)]
      · rw [decide_eq_false lt,ite_eq_right (by decide),Nat.max_eq_right (by omega)])
    [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  exact ⟨_,ht,path.join p39,x39,(r39 11 (by decide) (by decide)).trans v,m39,
    fun d hd => r39 d (by omega) (by omega)⟩


end Lantern.ARM64.ShuffledPermutation
