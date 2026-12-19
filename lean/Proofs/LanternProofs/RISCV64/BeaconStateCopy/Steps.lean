import LanternProofs.RISCV64.lantern_validator_room.Retire
import LanternProofs.RISCV64.BeaconStateCopy.Decode1
import LanternProofs.RISCV64.BeaconStateCopy.Decode2
import LanternProofs.RISCV64.BeaconStateCopy.Decode3
import LanternProofs.RISCV64.BeaconStateCopy.Decode4
import LanternProofs.RISCV64.BeaconStateCopy.Decode5
import LanternProofs.RISCV64.BeaconStateCopy.Decode6
import LanternProofs.RISCV64.BeaconStateCopy.Decode7
import LanternProofs.RISCV64.BeaconStateCopy.Decode8
import LanternProofs.RISCV64.BeaconStateCopy.Decode9
import LanternProofs.RISCV64.BeaconStateCopy.Wide
import LanternProofs.RISCV64.BeaconStateCopy.Decode0

noncomputable section
namespace Lantern.Proofs.RISCV64.BeaconStateCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



theorem ramOfWord (a : Nat) (hf : Fits a 8) (h : ∀ j < 8, RAMWindow (addr a + addr j) 1) :
    RAMWindow (addr a) 8 := by
  have lo := h 0 (by decide)
  have hi := h 7 (by decide)
  have hh : (addr a + addr 7).toNat = (addr a).toNat + 7 := by
    unfold Fits at hf
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · simpa only [BitVec.add_zero] using lo.1
  · have hhi := hi.2
    rw [hh] at hhi
    omega

theorem addrAligned {base : Nat} (hf : Fits base 8) (ha : base % 8 = 0) : (addr base).toNat % 8 = 0 := by
  unfold Fits at hf
  change (BitVec.ofNat 64 base).toNat % 8 = 0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2^64)]
  exact ha

theorem advanceAt {s : CPU} {base : Addr} {i : Nat} (h : s.pc = base + addr i) (n : Nat) :
    (cpuAdvance s n).pc = base + addr (i + n) := by rw [cpuAdvance_pc, h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem putOther (s : CPU) (bytes : Nat) (rd r : Reg) (v : Addr) (h : r ≠ rd) :
    (cpuPut (cpuAdvance s bytes) rd v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr : r = 0
  · subst r; rfl
  · have hz : r ≠ 0#5 := hr
    simp [hz, h]

theorem putSelf (s : CPU) (bytes : Nat) (rd : Reg) (v : Addr) (h : rd ≠ 0) :
    (cpuPut (cpuAdvance s bytes) rd v).reg rd = v := by
  have hz : rd ≠ 0#5 := h
  rw [cpuPut_reg]
  simp [hz]

def pcAt (e : Env) (i : Nat) : Addr := e.base + addr i
variable {canRead : Addr → Nat → Bool}

private theorem retire_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexec, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at ht
  have he := (EStateM.Result.ok.inj ht).2
  exact he.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)


def Retired (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) (bytes : Nat) (i : instruction) : Prop :=
  ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
    StateAgrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

private theorem retireBranchAux {m : SailMachine} {s : CPU} (h : StateAgrees canRead m s)
    (b : ScalarBoard m) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s 4).pc) target
         else setNextPC m (cpuAdvance s 4).pc))
    (hcpu : cpuStep s i = { s with pc := if cond then target else (cpuAdvance s 4).pc }) :
    Retired canRead m s 4 i := by
  obtain ⟨m', hret, hb, hag⟩ := retire_branch m s h b 4 i cond target hexec
  refine ⟨m', hret, hb, hcpu.symm ▸ hag, ?_⟩
  cases cond
  · simp only [Bool.false_eq_true, ite_false] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret (SystemRegistersAgree.setNextPC m _)
  · simp only [ite_true] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))


theorem retireEnd (u : SailMachine) (s : CPU) (h : StateAgrees canRead u s) (b : ScalarBoard u)
    (hal : (s.reg 1).toNat % 2 = 0) : Retired canRead u s 4 return32 := by
  apply retireBranchAux h b _ true (s.reg 1)
  · have hex := run_JALR_zero (setNextPC u (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC u _))
      1 0 (cpuAdvance s 4).pc (lookup_setNextPC _ _) hal
    exact hex
  · change ({s with pc := s.reg 1 &&& ~~~(1#64)} : CPU) = _
    rw [lantern_store_size.evenMask _ hal];rfl

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Part} {rs : List Part}

structure Ready (e : Env) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = e.base + addr i
  code : Placed (reloc e.base a) e.canRead e.base s.mem
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

theorem Ready.even (h : Ready e a i u s) (hi : i < 400) (ev : i%2 = 0) :
    s.pc.toNat % 2 = 0 := by
  rw [h.pc,pcNat h.code hi]
  have := h.code.aligned
  omega

def Segment (e : Env) (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (es : List Event) :=
  (∀ ⦃mf sf tail⦄, SailWalk e.canRead v t mf sf tail →
    SailWalk e.canRead u s mf sf (es++tail)) ∧ SystemRegistersAgree u v

theorem Segment.join {xs ys : List Event} (x : Segment e u s v t xs) (y : Segment e v t w r ys) :
    Segment e u s w r (xs++ys) := by
  refine ⟨?_,x.2.trans y.2⟩
  intro mf sf tail rest
  rw [List.append_assoc]
  exact x.1 (y.1 rest)

abbrev low (e : Env) := e.cpu.reg 2

def row (e : Env) (i : Nat) (sp : Addr) (ds : List DataAccess) : Event :=
  ⟨e.base+addr i,sp,ds,none⟩
def quiet (e : Env) (i : Nat) := row e i (low e) []
def rwEvent (e : Env) (i : Nat) (wr : Bool) (p : Nat) := row e i (low e) [⟨wr,addr p,8⟩]
abbrev rd (e : Env) (i p : Nat) := rwEvent e i false p

theorem execute (h : Ready e a i u s) (even : i%2 = 0) (lim : i+4 ≤ 400)
    (ins : instruction) (wide : isRVC (half (reloc e.base a) i) = false) (dec : Dec32 (reloc e.base a) u i ins)
    (rt : Retired e.canRead u s 4 ins) (nr : isRetIns ins = false)
    (eq : cpuStep s ins = t) (pc : t.pc = e.base + addr j) (code : Placed (reloc e.base a) e.canRead e.base t.mem)
    {ev : Event} (obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ev) :
    ∃ v, Ready e a j v t ∧ Segment e u s v t [ev] := by
  obtain ⟨v,ret,bd,ag,sys⟩ := rt
  rw [eq] at ag
  have step := step32 h.agree h.board h.code i even lim h.pc ins wide dec ret
  refine ⟨v,⟨pc,code,ag,bd⟩,?_,sys⟩
  intro mf sf tail rest
  rw [← obs]
  exact .step nr step eq.symm ag rest

theorem putStep (h : Ready e a i u s) (even : i%2 = 0) (lim : i+4 ≤ 400)
    (ins : instruction) (wide : isRVC (half (reloc e.base a) i) = false) (dec : Dec32 (reloc e.base a) u i ins)
    (rt : Retired e.canRead u s 4 ins) (nr : isRetIns ins = false)
    (d : Reg) (value : Addr) (eq : cpuStep s ins = cpuPut (cpuAdvance s 4) d value)
    (nd : accesses s ins = []) :
    ∃ v, Ready e a (i+4) v (cpuPut (cpuAdvance s 4) d value) ∧
      Segment e u s v (cpuPut (cpuAdvance s 4) d value) [row e i (s.reg 2) []] :=
  execute (j := i+4) h even lim ins wide dec rt nr eq (by rw [cpuPut_pc];exact advanceAt h.pc 4) (by rw [cpuPut_mem];exact h.code)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,rfl,nd,rfl⟩)

theorem transfer (h : Ready e a i u s) (even : i%2 = 0) (lim : i+4 ≤ 400)
    (ins : instruction) (wide : isRVC (half (reloc e.base a) i) = false) (dec : Dec32 (reloc e.base a) u i ins)
    (rt : Retired e.canRead u s 4 ins) (nr : isRetIns ins = false)
    (eq : cpuStep s ins = {s with pc := e.base+addr j}) (nd : accesses s ins = [])
    (sp : s.reg 2 = low e) :
    ∃ v, Ready e a j v {s with pc := e.base+addr j} ∧
      Segment e u s v {s with pc := e.base+addr j} [quiet e i] :=
  execute h even lim ins wide dec rt nr eq rfl h.code
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,nd,rfl⟩)


private theorem exec_MUL (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp only [Functions.xlen, run_bind, run_readGpr m s hagree, run_writeGpr, run_pure, RETIRE_SUCCESS]


theorem retireTimes (h : Ready e a i u s) : Retired e.canRead u s 4 times :=
  lantern_validator_room.retireGpr h.agree h.board 4 _ 16 _
    (exec_MUL _ s (h.agree.regs.next _) 29 28 16 lantern_store_size.mulOp)

abbrev Keep (k : Reg) := k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 8 ∨ k = 9 ∨
  (18 ≤ k.toNat ∧ k.toNat ≤ 27)

abbrev Free (k : Reg) := k ≠ 0 ∧ ¬Keep k

structure Live (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a i u s
  held : ∀ k, Keep k → s.reg k = e.cpu.reg k
  memory : ∀ q, ¬Writable a q → s.mem q = m q

theorem Live.sp (h : Live e m a i u s) : s.reg 2 = low e := h.held 2 (Or.inr (Or.inl rfl))

theorem Live.put (h : Live e m a i u s) (d : Reg) (x : Addr) (ok : Free d) :
    ∀ k, Keep k → (cpuPut (cpuAdvance s 4) d x).reg k = e.cpu.reg k := by
  intro k hk
  exact (putOther _ _ _ _ _ (by intro eq;exact ok.2 (eq ▸ hk))).trans (h.held k hk)

theorem writeReg (h : Live e m a i u s) (even : i%2 = 0) (lim : i+4 ≤ 400)
    (ins : instruction) (wide : isRVC (half (reloc e.base a) i) = false) (dec : Dec32 (reloc e.base a) u i ins)
    (rt : Retired e.canRead u s 4 ins) (nr : isRetIns ins = false)
    (d : Reg) (ok : Free d) (x : Addr) (eq : cpuStep s ins = cpuPut (cpuAdvance s 4) d x)
    (nd : accesses s ins = []) :
    ∃ v t, Live e m a (i+4) v t ∧ Segment e u s v t [quiet e i] ∧
      t.reg d = x ∧ (∀ k, k ≠ d → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  obtain ⟨v,hv,seg⟩ := putStep h.ready even lim ins wide dec rt nr d x eq nd
  rw [h.sp] at seg
  exact ⟨_,_,⟨hv,h.put d x ok,by rw [cpuPut_mem];exact h.memory⟩,seg,
    putSelf _ _ _ _ ok.1,fun k hk => putOther _ _ _ _ _ hk,cpuPut_mem ..⟩

theorem jumpStep (h : Live e m a i u s) (even : i%2 = 0) (lim : i+4 ≤ 400)
    (ins : instruction) (wide : isRVC (half (reloc e.base a) i) = false) (dec : Dec32 (reloc e.base a) u i ins)
    (rt : Retired e.canRead u s 4 ins) (j : Nat)
    (nr : isRetIns ins = false)
    (eq : cpuStep s ins = {s with pc := e.base+addr j}) (nd : accesses s ins = []) :
    ∃ v t, Live e m a j v t ∧ Segment e u s v t [quiet e i] ∧
      (∀ k, t.reg k = s.reg k) ∧ t.mem = s.mem := by
  obtain ⟨v,hv,seg⟩ := transfer h.ready even lim ins wide dec rt nr eq nd h.sp
  exact ⟨_,_,⟨hv,h.held,h.memory⟩,seg,
    fun _ => rfl,rfl⟩

theorem loadWord (h : Live e m a i u s) (even : i%2 = 0) (lim : i+4 ≤ 400)
    (d base : Reg) (off : BitVec 12) (ok : Free d) (wide : isRVC (half (reloc e.base a) i) = false)
    (dec : Dec32 (reloc e.base a) u i (readAt d base off)) (loc : s.reg base + off.signExtend 64 = addr p)
    (win : RAMWindow (addr p) 8) (align : (addr p).toNat % 8 = 0)
    (can : canReadSpan e.canRead (addr p) 8 = true) (x : Addr)
    (word : read64Mem s.mem (addr p) = x) :
    ∃ v t, Live e m a (i+4) v t ∧ Segment e u s v t [rd e i p] ∧
      t.reg d = x ∧ (∀ k, k ≠ d → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  have rt : Retired e.canRead u s 4 (readAt d base off) :=
    lantern_validator_room.retire_load_8 u s h.ready.agree h.ready.board 4 base d off
      (loc.symm ▸ win) (loc.symm ▸ align) (loc.symm ▸ can)
  let t := cpuPut (cpuAdvance s 4) d x
  have eq : cpuStep s (readAt d base off) = t := by
    change cpuPut _ d (read64Mem s.mem (s.reg base + off.signExtend 64)) = _
    rw [loc,word]
  have pc : t.pc = e.base + addr (i+4) := by unfold t;rw [cpuPut_pc];exact advanceAt h.ready.pc 4
  have mem : t.mem = s.mem := cpuPut_mem ..
  obtain ⟨v,hv,w⟩ := execute h.ready even lim _ wide dec rt rfl eq pc
    (mem.symm ▸ h.ready.code) (ev := rd e i p)
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) loc,rfl⟩)
  exact ⟨_,_,⟨hv,h.put d x ok,mem.symm ▸ h.memory⟩,w,
    putSelf _ _ _ _ ok.1,fun k hk => putOther _ _ _ _ _ hk,mem⟩

theorem loadInput (ha : admitted e m a) (he : Entry m a) (h : Live e m a i u s)
    (even : i%2 = 0) (lim : i+4 ≤ 400) (d base : Reg) (off : BitVec 12) (ok : Free d)
    (wide : isRVC (half (reloc e.base a) i) = false) (dec : Dec32 (reloc e.base a) u i (readAt d base off))
    (sp : StateCopySize.Grant a.plan false p) (loc : s.reg base + off.signExtend 64 = addr p)
    (n : Nat) (word : u64At m p = n) :
    ∃ v t, Live e m a (i+4) v t ∧ Segment e u s v t [rd e i p] ∧
      t.reg d = addr n ∧ (∀ k, k ≠ d → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  have can (j : Nat) (hj : j < 8) := ha.2.1.readPerm _ (.inl (sp.byte hj))
  refine loadWord h even lim d base off ok wide dec loc
    (ramOfWord p sp.fits (fun j hj => ha.1.readableRAM _ (can j hj)))
    (addrAligned sp.fits sp.aligned) (bytePermissions can) (addr n) ?_
  rw [read64Mem_eq_ofNat_u64At _ _ sp.fits,show u64At s.mem p = u64At m p from
    Lantern.Reference.SaturatingSub.u64At_of_sameBytes (fun j hj => h.memory _
      (separate he (.inl (sp.inside _ (byteIn sp.fits hj))))),word]
theorem loadInputSpan (ha : admitted e m a) (he : Entry m a) (h : Live e m a i u s)
    (even : i%2 = 0) (lim : i+4 ≤ 400) (d base : Reg) (off : BitVec 12) (ok : Free d)
    (wide : isRVC (half (reloc e.base a) i) = false) (dec : Dec32 (reloc e.base a) u i (readAt d base off))
    (sp : Grant a false p 8) (al : p%8 = 0) (loc : s.reg base + off.signExtend 64 = addr p)
    (n : Nat) (word : u64At m p = n) :
    ∃ v t, Live e m a (i+4) v t ∧ Segment e u s v t [rd e i p] ∧
      t.reg d = addr n ∧ (∀ k, k ≠ d → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  have can (j : Nat) (hj : j < 8) := ha.2.1.readPerm (addr p + addr j) (sp.inside _ (by rw [← BitVec.ofNat_add];exact byteIn sp.fits hj))
  refine loadWord h even lim d base off ok wide dec loc
    (ramOfWord p sp.fits (fun j hj => ha.1.readableRAM _ (can j hj)))
    (addrAligned sp.fits al) (bytePermissions can) (addr n) ?_
  rw [read64Mem_eq_ofNat_u64At _ _ sp.fits,show u64At s.mem p = u64At m p from
    Lantern.Reference.SaturatingSub.u64At_of_sameBytes (fun j hj => h.memory _
      (separate he (sp.inside _ (byteIn sp.fits hj)))),word]


end Lantern.Proofs.RISCV64.BeaconStateCopy
