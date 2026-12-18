import LanternProofs.RISCV64.ProduceSlashed.Decode1
import LanternProofs.RISCV64.ProduceSlashed.Decode2
import LanternProofs.RISCV64.ProduceSlashed.Decode0

noncomputable section
namespace Lantern.Proofs.RISCV64.ProduceSlashed

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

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

abbrev top (e : Env) := (e.cpu.reg 2#5).toNat
abbrev bottom (e : Env) := top e - 96
abbrev low (e : Env) := addr (bottom e)
abbrev slot (e : Env) (n : Nat) := addr (bottom e + n)

theorem lowEq {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a) :
    low e = e.cpu.reg 2#5 - 96 := by
  have room : 0x80000000 + 96 ≤ (e.cpu.reg 2#5).toNat := ha.2.1.stackRAM.1
  have limit := (e.cpu.reg 2#5).isLt
  apply BitVec.eq_of_toNat_eq
  change (bottom e) % 2^64 = (e.cpu.reg 2#5 - 96).toNat
  unfold bottom top
  rw [Nat.mod_eq_of_lt (by omega)]
  bv_omega

theorem slotFits {e : Env} {n : Nat} (hf : n+8 ≤ 96) : Fits (bottom e+n) 8 := by
  have limit := (e.cpu.reg 2#5).isLt
  unfold Fits bottom top
  omega

theorem withinSlot {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {n : Nat} (hn : n+8 ≤ 96) {q : Addr} (inside : Within (bottom e+n) 8 q) : stack e q := by
  have room : 0x80000000 + 96 ≤ (e.cpu.reg 2#5).toNat := ha.2.1.stackRAM.1
  unfold stack
  rw [ha.2.1.stackBound]
  unfold Within at inside
  change bottom e ≤ q.toNat ∧ q.toNat < top e
  change (e.cpu.reg 2#5).toNat - 96 ≤ q.toNat ∧ q.toNat < (e.cpu.reg 2#5).toNat
  change (e.cpu.reg 2#5).toNat - 96 + n ≤ q.toNat ∧ q.toNat < (e.cpu.reg 2#5).toNat - 96 + n + 8 at inside
  omega

theorem slotByte {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {n j : Nat} (hn : n+8 ≤ 96) (hj : j<8) : stack e (slot e n+addr j) :=
  withinSlot ha hn (addr_within_sub (slotFits hn) (off := 0) (by decide) hj)

theorem slotGeom {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {n : Nat} (hn : n+8 ≤ 96) (hal : n % 8 = 0) :
    RAMWindow (slot e n) 8 ∧ (slot e n).toNat % 8 = 0 ∧ canReadSpan e.canRead (slot e n) 8 = true := by
  have room : 0x80000000 + 96 ≤ (e.cpu.reg 2#5).toNat := ha.2.1.stackRAM.1
  have al : (e.cpu.reg 2#5).toNat % 16 = 0 := ha.2.1.spAligned
  have can (j : Nat) (hj : j < 8) := (ha.2.1.stackPerm _ (slotByte ha hn hj)).1
  exact ⟨ramOfWord _ (slotFits hn) (fun j hj => ha.1.readableRAM _ (can j hj)),
    addrAligned (slotFits hn) (by unfold bottom top; omega), bytePermissions can⟩

theorem slotAddress (e : Env) (n : Nat) : low e + addr n = slot e n := by
  exact (BitVec.ofNat_add _ _).symm

def saveReg (n : Nat) : Reg := if n = 0 then 1 else if n = 1 then 9 else BitVec.ofNat 5 (16+n)

def FrameMem (e : Env) (n : Nat) (mem : Lantern.Reference.Memory) : Prop :=
  (∀ q, ¬stack e q → mem q = e.cpu.mem q) ∧
  (∀ k < n, read64Mem mem (slot e (8*k)) = e.cpu.reg (saveReg k))

theorem readStored {mem : Lantern.Reference.Memory} (n : Nat) (v : Addr) (hf : Fits n 8) :
    read64Mem (store64Mem mem (addr n) v) (addr n) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ hf, u64At_store64Mem _ _ _ hf]

theorem readStoredOther (mem : Lantern.Reference.Memory) (base dst : Nat) (v : Addr)
    (hf : Fits base 8) (hd : Fits dst 8) (apart : base+8 ≤ dst ∨ dst+8 ≤ base) :
    read64Mem (store64Mem mem (addr base) v) (addr dst) = read64Mem mem (addr dst) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ hd, read64Mem_eq_u64At _ _ hd]
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro j hj
  apply store64Mem_outside _ _ _ hf
  change ¬ (base ≤ (addr (dst+j)).toNat ∧ (addr (dst+j)).toNat < base+8)
  unfold Fits at hd
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem FrameMem.push {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {mem : Lantern.Reference.Memory} {n : Nat} (hn : n < 11) (h : FrameMem e n mem) :
    FrameMem e (n+1) (store64Mem mem (slot e (8*n)) (e.cpu.reg (saveReg n))) := by
  have fit := slotFits (e := e) (n := 8*n) (by omega)
  refine ⟨fun q outside => (store64Mem_outside _ _ _ fit _ (fun hi => outside
    (withinSlot ha (n := 8*n) (by omega) hi))).trans (h.1 _ outside), ?_⟩
  intro k hk
  rcases (show k < n ∨ k = n by omega) with lt | rfl
  · rw [readStoredOther _ _ _ _ fit (slotFits (n := 8*k) (by omega)) (Or.inr (by omega)), h.2 _ lt]
  · exact readStored _ _ fit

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

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Record} {rs : List Record}

structure Ready (e : Env) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  pc : s.pc = e.base + addr i
  code : Placed e.canRead e.base s.mem
  agree : StateAgrees e.canRead u s
  board : ScalarBoard u

theorem Ready.even (h : Ready e i u s) (hi : i < 228) (ev : i%2 = 0) :
    s.pc.toNat % 2 = 0 := by
  rw [h.pc,pcNat h.code hi]
  have := h.code.aligned
  omega

def Segment (e : Env) (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (es : List Event) :=
  (∀ ⦃mf sf tail⦄, Walk e.canRead false v t mf sf tail →
    Walk e.canRead false u s mf sf (es++tail)) ∧ SystemRegistersAgree u v

theorem Segment.join {xs ys : List Event} (x : Segment e u s v t xs) (y : Segment e v t w r ys) :
    Segment e u s w r (xs++ys) := by
  refine ⟨?_,x.2.trans y.2⟩
  intro mf sf tail rest
  rw [List.append_assoc]
  exact x.1 (y.1 rest)

def row (e : Env) (i : Nat) (sp : Addr) (ds : List DataAccess) : Event :=
  ⟨e.base+addr i,sp,ds,none⟩
def quiet (e : Env) (i : Nat) := row e i (low e) []
def rwEvent (e : Env) (i : Nat) (wr : Bool) (p : Nat) := row e i (low e) [⟨wr,addr p,8⟩]
abbrev rd (e : Env) (i p : Nat) := rwEvent e i false p

theorem clean (ha : admitted e m a) {x : Lantern.Reference.Memory}
    (same : ∀ q, ¬stack e q → ¬Within a.out 8 q → x q = e.cpu.mem q) :
    Placed e.canRead e.base x := by
  have old : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ ha.2.1.placed
  refine ⟨old.window,old.aligned,fun j hj => ?_,old.mapped⟩
  have q : image e (e.base+addr j) := by
    unfold image Within
    rw [ha.1.size,pcNat old hj];omega
  exact (same _ (fun hs => (ha.2.1.stackApart _ hs).1 q)
    (fun hw => ha.2.1.dataApart _ hw q)).trans (old.loaded j hj)

theorem execute (h : Ready e i u s) (even : i%2 = 0) (lim : i+4 ≤ 228)
    (ins : instruction) (wide : isRVC (half i) = false) (dec : Dec32 u i ins)
    (rt : Retired e.canRead u s 4 ins) (nr : instRet ins = false) (nc : instCall ins = false)
    (eq : cpuStep s ins = t) (pc : t.pc = e.base + addr j) (code : Placed e.canRead e.base t.mem)
    {ev : Event} (obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ev) :
    ∃ v, Ready e j v t ∧ Segment e u s v t [ev] := by
  obtain ⟨v,ret,bd,ag,sys⟩ := rt
  rw [eq] at ag
  have step := step32 h.agree h.board h.code i even lim h.pc ins wide dec ret
  refine ⟨v,⟨pc,code,ag,bd⟩,?_,sys⟩
  intro mf sf tail rest
  have same : stepEvent false s ins = ev := by simp only [stepEvent,nc,ite_false,Bool.false_eq_true];exact obs
  rw [← same]
  refine .step (Or.inr nr) step eq.symm ag ?_
  simp only [stepDepth,nc,ite_false,Bool.false_eq_true];exact rest

theorem putStep (h : Ready e i u s) (even : i%2 = 0) (lim : i+4 ≤ 228)
    (ins : instruction) (wide : isRVC (half i) = false) (dec : Dec32 u i ins)
    (rt : Retired e.canRead u s 4 ins) (nr : instRet ins = false) (nc : instCall ins = false)
    (d : Reg) (value : Addr) (eq : cpuStep s ins = cpuPut (cpuAdvance s 4) d value)
    (nd : accesses s ins = []) :
    ∃ v, Ready e (i+4) v (cpuPut (cpuAdvance s 4) d value) ∧
      Segment e u s v (cpuPut (cpuAdvance s 4) d value) [row e i (s.reg 2) []] :=
  execute (j := i+4) h even lim ins wide dec rt nr nc eq (by rw [cpuPut_pc];exact advanceAt h.pc 4) (by rw [cpuPut_mem];exact h.code)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,rfl,nd,rfl⟩)

theorem transfer (h : Ready e i u s) (even : i%2 = 0) (lim : i+4 ≤ 228)
    (ins : instruction) (wide : isRVC (half i) = false) (dec : Dec32 u i ins)
    (rt : Retired e.canRead u s 4 ins) (nr : instRet ins = false) (nc : instCall ins = false)
    (eq : cpuStep s ins = {s with pc := e.base+addr j}) (nd : accesses s ins = [])
    (sp : s.reg 2 = low e) :
    ∃ v, Ready e j v {s with pc := e.base+addr j} ∧
      Segment e u s v {s with pc := e.base+addr j} [quiet e i] :=
  execute h even lim ins wide dec rt nr nc eq rfl h.code
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,nd,rfl⟩)

end Lantern.Proofs.RISCV64.ProduceSlashed
