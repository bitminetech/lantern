import LanternProofs.RISCV64.SeenFindKey.Exit

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenFindKey

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenProbe
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

def publishLog (e : Env) (a : Args) := [writeLog e 140 a.out,quiet e 142,quiet e 144]
def emptyLog (e : Env) (a : Args) := quiet e 134 :: quiet e 136 :: publishLog e a
def foundLog (e : Env) (a : Args) := quiet e 138 :: publishLog e a

theorem publishWord (ha : admitted e m a) (h : Ready e a.preset 140 u s)
    (p val : Nat) (ptr : s.reg 12 + addr 0 = addr p) (value : s.reg 13 = addr val)
    (hf : Fits p 8) (hal : p % 8 = 0) (ram : RAMWindow (addr p) 8) (hv : val < 2^64)
    (allow : ∀ q, Within p 8 q → Writable .find a q) :
    let post := store64Mem s.mem (addr p) (addr val)
    let dest := { cpuAdvance s 2 with mem := post }
    ∃ v, Fragment e u s v dest (writeLog e 140 p) ∧ Ready e a.preset 142 v dest ∧
      Write s.mem p val post := by
  intro post dest
  have aligned : (addr p).toNat % 8 = 0 := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64)]
    exact hal
  have rt : Retired e.canRead u s 2 i140 :=
    retire140 u s h.agree h.board (ptr.symm ▸ ram) (ptr.symm ▸ aligned)
  have cpu : cpuStep s i140 = dest := by
    change { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 12 + addr 0) (s.reg 13) } = _
    rw [ptr,value]
  have obs : (⟨s.pc,s.reg 2,accesses s i140,none⟩ : Event) = writeLog e 140 p :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 8]) ptr,rfl⟩
  have frame : ∀ q, ¬Within p 8 q → post q = s.mem q := store64Mem_outside _ _ _ hf
  have code : Placed a.preset e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have := len a.preset
      have hw := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun w => ha.2.1.dataApart _ (allow _ w) hi)).trans (h.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec16 h (by decide) (by cases a.preset <;> decide) _
    (by cases a.preset <;> decide) (decode140 _ _ h.board) rt rfl cpu obs (j := 142)
    (advanceAt (s := s) (i := 140) h.pc 2) code h.saved
  exact ⟨v,frag,rdy,⟨hv,(u64At_store64Mem _ _ _ hf).trans (Nat.mod_eq_of_lt hv)⟩,frame⟩

theorem emitResult (he : Entry .find m a) (ha : admitted e m a) (H : Ready e a.preset 140 u s)
    (mem : s.mem = m) (out : s.reg 12 = addr a.out)
    (value : s.reg 13 = addr n) (bound : n < 2^64) (eq : lookup m a = n) :
    Runs e m a u s (publishLog e a) := by
  obtain ⟨u142,f140,H142,w⟩ := publishWord ha H a.out n (by rw [out,show addr 0 = 0#64 from rfl,BitVec.add_zero]) value
    (he.output rfl).1 (he.output rfl).2.1 ha.2.2.2.2 bound (fun _ => id)
  let s142 := { cpuAdvance s 2 with mem := store64Mem s.mem (addr a.out) (addr n) }
  obtain ⟨u144,f142,H144⟩ := setShort (s := s142) H142 (by decide)
    (by cases a.preset <;> decide) i142 (by cases a.preset <;> decide) (decode142 _ _ H142.board)
    (retire142 _ _ H142.agree H142.board) rfl 10 (addr 0) (by decide) (rfl)
    (ev := quiet e 142) (Event.mk.injEq .. |>.mpr ⟨H142.pc,H142.sp,rfl,rfl⟩)
  let s144 := cpuPut (cpuAdvance s142 2) 10 (addr 0)
  have ok : Post .find m a (s144.reg 10).toNat s144.mem := by
    have status : s144.reg 10 = addr 0 := by simp (config := {decide := true}) only [s144,putSelf]
    rw [status]
    have wr : Write s.mem a.out n s144.mem := w
    rw [mem] at wr
    refine ⟨⟨rfl,?_⟩,wr.frame⟩
    change HoldsU64 _ _ (lookup m a)
    rw [eq];exact wr.holds
  exact f140.pre (f142.pre (close ha H144 ok))

theorem emptyRun (he : Entry .find m a) (ha : admitted e m a) {s134 : CPU}
    (b : Row e a m h 134 u s134) (eq : lookup m a = 0) :
    Runs e m a u s134 (emptyLog e a) := by
  have H134 := b.live
  obtain ⟨u136,f134,H136⟩ := setShort (s := s134) H134 (by decide)
    (by cases a.preset <;> decide) i134 (by cases a.preset <;> decide) (decode134 _ _ H134.board)
    (retire134 _ _ H134.agree H134.board) rfl 13 (addr 0) (by decide) (rfl)
    (ev := quiet e 134) (Event.mk.injEq .. |>.mpr ⟨H134.pc,H134.sp,rfl,rfl⟩)
  let s136 := cpuPut (cpuAdvance s134 2) 13 (addr 0)
  have target : cpuStep s136 i136 = {s136 with pc := pcAt e 140} := by
    change ({s136 with pc := s136.pc + (4#64)} : CPU) = _
    rw [show s136.pc = pcAt e 136 from H136.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨w,f136,H'⟩ := shortBranch H136 (by decide) (by cases a.preset <;> decide)
    i136 (by cases a.preset <;> decide) (decode136 _ _ H136.board)
    (retire136 _ _ H136.agree H136.board (H136.even (by decide) (by cases a.preset <;> decide)))
    rfl 140 target rfl
  have out : s136.reg 12 = addr a.out := by simp (config := {decide := true}) only [s136,putOther,b.out]
  have val : s136.reg 13 = addr 0 := by simp (config := {decide := true}) only [s136,putSelf]
  have run := emitResult he ha H' b.mem out val (by decide) eq
  exact f134.pre (f136.pre (run))

theorem foundRun (he : Entry .find m a) (ha : admitted e m a) {s138 : CPU}
    (b : Row e a m h 138 u s138) (eq : lookup m a = 1) :
    Runs e m a u s138 (foundLog e a) := by
  have H138 := b.live
  obtain ⟨u140,f138,H140⟩ := setShort (s := s138) H138 (by decide)
    (by cases a.preset <;> decide) i138 (by cases a.preset <;> decide) (decode138 _ _ H138.board)
    (retire138 _ _ H138.agree H138.board) rfl 13 (addr 1) (by decide) (rfl)
    (ev := quiet e 138) (Event.mk.injEq .. |>.mpr ⟨H138.pc,H138.sp,rfl,rfl⟩)
  let s140 := cpuPut (cpuAdvance s138 2) 13 (addr 1)
  have out : s140.reg 12 = addr a.out := by simp (config := {decide := true}) only [s140,putOther,b.out]
  have val : s140.reg 13 = addr 1 := by simp (config := {decide := true}) only [s140,putSelf]
  have run := emitResult he ha H140 b.mem out val (by decide) eq
  exact f138.pre (run)

end Lantern.Proofs.RISCV64.SeenFindKey
