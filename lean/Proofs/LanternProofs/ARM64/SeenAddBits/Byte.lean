import LanternProofs.ARM64.SeenAddBits.Bounds

namespace Lantern.ARM64.SeenAddBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBits
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}

theorem codeAfterByte {e : Env} {p : Preset} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 1) (v : BitVec 8) (apart : ∀ p, Within out 1 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write8 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 4 * (words p).size := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 1 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 4 * (words p).size := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write8_ne _ v (by intro eq;apply hout;rw [eq];exact inRange (b:=out) (n:=1) (i:=0) hf (by decide))]
  · rwa [perm_write8]
  · exact isLazyFree_write8_false _ _ _ _ hl

theorem bytePerm {b : Arm64.Memory} {a : Args} (p : BitVec 64) (v : BitVec 8)
    (read : ∀ q, Readable a q → b.canRead q 1 = true)
    (write : ∀ q, Writable a q → b.canWrite q 1 = true) :
    (∀ q, Readable a q → (b.write8 p v).canRead q 1 = true) ∧
    (∀ q, Writable a q → (b.write8 p v).canWrite q 1 = true) := by
  constructor
  · intro q hq
    have hp := read q hq
    simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write8] at hp ⊢
    exact ⟨hp.1,isLazyFree_write8_false _ _ _ _ hp.2⟩
  · intro q hq
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write8] using write q hq


def octetLog (e : Env) (i : Nat) (w : Bool) (p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨w,addr p,1⟩],none⟩



theorem loadOctet (p : Program) (s : State) (dst base : Nat)
    (hc : s.mem.canRead (get s base + get s 8) 1 = true) :
    p.evalInst (.ldr .W32 .B8 false (r dst) (.RegOffset (r base) (r 8) .UXTX 0)) s =
      (put s dst ((s.mem.read8 (get s base + get s 8)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + s.readReg64 (.gpr 8#5)) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg,extendVal]
  <;> rfl


theorem writeOctet (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 7 + get s 8) 1 = true) :
    p.evalInst (.str .B8 (r 10) (.RegOffset (r 7) (r 8) .UXTX 0)) s =
      (s.setMem (s.mem.write8 (get s 7 + get s 8) ((get s 10).setWidth 8))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 7#5) + s.readReg64 (.gpr 8#5)) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc,extendVal]
  <;> rfl

theorem fetchByte (he : Entry m a) (ha : admitted e m a) (hi : i < span a)
    (b : Cursor e m a i s 30) :
    ∃ t, Cursor e m a i t 31 ∧ (get t 10).setWidth 8 = payload m a i ∧
      Fragment e s t (octetLog e 30 false (a.bits+i)) := by
  have H := b.live
  have eq : get s 3 + get s 8 = addr (a.bits+i) := by rw [b.bits,b.num,← BitVec.ofNat_add]
  let t := (put s 10 ((s.mem.read8 (addr (a.bits+i))).zeroExtend 64)).advancePC
  refine ⟨t,⟨H.putNext _ _ (by decide),b.progress,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [t,getNext,getPutOther,b.ptr,b.num,b.lim,b.bits]
  · simp (config := {decide := true}) [t,getNext,getPutSame,b.progress.read he hi]
  · apply one (op := .ldr .W32 .B8 false (r 10) (.RegOffset (r 3) (r 8) .UXTX 0)) ha.1
      (op _ ⟨30,by decide⟩) H.code H.run H.pc rfl rfl
    · rw [loadOctet _ _ _ _ (eq.symm ▸ H.read _ (he.bitsByte hi)),eq]
    · refine Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,?_,rfl⟩
      apply congrArg (fun p => [DataAccess.mk false p 1])
      simp [evalAddrMode,extendVal,State.readReg]
      exact eq

end Lantern.ARM64.SeenAddBits
