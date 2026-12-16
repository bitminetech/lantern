import LanternProofs.RISCV64.PtcVote.Replay

noncomputable section
namespace Lantern.Proofs.RISCV64.PtcVote

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}


open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open Lantern.Reference.ProduceCopyBits (octetIndex bitIndex)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args}

theorem close (ha : admitted e m a) (h : Ready e a.preset (off a.preset 140) u s)
    (ok : Post m a (s.reg 10).toNat s.mem) :
    Runs e m a u s [quiet e (off a.preset 140)] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code _ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) h.pc (by cases a.preset <;> decide) i140
    (by cases a.preset <;> decide) (decode140 _ _ h.board) rt
  let final : Final := ⟨v,cpuStep s i140⟩
  have obs : (⟨s.pc,s.reg 2,accesses s i140,none⟩ : Event) = quiet e (off a.preset 140) := by
    rw [h.pc,h.sp];rfl
  refine ⟨final,?_,⟨?_,?_⟩,sys,ok⟩
  · rw [← obs]
    exact .last rfl step rfl ag
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,h.unchanged 1 (by decide)]
  · intro r hr
    apply h.unchanged
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨l,hl⟩

theorem address (hk : k < 4) (ptr : s.reg 7 = addr (a.node + i/8)) :
    s.reg 7 + (BitVec.ofNat 12 (disp a.preset k)).signExtend 64 = addr (loc a k i) := by
  have ext : (BitVec.ofNat 12 (disp a.preset k)).signExtend 64 = addr (disp a.preset k) := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> cases a.preset <;> decide
  rw [ptr,ext,disp,sizeLimit,← BitVec.ofNat_add,loc,base,span]
  congr 1;omega

theorem loadByte (he : Entry m a) (ha : admitted e m a) (hi : i < size a) (hk : k < 4)
    (h : Ready e a.preset j u s) (ptr : s.reg 7 = addr (a.node + i/8))
    (even : j%2 = 0) (lim : j+4 ≤ length a.preset)
    (wide : isRVC (half a.preset j) = false) (dec : Dec32 a.preset u j (octet (disp a.preset k))) :
    let t := cpuPut (cpuAdvance s 4) 30 ((s.mem (addr (loc a k i))).zeroExtend 64)
    ∃ v, Fragment e u s v t (rb e j (loc a k i)) ∧ Ready e a.preset (j+4) v t := by
  have eq := address hk ptr
  let imm := BitVec.ofNat 12 (disp a.preset k)
  have perm := ha.2.1.readPerm _ (.inr (nodeField (field he hi hk).1))
  have win : RAMWindow (s.reg 7 + imm.signExtend 64) 1 := eq.symm ▸ ha.1.readableRAM _ perm
  have permit : canReadSpan e.canRead (s.reg 7 + imm.signExtend 64) 1 = true := by
    rw [eq];simp [canReadSpan,perm]
  have run := execute_LOAD1_RAM (setNextPC u (cpuAdvance s 4).pc) s 7 30 imm true
    (h.board.of_system (SystemRegistersAgree.setNextPC u _)) (h.agree.regs.next _)
    (h.agree.ram.of_mem_eq rfl) win permit
  obtain ⟨w,rt,bd,ag,sys⟩ := retireGpr h.agree h.board 4 (octet (disp a.preset k)) 30 _ run
  have rd : Retired e.canRead u s 4 (octet (disp a.preset k)) := ⟨w,rt,bd,ag,sys⟩
  apply setReg h even lim _ wide dec rd rfl 30 _ (by decide)
  · change cpuPut (cpuAdvance s 4) 30 ((s.mem (s.reg 7 + imm.signExtend 64)).zeroExtend 64) = _
    rw [eq]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk false x 1]) eq,rfl⟩

theorem storeByte (he : Entry m a) (ha : admitted e m a) (hi : i < size a) (hk : k < 4)
    (h : Ready e a.preset j u s) (ptr : s.reg 7 = addr (a.node + i/8))
    (b : Bool) (val : (s.reg 30).setWidth 8 = replace b i (s.mem (addr (loc a k i))))
    (even : j%2 = 0) (lim : j+4 ≤ length a.preset)
    (wide : isRVC (half a.preset j) = false) (dec : Dec32 a.preset u j (emitByte (disp a.preset k))) :
    let post := writeMem1 s.mem (addr (loc a k i)) ((s.reg 30).setWidth 8)
    let t := {cpuAdvance s 4 with mem := post}
    ∃ v, Fragment e u s v t (wb e j (loc a k i)) ∧ Ready e a.preset (j+4) v t ∧
      Changed a k i b s.mem t.mem := by
  intro post t
  have eq := address hk ptr
  let imm := BitVec.ofNat 12 (disp a.preset k)
  have hw : Writable a (addr (loc a k i)) := .inl (nodeField (field he hi hk).1)
  have ram : RAMWindow (s.reg 7 + imm.signExtend 64) 1 :=
    eq.symm ▸ ha.1.readableRAM _ (ha.2.1.writePerm _ hw).1
  obtain ⟨w,rw',bw,aw,sys'⟩ := retireByte u s h.agree h.board 7 30 imm ram
  have st : Retired e.canRead u s 4 (emitByte (disp a.preset k)) := ⟨w,rw',bw,aw,sys'⟩
  have cpu : cpuStep s (emitByte (disp a.preset k)) = t := by
    change {cpuAdvance s 4 with mem := writeMem1 s.mem (s.reg 7 + imm.signExtend 64) ((s.reg 30).setWidth 8)} = _
    rw [eq]
  have frame : ∀ q, q ≠ addr (loc a k i) → post q = s.mem q :=
    fun q hn => by simp [post,writeMem1,hn,Ne.symm hn]
  have code : Placed a.preset e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro z hz
    have im : image e (e.base + addr z) := by
      have := len a.preset
      have no := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : z < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun heq => ha.2.1.dataApart _ (heq.symm ▸ hw) im)).trans (h.code.loaded z hz)
  obtain ⟨v,frag,rdy⟩ := exec32 h even lim _ wide dec st rfl cpu (ev := wb e j (loc a k i))
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 1]) eq,rfl⟩) (j := j+4)
    (advanceAt (s := s) h.pc 4) code h.saved
  exact ⟨v,frag,rdy,by simp [t,post,writeMem1];exact val,frame⟩

end Lantern.Proofs.RISCV64.PtcVote
