import LanternProofs.X86_64.lantern_metrics_observe.Footprint
import LanternProofs.X86_64.lantern_metrics_observe.Start

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def bucketOperand : Ea :=
  {base := some .rdi, index := some .rax, scale := .s8, disp := 16}

theorem bucketOperand_addr {s : Cpu} {a : Args} {i : Nat} {rip : Val}
    (hbase : s.regs.get .rdi = addr a.histogram) (hi : s.regs.get .rax = addr i) :
    bucketOperand.addr s rip = addr (bucketAddress a i) := by
  simp only [bucketOperand, Ea.addr, Ea.offset, Bool.false_eq_true, ite_false]
  rw [hbase, hi]
  unfold bucketAddress bucketOffset
  have hexpr : addr a.histogram + addr i * 8 + 16 = addr (a.histogram + (16 + 8 * i)) := by
    rw [show (8 : Val) = addr 8 from rfl, show (16 : Val) = addr 16 from rfl,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg addr (by omega)
  exact hexpr

structure AtBucket (e : Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  pc : s.rip = e.base + addr 67
  live : Live s
  code : bytesLoaded (linkedCode e.base a) e.base s.mem
  index : s.regs.get .rax = addr (chosen m a)
  preserved : Preserved e.cpu s
  frame : ∀ p, ¬MetricsObserve.writable m a p → s.mem.read p = m p
  oldBucket : ∀ p, Within (bucketAddress a (chosen m a)) 8 p → s.mem.read p = m p

structure Finished (e : Env) (m : Memory) (a : Args) (s : Cpu) where
  cpu : Cpu
  bucketWrite : WordWrite s.mem.read cpu.mem.read (bucketAddress a (chosen m a))
    (wrapAdd (decode m (bucketAddress a (chosen m a))) 1)
  walk : Walk e s cpu (finishTrace e.base) (finishFootprint e m a)
  abi : Returned e cpu ∧ floatingState cpu = floatingState e.cpu
  status : (cpu.regs.get .rax).toNat = 0
  frame : ∀ p, ¬MetricsObserve.writable m a p → cpu.mem.read p = m p

theorem finish (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} (hs : AtBucket e m a s) : Nonempty (Finished e m a s) := by
  let p := bucketAddress a (chosen m a)
  have hwithin := bucket_fits (bucket_lt a.boundSet (sample m a))
  have hp : Fits p 8 := windowFits he.histogramFits (histogramWindow a _ hwithin).2
  have hb : s.regs.get .rdi = addr a.histogram := by
    rw [hs.preserved.regs .rdi (by simp)]
    exact ha.2.argValues 0 (by simp [argsList])
  have hsp := hs.preserved.regs .rsp (by simp)
  have hbaddr : bucketOperand.addr s (s.rip + addr 5) = addr p := bucketOperand_addr hb hs.index
  have hread : s.mem.readSize .q (addr p) = (decode m p).toBitVec := by
    have hf := readSize_keep (sz := .q) hp (fun q hq => (hs.oldBucket q hq).trans (ha.2.memory q).symm)
    rw [hf, readWord _ _ hp, show e.cpu.mem.read = m from funext ha.2.memory]
  let v := wrapAdd (decode m p) 1
  let q := next {s with
    mem := s.mem.writeSize .q (addr p) v.toBitVec
    flags := Flags.inc .q (decode m p).toBitVec s.flags} 5
  have hstep : step incBucket s = q := by
    change step ⟨.un .inc .q (.mem bucketOperand), 5⟩ s = q
    rw [incMem s bucketOperand 5 hs.live rfl]
    simp only [hbaddr, hread]
    unfold q v
    rw [bits_add]
    rfl
  have hc : bytesLoaded (linkedCode e.base a) e.base q.mem :=
    keptCode ha hp (fun _ h => partialWrite hwithin h) hs.code
  have hpc : q.rip = e.base + addr 72 := addPC hs.pc
  have hraw : accessOf incBucket s = [readAccess (addr p), writeAccess (addr p)] := by
    change [readAccess (bucketOperand.addr s (s.rip + addr 5)),
      writeAccess (bucketOperand.addr s (s.rip + addr 5))] = _
    rw [hbaddr]
  have w₁ := Walk.one (s := s) (t := q) (off := 67) ha.1 hs.code hs.pc rfl
    (by decide) hs.live hstep hraw hsp
  let r := next {put q .rax 0 with
    flags := Flags.logic .d 0 (q.oracle.bits q.oracle.cursor) q.flags
    oracle := {q.oracle with cursor := q.oracle.cursor + 1}} 2
  have hrip : r.rip = e.base + addr 74 := addPC hpc
  have hrsp : r.regs.get .rsp = e.cpu.regs.get .rsp := by
    have hpq : q.regs.get .rsp = e.cpu.regs.get .rsp := hsp
    change (q.regs.set .rax 0).get .rsp = _
    rw [regs_set_ne _ _ _ (by decide), hpq]
  have w₂ := Walk.one (s := q) (t := r) (off := 72) ha.1 hc hpc rfl (by decide)
    (show Live q from hs.live) (zeroStep q hs.live) (rfl : accessOf zeroIndex q = []) hsp
  have hw : WordWrite s.mem.read q.mem.read p v := writeWord _ _ _ hp
  have hframe : ∀ p', ¬MetricsObserve.writable m a p' → r.mem.read p' = m p' := by
    intro p' h'
    exact (hw.outside _ (fun hin => h' (partialWrite hwithin hin))).trans (hs.frame _ h')
  have hret : r.mem.readSize .q (r.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hrsp]
    apply Mem.readN_congr
    intro i hi
    have hi' : i < 8 := hi
    have hstack := returnSlot ha.1.bound hi'
    have hn := (ha.2.stackApart _ hstack).2.2
    exact (hframe _ hn).trans (ha.2.memory _).symm
  let f := {put r .rsp (r.regs.get .rsp + 8) with rip := r.mem.readSize .q (r.regs.get .rsp)}
  have hstepFin : step returnInst r = f :=
    retStep r hs.live (by rw [hret]; exact ha.2.returnCanonical)
  have hrawFin : accessOf returnInst r = [readAccess (e.cpu.regs.get .rsp)] := by
    change [readAccess (r.regs.get .rsp)] = _
    rw [hrsp]
  have w₃ := Walk.one (s := r) (t := f) (off := 74) ha.1 hc hrip rfl
    (by decide) hs.live hstepFin hrawFin hrsp
  have hfloat : floatingState f = floatingState s := by simp only [floatingState, f, r, q, next, put]
  have hdf : f.flags.df = s.flags.df := by
    simp only [f, r, q, next, put, Flags.logic, Flags.inc, Flags.fromResult]
  refine ⟨⟨f, hw, (w₁.append w₂).append w₃, ?_, ?_, hframe⟩⟩
  · refine ⟨⟨hret, ?_, ?_, hdf.trans (hs.preserved.direction.trans ha.2.direction)⟩,
      hfloat.trans hs.preserved.floating⟩
    · change (r.regs.set .rsp (r.regs.get .rsp + 8)).get .rsp = _
      rw [regs_set_same, hrsp]
    · intro g hg
      have hne₁ : .rsp ≠ g := by
        intro h
        subst g
        exact (by simp [sysvCalleeSaved] : .rsp ∉ sysvCalleeSaved) hg
      have hne₂ : .rax ≠ g := by
        intro h
        subst g
        exact (by simp [sysvCalleeSaved] : .rax ∉ sysvCalleeSaved) hg
      have hscr : g ∉ [.rax, .rsi, .rdx, .rcx, .r8] := by
        revert hg
        cases g <;> simp [sysvCalleeSaved]
      change (r.regs.set .rsp (r.regs.get .rsp + 8)).get g = _
      rw [regs_set_ne _ _ _ hne₁]
      change (s.regs.set .rax 0).get g = _
      rw [regs_set_ne _ _ _ hne₂, hs.preserved.regs g hscr]
  · change ((r.regs.set .rsp (r.regs.get .rsp + 8)).get .rax).toNat = _
    rw [regs_set_ne _ _ _ (by decide)]
    change ((s.regs.set .rax 0).get .rax).toNat = _
    rw [regs_set_same]
    rfl

end Lantern.Proofs.X86_64.lantern_metrics_observe
