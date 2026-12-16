import LanternProofs.X86_64.lantern_sidecar_time.Ops
import LanternProofs.SidecarTime.Arithmetic

namespace Lantern.Proofs.X86_64.lantern_sidecar_time

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_sidecar_time
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false


open Lantern.Proofs.SidecarTime
theorem below {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .b (Flags.sub .q (addr x) (addr y) f) = decide (x < y) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def, exactWord hx, exactWord hy]

theorem present {m : Memory} {a : Args} (he : Entry m a) (f : Flags) :
    Cc.eval .ne (Flags.sub .q (addr (flag m a)) (addr top) f) = decide (finalizedHit m a) := by
  have hz (x y : Val) : (x-y == 0) = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq]
    bv_omega
  have heq : addr (flag m a) = addr top ↔ flag m a = top := by
    rw [BitVec.toNat_eq, exactWord (flagLt _ _), exactWord (by decide : top < 2^64)]
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, trunc_q, hz,
    heq, ← flagNe he, Ne, decide_not]

theorem pick (m : Memory) (a : Args) (he : Entry m a) :
    (if finalizedHit m a then 1 else if later m a then 1 else 0 : Val) = addr (ref m a) := by
  rw [ref_eq he]
  change _ = addr (if later m a ∨ finalizedHit m a then 1 else 0)
  by_cases h : later m a <;> by_cases g : finalizedHit m a <;>
    simp only [h,g,ite_true,ite_false,or_false,or_true] <;> rfl

def path (e : Env) := program.map fun row => (e.base + addr row.1, row.2.1)

def footprint (e : Env) (a : Args) : List DataAccess :=
  [⟨false, addr (a.view + 0), 8⟩,
   ⟨false, addr (a.view + 8), 8⟩,
   ⟨false, addr (a.view + 16), 8⟩,
   ⟨false, addr (a.view + 24), 8⟩,
   ⟨false, addr (a.view + 32), 8⟩,
   ⟨false, addr (a.view + 40), 8⟩,
   ⟨false, addr (a.view + 48), 8⟩,
   ⟨false, addr (a.view + 0), 8⟩,
   ⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩]

structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ obs ∈ observe e.cpu (tr.map Prod.snd), obs.1.regs.get .rsp = e.cpu.regs.get .rsp

theorem initial (e : Env) : Prefix e e.cpu [] [] :=
  ⟨.nil _, rfl, by simp [observe]⟩

theorem advance {e : Env} (hm : Match e)
    {s t : Cpu} {tr : List (Val × Instr)} {acs ac : List DataAccess} {off : Nat} {i : Instr}
    (r : Prefix e s tr acs) (hmem : bytesLoaded rawImage e.base s.mem)
    (hpc : s.rip = e.base + addr off) (hop : instrAt off = some i) (hsz : off + i.len ≤ 86)
    (hlive : Live s) (hstep : step i s = t) (ha : accessOf i s = ac)
    (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    Prefix e t (tr ++ [(e.base + addr off, i)]) (acs ++ ac) := by
  have hsingle : Run e.fetch s [(e.base + addr off, i)] t := by
    rw [← hpc, ← hstep]
    exact .step hlive (fetch hm hmem hpc hop hsz) (.nil _)
  have hob : observe e.cpu ((tr ++ [(e.base + addr off, i)]).map Prod.snd) =
      observe e.cpu (tr.map Prod.snd) ++ [(s, i)] := by
    rw [List.map_append, observe_append, run_foldl_eq r.walked]
    rfl
  refine ⟨r.walked.append hsingle, ?_, ?_⟩
  · rw [hob]
    simpa [accessList, List.flatMap_append, ha] using r.accesses
  · intro obs h
    rw [hob, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact r.stack _ h
    · exact hsp

theorem returnSlotIsStack (e : Env) (hb : e.bound = 8)
    {j : Nat} (hj : j < 8) : stack e (e.cpu.regs.get .rsp + addr j) := by
  simp only [stack, stackLow, hb]
  have heq : e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - addr 8) =
      addr j := by bv_omega
  rw [heq, exactWord (by omega)]
  exact hj

theorem codePreserved (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : Entry m a) (v : Val) :
    bytesLoaded rawImage e.base (e.cpu.mem.writeSize .q (addr a.out) v) := by
  rcases ha with ⟨hm, hav⟩
  have hl := hav.loaded
  rw [hm.loaded] at hl
  refine ⟨hl.1, fun i => ⟨(hl.2 i).1, ?_⟩⟩
  have hi : i.val < 86 := by simpa only [imageSize] using i.isLt
  have hc : code e (e.base + addr i.val) := by
    unfold code
    rw [show e.base + addr i.val - e.base = addr i.val by bv_omega,
      exactWord (by omega), hm.size]
    exact i.isLt
  exact (writeSize_q_unchanged _ _ _ he.outFits _
    (fun hw => hav.dataApart _ hw hc)).trans (hl.2 i).2

theorem readN_congr (m m' : Mem) (base : Val) (n : Nat)
    (h : ∀ j < n, m.read (base + addr j) = m'.read (base + addr j)) :
    m.readN base n = m'.readN base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.readN]
    have hh : m.read base = m'.read base := by simpa using h 0 (by omega)
    rw [hh, ih (base + 1)]
    intro j hj
    rw [BitVec.add_assoc, ← show addr 1 = (1 : Val) by rfl, ← BitVec.ofNat_add]
    exact h (1 + j) (by omega)

theorem retReadPreserved (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : Entry m a) (v : Val) :
    (e.cpu.mem.writeSize .q (addr a.out) v).readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  apply readN_congr
  intro j hj
  have hw : ¬Within a.out 8 (e.cpu.regs.get .rsp + addr j) :=
    (ha.2.stackApart _ (returnSlotIsStack e ha.1.bound (by simpa using hj))).2.2
  exact writeSize_q_unchanged _ _ _ he.outFits _ hw

structure Replay (e : Env) (m : Memory) (a : Args) where
  final : Cpu
  runPrefix : Prefix e final (path e) (footprint e a)
  memory : final.mem = e.cpu.mem.writeSize .q (addr a.out) (addr (ref m a))
  status : final.regs.get .rax = 0
  returnAbi : Returned e final ∧ floatingState final = floatingState e.cpu
  returnLive : Live final

theorem pathCloses (e : Env) : closes 0 (path e) = true := rfl

theorem pathLength (e : Env) : (path e).length ≤ 23 := Nat.le_refl 23

theorem regsPreserved {s t : Cpu}
    (rbx : s.regs.get .rbx = t.regs.get .rbx)
    (rbp : s.regs.get .rbp = t.regs.get .rbp)
    (r12 : s.regs.get .r12 = t.regs.get .r12)
    (r13 : s.regs.get .r13 = t.regs.get .r13)
    (r14 : s.regs.get .r14 = t.regs.get .r14)
    (r15 : s.regs.get .r15 = t.regs.get .r15)
    (g : GPR) (hg : g ∈ sysvCalleeSaved) : s.regs.get g = t.regs.get g := by
  have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
    simpa [sysvCalleeSaved] using hg
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption


end Lantern.Proofs.X86_64.lantern_sidecar_time
