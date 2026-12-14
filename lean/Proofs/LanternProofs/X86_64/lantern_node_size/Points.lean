import LanternProofs.X86_64.lantern_node_size.Execution

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 24000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ obs ∈ observe e.cpu (tr.map Prod.snd), obs.1.regs.get .rsp = e.cpu.regs.get .rsp

theorem initial (e : Env) : Prefix e e.cpu [] [] :=
  ⟨.nil _, rfl, by simp [observe]⟩

theorem advance {e : Env} {p : Preset} (hm : Match e p)
    {s t : Cpu} {tr : List (Val × Instr)} {acs ac : List DataAccess} {off : Nat} {i : Instr}
    (r : Prefix e s tr acs) (hmem : bytesLoaded bytes0 e.base s.mem)
    (hpc : s.rip = e.base + addr off) (hop : instrAt off = some i) (hsz : off + i.len ≤ 508)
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
  rw [heq, addr_exact (by omega)]
  exact hj

theorem codePreserved (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (v : Val) :
    bytesLoaded bytes0 e.base (e.cpu.mem.writeSize .q (addr a.size) v) := by
  rcases ha with ⟨hm, hav⟩
  have hl := hav.loaded
  rw [hm.loaded] at hl
  refine ⟨hl.1, fun i => ⟨(hl.2 i).1, ?_⟩⟩
  have hi : i.val < 508 := by simpa only [imageSize] using i.isLt
  have hc : code e (e.base + addr i.val) := by
    unfold code
    rw [show e.base + addr i.val - e.base = addr i.val by bv_omega,
      addr_exact (by omega), hm.size]
    exact i.isLt
  exact (writeSize_q_unchanged _ _ _ he.2.2.2.1 _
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
    (he : entry m a) (v : Val) :
    (e.cpu.mem.writeSize .q (addr a.size) v).readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  apply readN_congr
  intro j hj
  have hw : ¬Within a.size 8 (e.cpu.regs.get .rsp + addr j) :=
    (ha.2.stackApart _ (returnSlotIsStack e ha.1.bound (by simpa using hj))).2.2
  exact writeSize_q_unchanged _ _ _ he.2.2.2.1 _ hw


structure Frame (e : Env) (s : Cpu) : Prop where
  memory : s.mem = e.cpu.mem
  stack : s.regs.get .rsp = e.cpu.regs.get .rsp
  live : Live s
  direction : s.flags.df = false
  input : s.regs.get .rdi = e.cpu.regs.get .rdi
  output : s.regs.get .rsi = e.cpu.regs.get .rsi
  floating : floatingState s = floatingState e.cpu
  integer : ∀ r ∈ sysvCalleeSaved, s.regs.get r = e.cpu.regs.get r

theorem initialFrame (e : Env) (m : Memory) (a : Args) (ha : admitted e m a) : Frame e e.cpu :=
  ⟨rfl, rfl, ha.2.live, ha.2.direction, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem saveSet (r : GPR)
    (hr : r = .rax ∨ r = .rcx ∨ r = .rdx ∨ r = .r8 ∨ r = .r9)
    (j : GPR) (hj : j ∈ sysvCalleeSaved) : r ≠ j := by
  have h : j = .rbx ∨ j = .rbp ∨ j = .r12 ∨ j = .r13 ∨ j = .r14 ∨ j = .r15 := by
    simpa [sysvCalleeSaved] using hj
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem framePut {e : Env} {s : Cpu} (f : Frame e s) (r : GPR) (v : Val)
    (hr : r = .rax ∨ r = .rcx ∨ r = .rdx ∨ r = .r8 ∨ r = .r9) :
    Frame e (put s r v) := by
  obtain ⟨mem, sp, live, dir, input, output, fp, regs⟩ := f
  have hsp : r ≠ .rsp := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have hi : r ≠ .rdi := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have ho : r ≠ .rsi := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨mem, ?_, live, dir, ?_, ?_, fp, ?_⟩
  · exact (Regs.get_set_ne s.regs r .rsp v hsp).trans sp
  · exact (Regs.get_set_ne s.regs r .rdi v hi).trans input
  · exact (Regs.get_set_ne s.regs r .rsi v ho).trans output
  · intro j hj
    exact (Regs.get_set_ne s.regs r j v (saveSet r hr j hj)).trans (regs j hj)

structure Point (e : Env) (off : Nat) (trace : List (Val × Instr)) (acs : List DataAccess) where
  state : Cpu
  walked : Prefix e state trace acs
  pc : state.rip = e.base + addr off
  frame : Frame e state

def enter (e : Env) (m : Memory) (a : Args) (ha : admitted e m a) : Point e 0 [] [] :=
  ⟨e.cpu, initial e, by rw [ha.2.pc, ha.1.offset], initialFrame e m a ha⟩

def Point.advance {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {off outOff : Nat} {trace acs} (p : Point e off trace acs) {out : Cpu} {code : Instr}
    (hcode : instrAt off = some code) (hlen : off + code.len ≤ 508)
    (hstep : step code p.state = out) {data : List DataAccess} (hdata : accessOf code p.state = data)
    (hp : out.rip = e.base + addr outOff) (frame : Frame e out) :
    Point e outOff (trace ++ [(e.base + addr off, code)]) (acs ++ data) := by
  have loaded : bytesLoaded bytes0 e.base p.state.mem := by
    rw [p.frame.memory, ← ha.1.loaded]
    exact ha.2.loaded
  exact ⟨out, Lantern.Proofs.X86_64.lantern_node_size.advance ha.1 p.walked loaded p.pc hcode hlen p.frame.live hstep hdata
    p.frame.stack, hp, frame⟩

theorem afterPC {e : Env} {off : Nat} {trace acs} (p : Point e off trace acs) (len : Nat) :
    p.state.rip + addr len = e.base + addr (off + len) := by
  rw [p.pc, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem readWord (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {s : Cpu} (f : Frame e s) (he : entry m a) (disp : Nat) (hd : disp + 8 ≤ roomBytes) :
    s.mem.readSize .q (s.regs.get .rdi + addr disp) = addr (u64At m (a.room + disp)) := by
  have hptr : e.cpu.regs.get .rdi = addr a.room := ha.2.argValues 0 (by simp [argsList])
  rw [f.memory, f.input, hptr, ← BitVec.ofNat_add]
  have hroom := he.2.1
  change Fits a.room 152 at hroom
  change disp + 8 ≤ 152 at hd
  have hfit : Fits (a.room + disp) 8 := by unfold Fits at *; omega
  exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory hfit

theorem branchStep {s : Cpu} {e : Env} {off d dest len : Nat} (c : Cc)
    (hpc : s.rip = e.base + addr off) (h : Live s)
    (hc : canonical (e.base + addr dest) = true) (hd : off + len + d = dest)
    (take : Bool) (htake : c.eval s.flags = take) :
    step ⟨.jcc c (addr d), len⟩ s =
      { s with rip := e.base + addr (if take then dest else off + len) } := by
  have hdest : s.rip + addr len + addr d = e.base + addr dest := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, hd]
  rw [step_jcc c (addr d) h (fun _ => by rwa [hdest]), htake]
  cases take
  · simp [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa using hdest

end Lantern.Proofs.X86_64.lantern_node_size
