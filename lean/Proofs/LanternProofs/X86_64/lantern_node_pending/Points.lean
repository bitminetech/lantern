import LanternProofs.X86_64.lantern_node_pending.Facts

namespace Lantern.Proofs.X86_64.lantern_node_pending

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ obs ∈ observe e.cpu (tr.map Prod.snd), obs.1.regs.get .rsp = e.cpu.regs.get .rsp

theorem Prefix.advance {e : Env}
    {s t : Cpu} {tr : List (Val × Instr)} {acs ac : List DataAccess} {off : Nat} {i : Instr}
    (r : Prefix e s tr acs) (hpc : s.rip = e.base + addr off) (hf : e.fetch s = some i)
    (hlive : Live s) (hstep : step i s = t) (ha : accessOf i s = ac)
    (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    Prefix e t (tr ++ [(e.base + addr off, i)]) (acs ++ ac) := by
  have hsingle : Run e.fetch s [(e.base + addr off, i)] t := by
    rw [← hpc, ← hstep]
    exact .step hlive hf (.nil _)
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

structure Frame (e : Env) (s : Cpu) : Prop where
  saved : returnFacts e s
  live : Live s
  stateArg : s.regs.get .rdi = e.cpu.regs.get .rdi
  outArg : s.regs.get .rdx = e.cpu.regs.get .rdx

theorem framePut {e : Env} {s : Cpu} (f : Frame e s) (r : GPR) (v : Val) (len : Nat)
    (hr : r = .rax ∨ r = .rcx ∨ r = .rsi ∨ r = .r8) : Frame e (put s r v len) := by
  have h (j : GPR) (hj : j = .rsp ∨ j = .rdi ∨ j = .rdx ∨ j ∈ sysvCalleeSaved) : j ≠ r := by
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl <;> decide
  refine ⟨⟨?_, f.saved.2.1, ?_, f.saved.2.2.2⟩, f.live, ?_, ?_⟩
  · rw [putOther _ _ _ _ _ (h .rsp (Or.inl rfl)), f.saved.1]
  · intro j hj
    rw [putOther _ _ _ _ _ (h j (Or.inr (Or.inr (Or.inr hj)))), f.saved.2.2.1 j hj]
  · rw [putOther _ _ _ _ _ (h .rdi (Or.inr (Or.inl rfl))), f.stateArg]
  · rw [putOther _ _ _ _ _ (h .rdx (Or.inr (Or.inr (Or.inl rfl)))), f.outArg]

structure Point (e : Env) (a : Args) (off : Nat) (tr : List (Val × Instr)) (acs : List DataAccess) where
  state : Cpu
  walked : Prefix e state tr acs
  pc : state.rip = e.base + addr off
  frame : Frame e state
  loaded : bytesLoaded (image a.preset a.fork) e.base state.mem
  slot : state.mem.readSize .q (e.cpu.regs.get .rsp) = returnAddress e

def enter (ha : admitted e m a) : Point e a 0 [] [] :=
  ⟨e.cpu, ⟨.nil _, rfl, by simp [observe]⟩, by rw [ha.2.pc, ha.1.entryOffset],
    ⟨⟨rfl, ha.2.direction, fun _ _ => rfl, rfl⟩, ha.2.live, rfl, rfl⟩, loadBytes ha, rfl⟩

def Point.advance (h : Match e a) (p : Point e a off tr acs) {out : Cpu} {i : Instr}
    (eligible : admittedInstr a.preset a.fork off i)
    (hs : step i p.state = out) {data : List DataAccess} (hd : accessOf i p.state = data)
    (pc : out.rip = e.base + addr nextOff) (fr : Frame e out)
    (loaded : bytesLoaded (image a.preset a.fork) e.base out.mem)
    (slot : out.mem.readSize .q (e.cpu.regs.get .rsp) = returnAddress e) :
    Point e a nextOff (tr ++ [(e.base + addr off, i)]) (acs ++ data) :=
  ⟨out, p.walked.advance p.pc (fetch h p.loaded p.pc eligible) p.frame.live hs hd p.frame.saved.1,
    pc, fr, loaded, slot⟩

def Point.reindex (p : Point e a off tr acs) (ho : off = off')
    (ht : tr = tr') (ha : acs = acs') : Point e a off' tr' acs' :=
  ⟨p.state, ha ▸ ht ▸ p.walked, ho ▸ p.pc, p.frame, p.loaded, p.slot⟩

theorem afterPC (p : Point e a off tr acs) (len : Nat) :
    p.state.rip + addr len = e.base + addr (off + len) := by
  rw [p.pc, BitVec.add_assoc, ← BitVec.ofNat_add]

def putPoint (h : Match e a) (p : Point e a off tr acs) (i : Instr)
    (eligible : admittedInstr a.preset a.fork off i) (r : GPR) (v : Val)
    (hr : r = .rax ∨ r = .rcx ∨ r = .rsi ∨ r = .r8)
    (hs : step i p.state = put p.state r v i.len) {data : List DataAccess}
    (hd : accessOf i p.state = data) :
    Point e a (off + i.len) (tr ++ [(e.base + addr off, i)]) (acs ++ data) :=
  p.advance h eligible hs hd (afterPC p i.len) (framePut p.frame r v i.len hr) p.loaded p.slot

def compareState (s : Cpu) (n : Nat) : Cpu :=
  if n = 0 then
    {s with
      flags := Flags.logic .q (s.regs.get .rsi) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 3}
  else
    {s with flags := Flags.sub .q (s.regs.get .rsi) (addr n) s.flags, rip := s.rip + 4}

theorem compareStep (s : Cpu) (n : Nat) (hl : Live s) :
    step (compare n) s = compareState s n := by
  by_cases hn : n = 0
  · simp [compare, compareState, hn, step_test_reg_reg .q .rsi .rsi hl, trunc_q, getReg_q]
  · simp [compare, compareState, hn, step_cmp_reg_imm .q .rsi (addr n) hl, trunc_q, getReg_q]

theorem compareZF (s : Cpu) (n : Nat) :
    (compareState s n).flags.zf = (s.regs.get .rsi == addr n) := by
  by_cases h : n = 0
  · simp [compareState, h, Flags.logic, Flags.fromResult, trunc_q, Value.isZero]
  · have hz : ((s.regs.get .rsi - addr n) == 0) = (s.regs.get .rsi == addr n) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, beq_iff_eq]
      bv_omega
    simpa [compareState, h, Flags.sub, Flags.subResult, Flags.fromResult, trunc_q,
      Value.isZero] using hz

theorem compareFrame (s : Cpu) (f : Frame e s) (n : Nat) :
    Frame e (compareState s n) := by
  by_cases h : n = 0
  · simp only [compareState, h, ite_true]
    exact ⟨⟨f.saved.1, f.saved.2.1, f.saved.2.2.1, f.saved.2.2.2⟩, f.live, f.stateArg, f.outArg⟩
  · simp only [compareState, h, ite_false]
    exact ⟨⟨f.saved.1, f.saved.2.1, f.saved.2.2.1, f.saved.2.2.2⟩, f.live, f.stateArg, f.outArg⟩

theorem frameRepc (s : Cpu) (f : Frame e s) (pc : Val) : Frame e { s with rip := pc } :=
  ⟨⟨f.saved.1, f.saved.2.1, f.saved.2.2.1, f.saved.2.2.2⟩, f.live, f.stateArg, f.outArg⟩

def cmpPoint (h : Match e a) (p : Point e a (compareOffset k.number) tr acs)
    (hk : available a.fork k = true) :
    Point e a (branchOffset k.number)
      (tr ++ [(e.base + addr (compareOffset k.number), compare k.number)]) acs := by
  have eq : ∀ s : Cpu, (compareState s k.number).rip =
      s.rip + addr ((compare k.number).len) := by cases k <;> intro s <;> rfl
  have next : compareOffset k.number + (compare k.number).len = branchOffset k.number := by
    cases k <;> decide
  have pc : (compareState p.state k.number).rip = e.base + addr (branchOffset k.number) := by
    rw [eq, afterPC, next]
  have hm : (compareState p.state k.number).mem = p.state.mem := by cases k <;> rfl
  have hd : accessOf (compare k.number) p.state = [] := by cases k <;> rfl
  let q := p.advance h (compareAt a.preset a.fork k hk)
    (compareStep _ _ p.frame.live) hd pc (compareFrame _ p.frame _) (hm.symm ▸ p.loaded)
    (hm.symm ▸ p.slot)
  have hstate : q.state = compareState p.state k.number := rfl
  have walked := q.walked
  rw [hstate] at walked
  exact ⟨compareState p.state k.number, by simpa only [List.append_nil] using walked,
    pc, q.frame, q.loaded, q.slot⟩

theorem targetPC (p : Point e a off tr acs) {target : Nat} (ht : off + 2 ≤ target) :
    p.state.rip + addr 2 + addr (target - off - 2) = e.base + addr target := by
  rw [p.pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  omega

def branchPoint (h : Match e a) (p : Point e a (branchOffset k.number) tr acs)
    (hk : available a.fork k = true) (take : Bool)
    (hb : p.state.flags.zf = take) :
    Point e a (if take then caseOffset a.fork k else branchOffset k.number + 2)
      (tr ++ [(e.base + addr (branchOffset k.number), je (branchOffset k.number) (caseOffset a.fork k))])
      acs := by
  obtain ⟨ht, hle⟩ := caseTarget a.preset a.fork k hk
  have target := targetPC p hle
  let dst := if take then caseOffset a.fork k else branchOffset k.number + 2
  let state := {p.state with rip := e.base + addr dst}
  have ci : Cc.eval .e p.state.flags = take := hb
  have hs : step (je (branchOffset k.number) (caseOffset a.fork k)) p.state = state := by
    unfold je
    rw [step_jcc _ _ p.frame.live (fun _ => target.symm ▸ bytesLoaded_canonical_at p.loaded _ ht),
      ci, target, afterPC]
    cases take <;> rfl
  let q := p.advance h (branchAt a.preset a.fork k hk)
    hs (show accessOf _ p.state = [] from rfl) rfl (frameRepc _ p.frame _) p.loaded p.slot
  have hstate : q.state = state := rfl
  have walked := q.walked
  rw [hstate] at walked
  exact ⟨state, by simpa only [List.append_nil] using walked, rfl, q.frame, q.loaded, q.slot⟩

def jumpPoint (h : Match e a) (p : Point e a off tr acs) (eligible : admittedInstr a.preset a.fork off (jump off target))
    (hle : off + 2 ≤ target) (ht : target < (image a.preset a.fork).size) :
    Point e a target (tr ++ [(e.base + addr off, jump off target)]) acs := by
  let state := {p.state with rip := e.base + addr target}
  have hpc := targetPC p hle
  have hs : step (jump off target) p.state = state := by
    unfold jump
    rw [step_jmp_rel _ p.frame.live (hpc.symm ▸ bytesLoaded_canonical_at p.loaded _ ht), hpc]
  let q := p.advance h eligible hs
    (show accessOf _ p.state = [] from rfl) rfl (frameRepc _ p.frame _) p.loaded p.slot
  have hstate : q.state = state := rfl
  have walked := q.walked
  rw [hstate] at walked
  exact ⟨state, by simpa only [List.append_nil] using walked, rfl, q.frame, q.loaded, q.slot⟩

end Lantern.Proofs.X86_64.lantern_node_pending
