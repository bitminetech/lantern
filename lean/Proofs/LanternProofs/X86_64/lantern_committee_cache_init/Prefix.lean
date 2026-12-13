import LanternProofs.X86_64.lantern_committee_cache_init.Program

namespace Lantern.Proofs.X86_64.lantern_committee_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open lantern_committee_cache_size (put next stepSub stepLoad stepLimit stepCompare stepFour above stepAdd)

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

abbrev savedSp (e : Env) : Val := e.cpu.regs.get .rsp - 24

def offsets (p : Preset) (base : Val) (l : List Nat) : List (Val × Instr) :=
  l.map fun off => (base + addr off, (instrAt p off).getD returnInst)

def countPrefix (e : Env) (a : Args) : List (Val × Instr) :=
  offsets a.preset e.base [0, 4, 7, 17, 22, 25]

def capacityPrefix (e : Env) (a : Args) : List (Val × Instr) :=
  offsets a.preset e.base [27, 30, 34, 41, 44, 49, 52]

theorem runAt {e : Env} {p : Preset} {f : Fork} (hm : Match e p f)
    {s t last : Cpu} {off : Nat} {i : Instr} {tr : List (Val × Instr)}
    (hs : Live s) (hl : bytesLoaded (presetBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hop : instrAt p off = some i) (hsz : off + i.len ≤ 105)
    (ht : step i s = t) (rest : Run e.fetch t tr last) :
    Run e.fetch s ((e.base + addr off, i) :: tr) last := by
  rw [← pc]
  subst t
  exact .step hs (fetch hm hl pc hop hsz) rest

theorem jumpStep (s : Cpu) (cc : Cc) (disp : Val) (h : Live s)
    (hc : canonical (s.rip + 2 + disp) = true) :
    step ⟨.jcc cc disp, 2⟩ s = next s (if cc.eval s.flags then 2 + disp else 2) := by
  rw [step_jcc cc disp h (fun _ => hc)]
  split <;> simp [next, BitVec.add_assoc]

theorem copyStep (s : Cpu) (h : Live s) :
    step copyCount s = next (put s .rdx (s.regs.get .rcx)) 3 := by
  rw [step_mov_reg_reg .q .rdx .rcx h]
  simp [Value.writeView, getReg_q]

def scaleState (s : Cpu) : Cpu :=
  let n := s.regs.get .rdx
  let v := n <<< (5 : Nat)
  next { put s .rdx v with
    flags := Flags.shiftFlags .shl .q n v 5
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4

theorem scaleStep (s : Cpu) (h : Live s) : step scale s = scaleState s := by
  rw [step_shift_reg_nonzero .shl .q .rdx 5 h (by decide)]
  have hc : Flags.shiftCount .q (5#8) = 5 := by decide
  simp [scaleState, getReg_q, Value.writeView, hc]

theorem extentLoadStep (s : Cpu) (h : Live s) :
    step loadExtent s = next (put s .r8 (s.mem.readSize .q (s.regs.get .rsi))) 3 := by
  rw [step_mov_reg_mem .q .r8 _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem smallStep (s : Cpu) (h : Live s) : step small s = next (put s .rax 1) 5 := by
  rw [step_mov_reg_imm .d .rax _ h]
  rfl

theorem extentCompareStep (s : Cpu) (h : Live s) :
    step compareExtent s = next { s with flags := Flags.sub .q (s.regs.get .r8) (s.regs.get .rdx) s.flags } 3 := by
  rw [step_cmp_reg_reg .q .r8 .rdx h, getReg_q, getReg_q]
  rfl

theorem below (x y : Val) (flags : Flags) :
    Cc.b.eval (Flags.sub .q x y flags) = decide (x.toNat < y.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, uval_q]

theorem initialCountRun (e : Env) (m : Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) :
    ∃ (out : Cpu),
      Run e.fetch e.cpu (countPrefix e a) out ∧
      out.rip = e.base + addr (if count m a ≤ CommitteeCacheSize.maxValidators a.preset then 27 else 100) ∧
      Live out ∧ out.mem = e.cpu.mem ∧
      out.regs.get .rsp = savedSp e ∧ out.regs.get .rsi = addr a.cache ∧
      out.regs.get .rcx = addr (count m a) ∧ out.regs.get .rax = 4 ∧
      (∀ g ∈ sysvCalleeSaved, out.regs.get g = e.cpu.regs.get g) ∧
      out.flags.df = e.cpu.flags.df ∧ out.mxcsr = e.cpu.mxcsr ∧
      out.fsBase = e.cpu.fsBase ∧ out.gsBase = e.cpu.gsBase ∧
      accessList (observe e.cpu ((countPrefix e a).map Prod.snd)) = [⟨false, addr a.validators, 8⟩] ∧
      (∀ obs ∈ observe e.cpu ((countPrefix e a).map Prod.snd),
        obs.1.regs.get .rsp = e.cpu.regs.get .rsp ∨ obs.1.regs.get .rsp = savedSp e) := by
  obtain ⟨hm, hav⟩ := ha
  have hpc : e.cpu.rip = e.base + addr 0 := by rw [hav.pc, hm.2.1]
  have hl : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    simpa only [hm.2.2.2.2.1] using hav.loaded
  have hin : e.cpu.regs.get .rdi = addr a.validators := hav.argValues 0 (by change 0 < 2; decide)
  have hout : e.cpu.regs.get .rsi = addr a.cache := hav.argValues 1 (by change 1 < 2; decide)
  have hcount := readSize_q_eq_ofNat_u64At e.cpu.mem m a.validators hav.memory he.2.1
  have hn : (addr (count m a)).toNat = count m a := by
    unfold count
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt _ _)]
  have hmNat : (addr (CommitteeCacheSize.maxValidators a.preset)).toNat =
      CommitteeCacheSize.maxValidators a.preset := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lantern_committee_cache_size.max_lt_word _)]
  have hcanon := bytesLoaded_canonical_at hl 100 (by rw [imageSize]; decide)
  let s1 := next { put e.cpu .rsp (savedSp e) with
    flags := Flags.sub .q (e.cpu.regs.get .rsp) 24 e.cpu.flags } 4
  let s2 := next (put s1 .rcx (addr (count m a))) 3
  let s3 := next (put s2 .rdx (addr (CommitteeCacheSize.maxValidators a.preset))) 10
  let s4 := next (put s3 .rax 4) 5
  let flags := Flags.sub .q (addr (count m a)) (addr (CommitteeCacheSize.maxValidators a.preset)) s4.flags
  let s5 := next { s4 with flags := flags } 3
  let dest := if count m a ≤ CommitteeCacheSize.maxValidators a.preset then 27 else 100
  let s6 := { s5 with rip := e.base + addr dest }
  have h1 : s1.rip = e.base + addr 4 := by
    change e.cpu.rip + 4 = _
    rw [hpc]
    simp
  have h2 : s2.rip = e.base + addr 7 := by
    change s1.rip + 3 = _
    rw [h1, BitVec.add_assoc]
    rfl
  have h3 : s3.rip = e.base + addr 17 := by
    change s2.rip + 10 = _
    rw [h2, BitVec.add_assoc]
    rfl
  have h4 : s4.rip = e.base + addr 22 := by
    change s3.rip + 5 = _
    rw [h3, BitVec.add_assoc]
    rfl
  have h5 : s5.rip = e.base + addr 25 := by
    change s4.rip + 3 = _
    rw [h4, BitVec.add_assoc]
    rfl
  have ha1 : step loadCount s1 = s2 := by
    rw [stepLoad s1 hav.live]
    change next (put s1 .rcx (e.cpu.mem.readSize .q (s1.regs.get .rdi))) 3 = s2
    rw [show s1.regs.get .rdi = e.cpu.regs.get .rdi by rfl, hin, hcount]
    rfl
  have ha4 : step compareCount s4 = s5 := by rw [stepCompare s4 hav.live]; rfl
  have ha5 : step overflowBranch s5 = s6 := by
    have hc : canonical (s5.rip + 2 + 73) = true := by
      rw [h5, BitVec.add_assoc, BitVec.add_assoc]
      exact hcanon
    rw [jumpStep s5 .a 73 hav.live hc]
    change next s5 (if Cc.a.eval flags then 2 + 73 else 2) = _
    rw [above, hn, hmNat]
    dsimp only [next, s6, dest]
    by_cases hh : count m a ≤ CommitteeCacheSize.maxValidators a.preset
    · have hn' : ¬CommitteeCacheSize.maxValidators a.preset < count m a := by omega
      simp [hh, hn', h5, BitVec.add_assoc]
      rfl
    · have hp' : CommitteeCacheSize.maxValidators a.preset < count m a := by omega
      simp [hh, hp', h5, BitVec.add_assoc]
      rfl
  refine ⟨s6, ?_, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change Run e.fetch e.cpu
      [(e.base + addr 0, subSp), (e.base + addr 4, loadCount), (e.base + addr 7, loadLimit a.preset),
       (e.base + addr 17, overflow), (e.base + addr 22, compareCount), (e.base + addr 25, overflowBranch)] s6
    exact runAt hm hav.live hl hpc (by rfl) (by decide) (stepSub _ hav.live)
      (runAt hm hav.live hl h1 (by rfl) (by decide) ha1
        (runAt hm hav.live hl h2 (by rfl) (by change 7 + 10 ≤ 105; decide) (stepLimit _ _ hav.live)
          (runAt hm hav.live hl h3 (by rfl) (by decide) (stepFour _ hav.live)
            (runAt hm hav.live hl h4 (by rfl) (by decide) ha4
              (runAt hm hav.live hl h5 (by rfl) (by decide) ha5 (.nil _))))))
  · exact hav.live
  · exact hout
  · intro g hg
    simp [sysvCalleeSaved] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · change accessList (observe e.cpu [subSp, loadCount, loadLimit a.preset, overflow, compareCount, overflowBranch]) = _
    have hs01 : step subSp e.cpu = s1 := stepSub _ hav.live
    have hs23 : step (loadLimit a.preset) s2 = s3 := stepLimit _ _ hav.live
    have hs34 : step overflow s3 = s4 := stepFour _ hav.live
    simp only [observe, hs01, ha1, hs23, hs34, ha4, accessList, List.flatMap_cons, List.flatMap_nil, accessOf, dataAccesses, Ea.addr, Ea.offset,
      operandAccess, Option.getD]
    have hrdi : s1.regs.get .rdi = addr a.validators := hin
    simp [hrdi, lantern_committee_cache_size.loadLimit, Size.bytes]
  · intro obs ho
    change obs ∈ observe e.cpu [subSp, loadCount, loadLimit a.preset, overflow, compareCount, overflowBranch] at ho
    have hs01 : step subSp e.cpu = s1 := stepSub _ hav.live
    have hs23 : step (loadLimit a.preset) s2 = s3 := stepLimit _ _ hav.live
    have hs34 : step overflow s3 = s4 := stepFour _ hav.live
    simp only [observe, hs01, ha1, hs23, hs34, ha4, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    all_goals exact Or.inr rfl

end Lantern.Proofs.X86_64.lantern_committee_cache_init
