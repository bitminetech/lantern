import LanternProofs.X86_64.lantern_zero_deltas.Execution

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev atPC (e : Env) (s : Cpu) (off : Nat) : Cpu := { s with rip := e.base + addr off }
abbrev sp (e : Env) : Val := e.cpu.regs.get .rsp
abbrev frameSP (e : Env) : Val := sp e - 8
abbrev callSP (e : Env) : Val := sp e - 16

structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ obs ∈ observe e.cpu (tr.map Prod.snd),
    (sp e + 8 - obs.1.regs.get .rsp).toNat ≤ 24

theorem prefixEmpty (e : Env) : Prefix e e.cpu [] [] := ⟨.nil _, rfl, by simp [observe]⟩

theorem advance {e : Env} {c : Val} (hm : Match e c)
    {s t : Cpu} {tr : List (Val × Instr)} {acs ac : List DataAccess} {off : Nat} {i : Instr}
    (r : Prefix e s tr acs) (hmem : bytesLoaded (linkedBytes (callDisp e c)) e.base s.mem)
    (hpc : s.rip = e.base + addr off) (hop : instrAt (callDisp e c) off = some i)
    (hsz : off + i.len ≤ 86) (hoff : off < 86) (hlive : Live s)
    (hstep : step i s = t) (ha : accessOf i s = ac)
    (hsp : (sp e + 8 - s.regs.get .rsp).toNat ≤ 24) :
    Prefix e t (tr ++ [(e.base + addr off, i)]) (acs ++ ac) := by
  have hsingle : Run e.fetch s [(e.base + addr off, i)] t := by
    rw [← hpc, ← hstep]
    exact .step hlive (fetch hm hmem hpc hop hsz hoff) (.nil _)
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

theorem spCost (e : Env) : (sp e + 8 - sp e).toNat ≤ 24 := by
  rw [show sp e + 8 - sp e = 8 by bv_omega]
  decide

theorem frameCost (e : Env) : (sp e + 8 - frameSP e).toNat ≤ 24 := by
  rw [show sp e + 8 - frameSP e = 16 by bv_omega]
  decide

theorem callCost (e : Env) : (sp e + 8 - callSP e).toNat ≤ 24 := by
  rw [show sp e + 8 - callSP e = 24 by bv_omega]
  decide

theorem argN {e : Env} {m : Memory} {a : Args}
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    e.cpu.regs.get .rdi = addr a.countPtr := ha.argValues 0 (by change 0 < 2; decide)

theorem argList {e : Env} {m : Memory} {a : Args}
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    e.cpu.regs.get .rsi = addr a.list := ha.argValues 1 (by change 1 < 2; decide)

abbrev countArgs (e : Env) (n : Nat) : Regs :=
  (((e.cpu.regs.set .rsp (frameSP e)).set .rdx (addr n)).set .rax (addr (2 ^ 40)))

def checkedCount (e : Env) (m : Memory) (a : Args) : Cpu :=
  { e.cpu with
    regs := countArgs e (count m a)
    flags := Flags.sub .q (addr (2 ^ 40)) (addr (count m a))
      (Flags.sub .q (sp e) 8 e.cpu.flags)
    rip := e.base + 20 }

def countPath (e : Env) : List (Val × Instr) :=
  [(e.base, subSp), (e.base + 4, loadN), (e.base + 7, setLimit), (e.base + 17, compareN)]

theorem beginPrefix (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    Prefix e (checkedCount e m a) (countPath e) [⟨false, addr a.countPtr, 8⟩] := by
  have hcode := (hm.loaded ▸ ha.loaded).1
  have hip : e.cpu.rip = e.base := by simpa [hm.offset] using ha.pc
  let s1 := atPC e { put e.cpu .rsp (frameSP e) with
      flags := Flags.sub .q (sp e) 8 e.cpu.flags } 4
  let s2 := atPC e (put s1 .rdx (addr (count m a))) 7
  let s3 := atPC e (put s2 .rax (addr (2 ^ 40))) 17
  have hn : e.cpu.mem.readSize .q (addr a.countPtr) = addr (count m a) :=
    readSize_q_eq_ofNat_u64At _ _ _ ha.memory he.countFits
  have hs1 : step subSp e.cpu = s1 := by
    rw [step_sub_reg_imm .q .rsp 8 ha.live]
    simp [s1, Flags.subResult, atPC, getReg_q, trunc_q, hip, frameSP, sp]
  have hs2 : step loadN s1 = s2 := by
    rw [step_mov_reg_mem (s := s1) .q .rdx {base := some .rdi} (show Live s1 from ha.live) rfl]
    simp [s1, s2, atPC, Ea.addr, Ea.offset, Regs.get_set_ne, argN ha, hn, addr, BitVec.add_assoc]
  have hs3 : step setLimit s2 = s3 := by
    rw [step_mov_reg_imm (s := s2) .q .rax _ (show Live s2 from ha.live)]
    simp [s2, s3, atPC, BitVec.add_assoc, addr]
  have hs4 : step compareN s3 = checkedCount e m a := by
    rw [step_cmp_reg_reg (s := s3) .q .rax .rdx (show Live s3 from ha.live)]
    simp [checkedCount, s1, s2, s3, atPC, getReg_q, Regs.get_set_same, Regs.get_set_ne, addr, BitVec.add_assoc]
  have hread : accessOf loadN s1 = [⟨false, addr a.countPtr, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, s1, atPC, Regs.get_set_ne, argN ha]
  have hp1 := advance hm (prefixEmpty e) hcode (by simpa using hip : e.cpu.rip = e.base + addr 0)
    (show instrAt (callDisp e c) 0 = some subSp by rfl) (by decide) (by decide)
    ha.live hs1 (show accessOf subSp e.cpu = [] by rfl) (spCost e)
  have hp2 := advance hm hp1 hcode (rfl : s1.rip = e.base + addr 4)
    (show instrAt (callDisp e c) 4 = some loadN by rfl) (by decide) (by decide)
    ha.live hs2 hread (by simpa [s1, atPC, Regs.get_set_same] using frameCost e)
  have hp3 := advance hm hp2 hcode (rfl : s2.rip = e.base + addr 7)
    (show instrAt (callDisp e c) 7 = some setLimit by rfl) (by decide) (by decide)
    ha.live hs3 (show accessOf setLimit s2 = [] by rfl)
    (by simpa [s1, s2, atPC, Regs.get_set_ne, Regs.get_set_same] using frameCost e)
  have hp4 := advance hm hp3 hcode (rfl : s3.rip = e.base + addr 17)
    (show instrAt (callDisp e c) 17 = some compareN by rfl) (by decide) (by decide)
    ha.live hs4 (show accessOf compareN s3 = [] by rfl)
    (by simpa [s1, s2, s3, atPC, Regs.get_set_ne, Regs.get_set_same] using frameCost e)
  simpa [countPath, addr] using hp4

theorem conditional (e : Env) (s : Cpu) (off disp : Nat)
    (hpc : s.rip = e.base + addr off) (hlive : Live s)
    (hcanon : canonical (e.base + addr (off + 2 + disp)) = true) :
    step ⟨.jcc .b (addr disp), 2⟩ s =
      atPC e s (if s.flags.cf then off + 2 + disp else off + 2) := by
  have hd : s.rip + addr 2 + addr disp = e.base + addr (off + 2 + disp) := by
    simp only [hpc, addr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  rw [step_jcc .b (addr disp) hlive (fun _ => by rwa [hd])]
  change _ = _
  cases h : s.flags.cf
  · simp [Cc.eval, h, atPC, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa [Cc.eval, h, atPC] using hd

theorem countBranch (e : Env) (m : Memory) (a : Args)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    step jumpInvalid (checkedCount e m a) =
      atPC e (checkedCount e m a) (if validatorLimit < count m a then 69 else 22) := by
  have hn : count m a < 2 ^ 64 := Zero.count_lt m ⟨a.countPtr, a.list⟩
  have hc : canonical (e.base + addr (20 + 2 + 47)) = true :=
    bytesLoaded_canonical_at (hm.loaded ▸ ha.loaded).1 _ (by rw [imageSize]; decide)
  have hstep := conditional e (checkedCount e m a) 20 47 rfl (show Live (checkedCount e m a) from ha.live) hc
  change step jumpInvalid (checkedCount e m a) = _ at hstep
  have hf : (checkedCount e m a).flags.cf = decide (validatorLimit < count m a) := by
    change (Cc.b.eval (checkedCount e m a).flags) = _
    rw [validatorLimit_mainnet]
    simp [checkedCount, cc_b_of_sub, uval_q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [hf] at hstep
  simpa using hstep

end Lantern.Proofs.X86_64.lantern_zero_deltas
