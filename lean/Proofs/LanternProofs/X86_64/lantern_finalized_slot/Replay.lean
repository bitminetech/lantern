import LanternProofs.X86_64.lantern_finalized_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_finalized_slot

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_finalized_slot
open Lantern.Reference Lantern.Reference.FinalizedSlot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open lantern_db_size (put next)

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def branchPath (p : Preset) (overflow : Bool) : List (Nat × Instr) :=
  [(0, load), (3, copy), (6, scale p), (10, limit p), (14, fits)] ++
  (if overflow then [(16, setMax)] else []) ++
  [(23, store), (26, setOK), (28, ret)]

def path (e : Env) (m : Memory) (a : Args) : List (Val × Instr) :=
  (branchPath a.preset (decide (high m a ≠ (0 : Val)))).map fun (off, i) => (e.base + addr off, i)

theorem pathCloses (e : Env) (m : Memory) (a : Args) : closes 0 (path e m a) = true := by
  unfold path branchPath
  split <;> rfl

theorem pathBound (e : Env) (m : Memory) (a : Args) : (path e m a).length ≤ 9 := by
  unfold path branchPath
  split
  · change 9 ≤ 9; decide
  · change 8 ≤ 9; decide

def footprint (e : Env) (a : Args) : List DataAccess :=
  [⟨false, addr a.epoch, 8⟩, ⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩]

structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ obs ∈ observe e.cpu (tr.map Prod.snd), obs.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem initial (e : Env) : Prefix e e.cpu [] [] :=
  ⟨.nil _, rfl, by simp [observe]⟩

private theorem advance {e : Env} {p : Preset} (hm : Match e p)
    {s t : Cpu} {tr : List (Val × Instr)} {acs ac : List DataAccess} {off : Nat} {i : Instr}
    (r : Prefix e s tr acs) (hmem : bytesLoaded (imageBytes p) e.base s.mem)
    (hpc : s.rip = e.base + addr off) (hop : instrAt p off = some i) (hsz : off + i.len ≤ 29)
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
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  exact hj

private theorem keepCode (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (mem mem' : Mem) (hs : bytesLoaded (imageBytes a.preset) e.base mem)
    (h : ∀ p, ¬writable m a p → mem'.read p = mem.read p) :
    bytesLoaded (imageBytes a.preset) e.base mem' := by
  refine ⟨hs.1, fun i => ⟨(hs.2 i).1, ?_⟩⟩
  have hc : code e (e.base + addr i.val) := by
    unfold code
    rw [show e.base + addr i.val - e.base = addr i.val by bv_omega]
    have hlt : i.val < (imageBytes a.preset).size := i.isLt
    have hbig : i.val < 2 ^ 64 := by
      have hsmall : i.val < 29 := imageSize a.preset ▸ hlt
      omega
    rw [ha.1.size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbig]
    exact i.isLt
  exact (h _ (fun hw => ha.2.dataApart _ hw hc)).trans (hs.2 i).2

private theorem readN_congr (m m' : Mem) (base : Val) (n : Nat)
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

structure Replay (e : Env) (m : Memory) (a : Args) where
  preReturn : Cpu
  final : Cpu
  runPrefix : Prefix e final (path e m a) (footprint e a)
  validPrefix : Run e.fetch e.cpu (path e m a).dropLast preReturn
  beforeSP : preReturn.regs.get .rsp = e.cpu.regs.get .rsp
  written : result m a (final.regs.get .rax).toNat final.mem.read
  frame : ∀ p, ¬writable m a p → final.mem.read p = m p
  returnAbi : Returned e final ∧ floatingState final = floatingState e.cpu

private theorem sameSaved (g : GPR) (h : g ∈ sysvCalleeSaved) :
    g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx := by
  have hg : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
    simpa [sysvCalleeSaved] using h
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem pcAdd {e : Env} {s : Cpu} {off : Nat} (h : s.rip = e.base + addr off)
    (delta : Nat) :
    s.rip + addr delta = e.base + addr (off + delta) := by
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fitsStep (s : Cpu) (h : Live s)
    (hc : canonical (s.rip + 2#64 + 7#64) = true) (x : Val)
    (hz : s.flags.zf = (x == 0)) :
    step fits s = { s with rip := if x = 0 then s.rip + 2#64 + 7#64 else s.rip + 2#64 } := by
  have hop : fits = ⟨.jcc .e 7, 2⟩ := rfl
  rw [hop, step_jcc .e 7 h (fun _ => hc)]
  change { s with rip := (if s.flags.zf then _ else _) } = _
  rw [hz]
  simp only [beq_iff_eq]
  rfl

theorem replay (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : Entry m a) : Nonempty (Replay e m a) := by
  let s := e.cpu
  let p := a.preset
  let epoch := addr (u64At m a.epoch)
  have hi := ha.2
  have code0 : bytesLoaded (imageBytes p) e.base s.mem := ha.1.loaded ▸ hi.loaded
  have hin : s.regs.get .rdi = addr a.epoch := hi.argValues 0 (by simp [argsList])
  have hout : s.regs.get .rsi = addr a.out := hi.argValues 1 (by simp [argsList])
  have hp0 : s.rip = e.base + addr 0 := by rw [hi.pc, ha.1.offset]
  have hv : s.mem.readSize .q (addr a.epoch) = epoch :=
    readSize_q_eq_ofNat_u64At _ _ _ hi.memory he.epochFits
  let s1 := next (put s .rax epoch) 3
  let s2 := next (put s1 .rcx epoch) 3
  let s3 := shifted s2 .shl .rax (shift p) (epoch <<< shift p)
  let s4 := shifted s3 .shr .rcx (64 - shift p) (high m a)
  have st0 : step load s = s1 := by rw [loadStep s hi.live, hin, hv]
  have st1 : step copy s1 = s2 := by rw [copyStep s1 hi.live, show s1.regs.get .rax = epoch from Regs.get_set_same s.regs .rax epoch]
  have st2 : step (scale p) s2 = s3 := by
    rw [scaleStep p s2 hi.live, show s2.regs.get .rax = epoch by
      simp only [s2, s1, next, put, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.rax), Regs.get_set_same]]
  have st3 : step (limit p) s3 = s4 := by
    rw [limitStep p s3 hi.live, show s3.regs.get .rcx = epoch by
      simp only [s3, shifted, s2, next, put, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rcx), Regs.get_set_same]]
    rfl
  have hp1 : s1.rip = e.base + addr 3 := pcAdd hp0 3
  have hp2 : s2.rip = e.base + addr 6 := pcAdd hp1 3
  have hp3 : s3.rip = e.base + addr 10 := pcAdd hp2 4
  have hp4 : s4.rip = e.base + addr 14 := pcAdd hp3 4
  have pr1 := advance ha.1 (initial e) code0 hp0 rfl (by decide) hi.live st0 (by rw [loadAccess, hin]) rfl
  have pr2 := advance ha.1 pr1 code0 hp1 rfl (by decide) hi.live st1 (ac := []) rfl rfl
  have p3 : instrAt a.preset 6 = some (scale a.preset) := by cases a.preset <;> rfl
  have l3 : 6 + (scale a.preset).len ≤ 29 := by cases a.preset <;> decide
  have pr3 := advance ha.1 pr2 code0 hp2 p3 l3 hi.live st2 (ac := []) rfl rfl
  have p4 : instrAt a.preset 10 = some (limit a.preset) := by cases a.preset <;> rfl
  have l4 : 10 + (limit a.preset).len ≤ 29 := by cases a.preset <;> decide
  have pr4 := advance ha.1 pr3 code0 hp3 p4 l4 hi.live st3 (ac := []) rfl rfl
  have hcan : canonical (s4.rip + 2#64 + 7#64) = true := by
    have h : s4.rip + 2#64 + 7#64 = e.base + addr 23 := by rw [hp4]; bv_omega
    rw [h]
    exact bytesLoaded_canonical_at code0 23 (by rw [imageSize]; decide)
  have st4 := fitsStep s4 hi.live hcan (high m a) (limitZF s3 p _)
  let s5 := next s4 2
  let inStore : Cpu := if high m a = 0 then next s5 7 else next (put s5 .rax (-1)) 7
  have hp5 : s5.rip = e.base + addr 16 := pcAdd hp4 2
  have hpS : inStore.rip = e.base + addr 23 := by
    dsimp only [inStore]
    split
    · exact pcAdd hp5 7
    · exact pcAdd hp5 7
  have keepReg (r : GPR) (hr : r ≠ .rax) (hc : r ≠ .rcx) :
      inStore.regs.get r = s.regs.get r := by
    have h4 : s4.regs.get r = s.regs.get r := by
      simp only [s4, s3, s2, s1, shifted, next, put,
        Regs.get_set_ne _ _ _ _ (Ne.symm hc), Regs.get_set_ne _ _ _ _ (Ne.symm hr)]
    dsimp only [inStore]
    split
    · exact h4
    · exact (Regs.get_set_ne _ _ _ _ (Ne.symm hr)).trans h4
  have memS : inStore.mem = s.mem := by dsimp only [inStore]; split <;> rfl
  have fpS : floatingState inStore = floatingState s := by dsimp only [inStore]; split <;> rfl
  have dfS : inStore.flags.df = s.flags.df := by dsimp only [inStore]; split <;> rfl
  have hstore : inStore.regs.get .rax = outputWord m a := by
    by_cases h : high m a = 0
    · have saved1 : s4.regs.get .rax = epoch <<< shift p := by
        simp only [s4, shifted, next, put, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.rax),
          s3, Regs.get_set_same]
      dsimp only [inStore]
      rw [outputWord, ite_eq_left h, ite_eq_left h]
      exact saved1
    · dsimp only [inStore]
      rw [outputWord, ite_eq_right h, ite_eq_right h]
      exact Regs.get_set_same s5.regs .rax _
  have atStore : ∃ t, Prefix e inStore t [⟨false, addr a.epoch, 8⟩] ∧
      t = ((branchPath p (decide (high m a ≠ (0 : Val)))).take ((branchPath p (decide (high m a ≠ (0 : Val)))).length - 3)).map
        (fun (off, i) => (e.base + addr off, i)) := by
    by_cases h : high m a = 0
    · have hs : step fits s4 = inStore := by
        dsimp only [inStore]
        rw [st4, ite_eq_left h, ite_eq_left h]
        rfl
      refine ⟨_, advance ha.1 pr4 code0 hp4 rfl (by decide) hi.live hs (ac := []) rfl rfl, ?_⟩
      simp [branchPath, p, h]
    · have hs : step fits s4 = s5 := by rw [st4, ite_eq_right h]; rfl
      have hw : step setMax s5 = inStore := by
        dsimp only [inStore]
        rw [setMaxStep s5 hi.live, ite_eq_right h]
      have ps := advance ha.1 pr4 code0 hp4 rfl (by decide) hi.live hs (ac := []) rfl rfl
      refine ⟨_, advance ha.1 ps code0 hp5 rfl (by decide) hi.live hw (ac := []) rfl rfl, ?_⟩
      simp [branchPath, p, h, show high m a ≠ 0#64 from h]
  obtain ⟨tr, runStore, trEq⟩ := atStore
  let newMem := s.mem.writeSize .q (addr a.out) (outputWord m a)
  let s6 := next { inStore with mem := newMem } 3
  let s7 := next { put s6 .rax 0 with
    flags := Flags.logic .d 0 (s6.oracle.bits s6.oracle.cursor) s6.flags
    oracle := { s6.oracle with cursor := s6.oracle.cursor + 1 } } 2
  have liveS : Live inStore := by dsimp only [inStore]; split <;> exact hi.live
  have hsRsp := keepReg .rsp (by decide) (by decide)
  have hwout : inStore.regs.get .rsi = addr a.out := (keepReg .rsi (by decide) (by decide)).trans hout
  have st6 : step store inStore = s6 := by rw [storeStep inStore liveS, hwout, hstore, memS]
  have st7 : step setOK s6 = s7 := lantern_db_size.successStep s6 liveS
  have minorFrame (q : Lantern.Reference.Address) (h : ¬ writable m a q) : newMem.read q = s.mem.read q :=
    writeSize_q_unchanged _ _ _ he.outFits q h
  have code1 := keepCode e m a ha _ _ code0 minorFrame
  have hretRead : newMem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    apply readN_congr
    intro j hj
    exact minorFrame _ (hi.stackApart _ (returnSlotIsStack e ha.1.bound hj)).2.2
  have hRet : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
    change canonical (newMem.readSize .q (inStore.regs.get .rsp)) = true
    rw [hsRsp, hretRead]
    exact hi.returnCanonical
  let fin : Cpu := { put s7 .rsp (s7.regs.get .rsp + 8) with
    rip := s7.mem.readSize .q (s7.regs.get .rsp) }
  have st8 : step ret s7 = fin := lantern_db_size.returnStep s7 liveS hRet
  have rn6 := advance ha.1 runStore (memS.symm ▸ code0) hpS
    rfl (by decide) liveS st6 (by rw [storeAccess, hwout]) hsRsp
  have rn7 := advance ha.1 rn6 code1 (pcAdd (e := e) (s := inStore) (off := 23) hpS 3)
    rfl (by decide) liveS st7 (ac := []) rfl hsRsp
  have rn8 := advance ha.1 rn7 code1 (pcAdd (e := e) (s := s6) (off := 26)
    (pcAdd (e := e) (s := inStore) (off := 23) hpS 3) 2)
    rfl (by decide) liveS st8 (ac := [⟨false, s.regs.get .rsp, 8⟩]) (by change [DataAccess.mk false (inStore.regs.get .rsp) 8] = _; rw [hsRsp]) hsRsp
  have trReturn : tr ++ [(e.base + addr 23, store)] ++ [(e.base + addr 26, setOK)] ++
      [(e.base + addr 28, ret)] = path e m a := by
    rw [trEq]
    unfold path branchPath
    by_cases h : high m a = 0 <;> simp [p, h]
  have trBefore : tr ++ [(e.base + addr 23, store)] ++ [(e.base + addr 26, setOK)] =
      (path e m a).dropLast := by rw [← trReturn]; simp
  have memWrite : u64At fin.mem.read a.out = slot m a :=
    (readLE_write8 s.mem a.out (outputWord m a) he.outFits).trans (outputWord_correct m a)
  have ra : fin.regs.get .rax = 0 := rfl
  refine ⟨⟨s7, fin, ?_, ?_, hsRsp, ?_, fun q h => (minorFrame q h).trans (hi.memory q),
    ⟨⟨by change newMem.readSize .q (inStore.regs.get .rsp) = _; rw [hsRsp, hretRead],
      by change inStore.regs.get .rsp + 8 = _; rw [hsRsp], ?_, dfS.trans hi.direction⟩, fpS⟩⟩⟩
  · rw [trReturn] at rn8
    exact rn8
  · rw [← trBefore]
    exact rn7.walked
  · change result m a (fin.regs.get .rax).toNat fin.mem.read
    exact ⟨by rw [ra]; rfl, ⟨(outputWord_correct m a) ▸ (outputWord m a).isLt, memWrite⟩⟩
  · intro g hg
    obtain ⟨hs, hr, hc⟩ := sameSaved g hg
    calc
      fin.regs.get g = inStore.regs.get g := by
        simp only [fin, s7, next, put, s6, Regs.get_set_ne _ _ _ _ (Ne.symm hs),
          Regs.get_set_ne _ _ _ _ (Ne.symm hr)]
      _ = s.regs.get g := keepReg g hr hc

end Lantern.Proofs.X86_64.lantern_finalized_slot
