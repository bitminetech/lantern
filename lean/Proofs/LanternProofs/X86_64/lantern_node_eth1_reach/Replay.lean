import LanternProofs.X86_64.lantern_node_eth1_reach.Execution

namespace Lantern.Proofs.X86_64.lantern_node_eth1_reach

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_node_eth1_reach
open Lantern.Reference Lantern.Reference.NodeEth1Reach Lantern.Proofs.NodeEth1Reach
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false


inductive Exit where
  | productOverflow | doubleOverflow | success
  deriving DecidableEq

def exitFor (m : Memory) (a : Args) : Exit :=
  if 2 ^ 64 ≤ u64At m a.view * u64At m (a.view + 8) then .productOverflow
  else if 2 ^ 64 ≤ seconds m a then .doubleOverflow else .success

def prefixCount : Exit → Nat
  | .productOverflow => 4
  | .doubleOverflow => 6
  | .success => 9

def path (e : Env) (exit : Exit) : List (Val × Instr) :=
  ((program.take (prefixCount exit)).map fun row => (e.base + addr row.1, row.2.1)) ++
  if exit = .success then [] else [(e.base + addr 23, failure), (e.base + addr 28, returnInst)]

def footprint (e : Env) (a : Args) (exit : Exit) : List DataAccess :=
  [⟨false, addr a.view, 8⟩, ⟨false, addr (a.view + 8), 8⟩] ++
  (if exit = .success then [⟨true, addr a.out, 8⟩] else []) ++
  [⟨false, e.cpu.regs.get .rsp, 8⟩]

structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ obs ∈ observe e.cpu (tr.map Prod.snd), obs.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem initial (e : Env) : Prefix e e.cpu [] [] :=
  ⟨.nil _, rfl, by simp [observe]⟩

private theorem advance {e : Env} (hm : Match e)
    {s t : Cpu} {tr : List (Val × Instr)} {acs ac : List DataAccess} {off : Nat} {i : Instr}
    (r : Prefix e s tr acs) (hmem : bytesLoaded rawImage e.base s.mem)
    (hpc : s.rip = e.base + addr off) (hop : instrAt off = some i) (hsz : off + i.len ≤ 29)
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

private theorem returnSlotIsStack (e : Env) (hb : e.bound = 8)
    {j : Nat} (hj : j < 8) : stack e (e.cpu.regs.get .rsp + addr j) := by
  simp only [stack, stackLow, hb]
  have heq : e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - addr 8) =
      addr j := by bv_omega
  rw [heq, exactWord (by omega)]
  exact hj

private theorem codePreserved (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : Entry m a) (v : Val) :
    bytesLoaded rawImage e.base (e.cpu.mem.writeSize .q (addr a.out) v) := by
  rcases ha with ⟨hm, hav⟩
  have hl := hav.loaded
  rw [hm.loaded] at hl
  refine ⟨hl.1, fun i => ⟨(hl.2 i).1, ?_⟩⟩
  have hi : i.val < 29 := by simpa only [imageSize] using i.isLt
  have hc : code e (e.base + addr i.val) := by
    unfold code
    rw [show e.base + addr i.val - e.base = addr i.val by bv_omega,
      exactWord (by omega), hm.size]
    exact i.isLt
  exact (writeSize_q_unchanged _ _ _ he.outFits _
    (fun hw => hav.dataApart _ hw hc)).trans (hl.2 i).2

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

private theorem retReadPreserved (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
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
  runPrefix : Prefix e final (path e (exitFor m a)) (footprint e a (exitFor m a))
  memory : final.mem = if exitFor m a = .success then
    e.cpu.mem.writeSize .q (addr a.out)
      (addr (seconds m a)) else e.cpu.mem
  status : final.regs.get .rax = if exitFor m a = .success then 0 else 4
  returnAbi : Returned e final ∧ floatingState final = floatingState e.cpu
  returnLive : Live final

private theorem failAt (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {s : Cpu} {tr : List (Val × Instr)} {acs : List DataAccess}
    (past : Prefix e s tr acs) (hpc : s.rip = e.base + addr 23)
    (hpath : path e (exitFor m a) = tr ++ [(e.base + addr 23, failure), (e.base + addr 28, returnInst)])
    (hacs : footprint e a (exitFor m a) = acs ++ [⟨false, e.cpu.regs.get .rsp, 8⟩])
    (hexit : exitFor m a ≠ .success)
    (hmem : s.mem = e.cpu.mem) (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hreg : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hfp : floatingState s = floatingState e.cpu) (hdf : s.flags.df = false) (hlive : Live s) :
    Nonempty (Replay e m a) := by
  have hcode : bytesLoaded rawImage e.base s.mem := by
    rw [hmem, ← ha.1.loaded]
    exact ha.2.loaded
  let q := next (put s .rax 4) 5
  have hsetq : step failure s = q := movImmStep s .rax 4 hlive
  have hpq : q.rip = e.base + addr 28 := by
    change s.rip + 5 = _
    rw [hpc, BitVec.add_assoc]
    rfl
  have hspq : q.regs.get .rsp = e.cpu.regs.get .rsp := hsp
  have hret : canonical (q.mem.readSize .q (q.regs.get .rsp)) = true := by
    change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [hmem, hsp]
    exact ha.2.returnCanonical
  let out := { put q .rsp (q.regs.get .rsp + 8) with rip := q.mem.readSize .q (q.regs.get .rsp) }
  have hfin : step returnInst q = out := returnStep q hlive hret
  have p1 := advance ha.1 past hcode hpc (show instrAt 23 = some failure by rfl)
    (by decide : 23 + failure.len ≤ 29) hlive hsetq (show accessOf failure s = [] by rfl) hsp
  have hretAccess : accessOf returnInst q = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    change [DataAccess.mk false (q.regs.get .rsp) 8] = _
    rw [hspq]
  have p2 := advance ha.1 p1 hcode hpq (show instrAt 28 = some returnInst by rfl)
    (by decide : 28 + returnInst.len ≤ 29) hlive hfin hretAccess hspq
  refine ⟨⟨out, ?_, ?_, ?_, ?_, hlive⟩⟩
  · rw [hpath, hacs]
    simpa only [List.append_nil, List.append_assoc, List.singleton_append] using p2
  · rw [ite_eq_right hexit]
    exact hmem
  · rw [ite_eq_right hexit]
    rfl
  · refine ⟨⟨?_, ?_, ?_, hdf⟩, hfp⟩
    · change s.mem.readSize .q (s.regs.get .rsp) = _
      rw [hmem, hsp]
    · change s.regs.get .rsp + 8 = _
      rw [hsp]
    · intro g hg
      have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
        simpa [sysvCalleeSaved] using hg
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hreg _ hg

private theorem branchStep {s : Cpu} {off d : Nat} (c : Cc) (e : Env)
    (hpc : s.rip = e.base + addr off) (h : Live s)
    (hc : canonical (e.base + addr 23) = true) (hd : off + 2 + d = 23) (take : Bool)
    (htake : c.eval s.flags = take) :
    step ⟨.jcc c (addr d), 2⟩ s =
      { s with rip := e.base + addr (if take then 23 else off + 2) } := by
  have hdest : s.rip + addr 2 + addr d = e.base + addr 23 := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, hd]
  rw [step_jcc c (addr d) h (fun _ => by rwa [hdest]), htake]
  cases take
  · simp [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa using hdest

private theorem addr_zero_iff {n : Nat} (hn : n < 2 ^ 64) : addr n = 0#64 ↔ n = 0 := by
  rw [BitVec.toNat_eq, exactWord hn]
  rfl

private theorem mulLow {n v : Nat} (hn : n < 2 ^ 64) (hv : v < 2 ^ 64) :
    (Value.mulPair .q (addr n) (addr v)).1 = addr (n * v) := by
  rw [BitVec.toNat_eq]
  simp [Value.mulPair, uval_q, Size.bits, exactWord hn, exactWord hv, BitVec.toNat_ofNat]

private theorem mulCarry {n v : Nat} (hn : n < 2 ^ 64) (hv : v < 2 ^ 64) :
    Value.mulOverflow .q (addr n) (addr v) = decide (2 ^ 64 ≤ n * v) := by
  change ((addr ((Value.uval .q (addr n) * Value.uval .q (addr v)) / 2 ^ 64) : Val) != 0) = _
  simp only [uval_q, exactWord hn, exactWord hv, bne_iff_ne]
  have bound : n * v < 2 ^ 128 := by
    have hh := Nat.mul_lt_mul_of_lt_of_lt hn hv
    exact hh
  by_cases h : 2 ^ 64 ≤ n * v
  · have hz : addr (n * v / 2 ^ 64) ≠ 0#64 :=
      fun hh => by have := (addr_zero_iff (by omega)).mp hh; omega
    simp [h, hz]
  · have hz : addr (n * v / 2 ^ 64) = 0#64 :=
      (addr_zero_iff (by omega)).mpr (by omega)
    simp [h, hz]

private theorem addCarryFlag {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (f : Flags) :
    (Flags.add .q (addr x) (addr y) f).cf = decide (2 ^ 64 ≤ x + y) := by
  simp [Flags.add, Flags.addCF, Size.bits, uval_q, exactWord hx, exactWord hy]

theorem pathCloses (e : Env) (exit : Exit) : closes 0 (path e exit) = true := by
  cases exit <;> rfl

theorem pathLength (e : Env) (exit : Exit) : (path e exit).length ≤ 9 := by
  simp only [path, List.length_append, List.length_map, List.length_take]
  cases exit <;> simp [prefixCount, program]

private theorem regsPreserved {s t : Cpu}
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


theorem replay (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : Entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨hm,hav⟩ := ha
  have hcode : bytesLoaded rawImage e.base e.cpu.mem := hm.loaded ▸ hav.loaded
  have hc := bytesLoaded_canonical_at hcode 23 (by rw [imageSize]; decide)
  have live := hav.live
  have sp : e.cpu.regs.get .rsp = e.cpu.regs.get .rsp := rfl
  have hin : e.cpu.regs.get .rdi = addr a.view := hav.argValues 0 (by simp [argsList])
  have hout : e.cpu.regs.get .rsi = addr a.out := hav.argValues 1 (by simp [argsList])
  obtain ⟨x,xEq⟩ : ∃ x, x = u64At m a.view := ⟨_, rfl⟩
  obtain ⟨y,yEq⟩ : ∃ y, y = u64At m (a.view + 8) := ⟨_, rfl⟩
  have hx : x < 2 ^ 64 := xEq.symm ▸ SeenSize.u64At_lt _ _
  have hy : y < 2 ^ 64 := yEq.symm ▸ SeenSize.u64At_lt _ _
  have hf := he.viewFit
  unfold Fits viewBytes at hf
  have fit0 : Fits a.view 8 := by unfold Fits; omega
  have fit8 : Fits (a.view + 8) 8 := by unfold Fits; omega
  have pc0 : e.cpu.rip = e.base + addr 0 := by rw [← hm.offset]; exact hav.pc
  let s3 := next (put e.cpu .rax (addr x)) 3
  have st0 : step loadSeconds e.cpu = s3 := by
    rw [movMemStep e.cpu .rax 0 3 live, hin, show addr a.view + (0 : Val) = addr a.view from BitVec.add_zero _,
      readSize_q_eq_ofNat_u64At _ _ _ hav.memory fit0, ← xEq]
    rfl
  have pc3 : s3.rip = e.base + addr 3 := by
    change e.cpu.rip + 3 = _
    rw [pc0, BitVec.add_assoc]; rfl
  have ac0 : accessOf loadSeconds e.cpu = [⟨false, addr a.view, 8⟩] := by
    change [DataAccess.mk false (e.cpu.regs.get .rdi + 0 + 0) 8] = _
    simp [hin]
  have p3 := advance hm (initial e) hcode pc0 (show instrAt 0 = some loadSeconds by rfl)
    (by decide : 0 + loadSeconds.len ≤ 29) live st0 ac0 sp
  let s7 := next (put s3 .rcx (addr y)) 4
  have st3 : step loadDistance s3 = s7 := by
    rw [movMemStep s3 .rcx 8 4 live]
    change next (put s3 .rcx (e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 8))) 4 = _
    rw [hin, show addr a.view + (8 : Val) = addr (a.view + 8) from (BitVec.ofNat_add _ _).symm,
      readSize_q_eq_ofNat_u64At _ _ _ hav.memory fit8, ← yEq]
  have pc7 : s7.rip = e.base + addr 7 := by
    change s3.rip + 4 = _
    rw [pc3, BitVec.add_assoc]; rfl
  have ac3 : accessOf loadDistance s3 = [⟨false, addr (a.view + 8), 8⟩] := by
    change [DataAccess.mk false (e.cpu.regs.get .rdi + 0 + 8) 8] = _
    rw [hin, show addr a.view + (0 : Val) = addr a.view from BitVec.add_zero _, show addr a.view + (8 : Val) = addr (a.view + 8) from (BitVec.ofNat_add _ _).symm]
  have p7 := advance hm p3 hcode pc3 (show instrAt 3 = some loadDistance by rfl)
    (by decide : 3 + loadDistance.len ≤ 29) live st3 ac3 sp
  let s10 := next { put (put s7 .rax (addr (x * y))) .rdx
      (Value.mulPair .q (addr x) (addr y)).2 with
    flags := Flags.mulFlags (decide (2 ^ 64 ≤ x * y))
      (s7.oracle.bits s7.oracle.cursor) (s7.oracle.bits (s7.oracle.cursor + 1))
      (s7.oracle.bits (s7.oracle.cursor + 2)) (s7.oracle.bits (s7.oracle.cursor + 3)) s7.flags
    oracle := { s7.oracle with cursor := s7.oracle.cursor + 4 } } 3
  have st7 : step mulNodes s7 = s10 := by
    rw [mulNodesStep s7 live]
    change next { put (put s7 .rax (Value.mulPair .q (addr x) (addr y)).1) .rdx
      (Value.mulPair .q (addr x) (addr y)).2 with
      flags := Flags.mulFlags (Value.mulOverflow .q (addr x) (addr y)) _ _ _ _ _
      oracle := _ } 3 = _
    rw [mulLow hx hy, mulCarry hx hy]
  have pc10 : s10.rip = e.base + addr 10 := by
    change s7.rip + 3 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have p10 := advance hm p7 hcode pc7 (show instrAt 7 = some mulNodes by rfl)
    (by decide : 7 + mulNodes.len ≤ 29) live st7 (show accessOf mulNodes s7 = [] by rfl) sp
  have cond10 : (.o : Cc).eval s10.flags = decide (2 ^ 64 ≤ x * y) := by
    rfl
  by_cases hb10 : 2 ^ 64 ≤ x * y
  · let f := { s10 with rip := e.base + addr 23 }
    have hst : step joMul s10 = f := branchStep .o e pc10 live hc
      (by decide : 10 + 2 + 11 = 23) true (by rw [cond10, decide_eq_true hb10])
    have pf := advance hm p10 hcode pc10 (show instrAt 10 = some joMul by rfl)
      (by decide : 10 + joMul.len ≤ 29) live hst (show accessOf joMul s10 = [] by rfl) sp
    have hexit : exitFor m a = .productOverflow := by
      rw [exitFor, seconds, ← xEq, ← yEq]
      simp only [hb10, ite_true, ite_false]
    refine failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ rfl sp ?_ rfl hav.direction live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · exact regsPreserved (s := f) (t := e.cpu) rfl rfl rfl rfl rfl rfl
  let s12 := { s10 with rip := e.base + addr 12 }
  have st10 : step joMul s10 = s12 := branchStep .o e pc10 live hc
    (by decide : 10 + 2 + 11 = 23) false (by rw [cond10, decide_eq_false hb10])
  have pc12 : s12.rip = e.base + addr 12 := rfl
  have p12 := advance hm p10 hcode pc10 (show instrAt 10 = some joMul by rfl)
    (by decide : 10 + joMul.len ≤ 29) live st10 (show accessOf joMul s10 = [] by rfl) sp

  let s15 := next { put s12 .rax (addr (x * y * 2)) with
    flags := Flags.add .q (addr (x * y)) (addr (x * y)) s12.flags } 3
  have st12 : step doubleLow s12 = s15 := by
    rw [doubleLowStep s12 live]
    change next { put s12 .rax (addr (x * y) + addr (x * y)) with
      flags := Flags.add .q (addr (x * y)) (addr (x * y)) s12.flags } 3 = _
    rw [← BitVec.ofNat_add, ← Nat.mul_two]
  have pc15 : s15.rip = e.base + addr 15 := by
    change s12.rip + 3 = _
    rw [pc12, BitVec.add_assoc]; rfl
  have p15 := advance hm p12 hcode pc12 (show instrAt 12 = some doubleLow by rfl)
    (by decide : 12 + doubleLow.len ≤ 29) live st12 (show accessOf doubleLow s12 = [] by rfl) sp
  have cond15 : (.b : Cc).eval s15.flags = decide (2 ^ 64 ≤ x * y * 2) := by

    change (Flags.add .q (addr (x * y)) (addr (x * y)) _).cf = _
    rw [addCarryFlag (Nat.lt_of_not_ge hb10) (Nat.lt_of_not_ge hb10), Nat.mul_two]
  by_cases hb15 : 2 ^ 64 ≤ x * y * 2
  · let f := { s15 with rip := e.base + addr 23 }
    have hst : step jcDouble s15 = f := branchStep .b e pc15 live hc
      (by decide : 15 + 2 + 6 = 23) true (by rw [cond15, decide_eq_true hb15])
    have pf := advance hm p15 hcode pc15 (show instrAt 15 = some jcDouble by rfl)
      (by decide : 15 + jcDouble.len ≤ 29) live hst (show accessOf jcDouble s15 = [] by rfl) sp
    have hexit : exitFor m a = .doubleOverflow := by
      rw [exitFor, seconds, ← xEq, ← yEq]
      simp only [hb10, hb15, ite_true, ite_false]
    refine failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ rfl sp ?_ rfl hav.direction live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · exact regsPreserved (s := f) (t := e.cpu) rfl rfl rfl rfl rfl rfl
  let s17 := { s15 with rip := e.base + addr 17 }
  have st15 : step jcDouble s15 = s17 := branchStep .b e pc15 live hc
    (by decide : 15 + 2 + 6 = 23) false (by rw [cond15, decide_eq_false hb15])
  have pc17 : s17.rip = e.base + addr 17 := rfl
  have p17 := advance hm p15 hcode pc15 (show instrAt 15 = some jcDouble by rfl)
    (by decide : 15 + jcDouble.len ≤ 29) live st15 (show accessOf jcDouble s15 = [] by rfl) sp
  let sizeWord := addr (x * y * 2)
  let s20 := next { s17 with mem := e.cpu.mem.writeSize .q (addr a.out) sizeWord } 3
  have st17 : step storeSize s17 = s20 := by
    rw [storeStep s17 live]
    change next { s17 with mem := e.cpu.mem.writeSize .q (e.cpu.regs.get .rsi) sizeWord } 3 = _
    rw [hout]
  have pc20 : s20.rip = e.base + addr 20 := by
    change s17.rip + 3 = _
    rw [pc17, BitVec.add_assoc]
    rfl
  have ac17 : accessOf storeSize s17 = [⟨true, addr a.out, 8⟩] := by
    change [DataAccess.mk true (e.cpu.regs.get .rsi + 0 + 0) 8] = _
    simp [hout]
  have p20 := advance hm p17 hcode pc17 (show instrAt 17 = some storeSize by rfl)
    (by decide : 17 + storeSize.len ≤ 29) live st17 ac17 sp
  have hstored : bytesLoaded rawImage e.base s20.mem := codePreserved e m a ⟨hm, hav⟩ he sizeWord
  let s22 := next { put s20 .rax 0 with
    flags := Flags.logic .d 0 (s20.oracle.bits s20.oracle.cursor) s20.flags
    oracle := { s20.oracle with cursor := s20.oracle.cursor + 1 } } 2
  have st20 : step success s20 = s22 := successStep s20 live
  have pc22 : s22.rip = e.base + addr 22 := by
    change s20.rip + 2 = _
    rw [pc20, BitVec.add_assoc]
    rfl
  have p22 := advance hm p20 hstored pc20 (show instrAt 20 = some success by rfl)
    (by decide : 20 + success.len ≤ 29) live st20 (show accessOf success s20 = [] by rfl) sp
  have hReadRet : s22.mem.readSize .q (s22.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    change (e.cpu.mem.writeSize .q (addr a.out) sizeWord).readSize .q (e.cpu.regs.get .rsp) = _
    exact retReadPreserved e m a ⟨hm, hav⟩ he sizeWord
  let final := { put s22 .rsp (e.cpu.regs.get .rsp + 8) with
    rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) }
  have hs64 : s22.regs.get .rsp = e.cpu.regs.get .rsp := sp
  have hfinal : step returnInst s22 = final := by
    rw [returnStep s22 live (by rw [hReadRet]; exact hav.returnCanonical), hReadRet, hs64]
  have pFinal := advance hm p22 hstored pc22 (show instrAt 22 = some returnInst by rfl)
    (by decide : 22 + returnInst.len ≤ 29) live hfinal
    (show accessOf returnInst s22 = [⟨false, e.cpu.regs.get .rsp, 8⟩] by
      change [DataAccess.mk false (e.cpu.regs.get .rsp) 8] = _
      rfl) sp

  have hexit : exitFor m a = .success := by
    rw [exitFor, seconds, ← xEq, ← yEq]
    simp only [hb10, hb15, ite_false]
  refine ⟨⟨final, ?_, ?_, ?_, ?_, live⟩⟩
  · rw [hexit]; exact pFinal
  · rw [hexit, ite_eq_left rfl, seconds, ← xEq, ← yEq]
  · rw [hexit]; rfl
  · exact ⟨⟨rfl, rfl, regsPreserved (s := final) (t := e.cpu) rfl rfl rfl rfl rfl rfl,
      hav.direction⟩, rfl⟩

end Lantern.Proofs.X86_64.lantern_node_eth1_reach
