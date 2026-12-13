import LanternProofs.X86_64.lantern_db_size.Execution

namespace Lantern.Proofs.X86_64.lantern_db_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_db_size
open Lantern.Reference Lantern.Reference.DbSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 24000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def prefixCount : Exit → Nat
  | .zeroRoots => 3
  | .invalidRoots => 6
  | .rootOverflow => 9
  | .slotOverflow => 14
  | .partsOverflow => 16
  | .fixedOverflow => 18
  | .success => 21

def path (e : Env) (exit : Exit) : List (Val × Instr) :=
  ((program.take (prefixCount exit)).map fun row => (e.base + addr row.1, row.2.1)) ++
  if exit = .success then [] else [(e.base + addr 65, failure), (e.base + addr 70, returnInst)]

def readsSlots (exit : Exit) : Bool := prefixCount exit ≥ 14

def footprint (e : Env) (a : Args) (exit : Exit) : List DataAccess :=
  [⟨false, addr (a.room + 8), 8⟩] ++
  (if readsSlots exit then [⟨false, addr a.room, 8⟩] else []) ++
  (if exit = .success then [⟨true, addr a.size, 8⟩] else []) ++
  [⟨false, e.cpu.regs.get .rsp, 8⟩]

structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ obs ∈ observe e.cpu (tr.map Prod.snd), obs.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem initial (e : Env) : Prefix e e.cpu [] [] :=
  ⟨.nil _, rfl, by simp [observe]⟩

private theorem advance {e : Env} {p : Preset} (hm : Match e p)
    {s t : Cpu} {tr : List (Val × Instr)} {acs ac : List DataAccess} {off : Nat} {i : Instr}
    (r : Prefix e s tr acs) (hmem : bytesLoaded bytes0 e.base s.mem)
    (hpc : s.rip = e.base + addr off) (hop : instrAt off = some i) (hsz : off + i.len ≤ 71)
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
  rw [heq, addr_exact (by omega)]
  exact hj

private theorem codePreserved (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (v : Val) :
    bytesLoaded bytes0 e.base (e.cpu.mem.writeSize .q (addr a.size) v) := by
  rcases ha with ⟨hm, hav⟩
  have hl := hav.loaded
  rw [hm.loaded] at hl
  refine ⟨hl.1, fun i => ⟨(hl.2 i).1, ?_⟩⟩
  have hi : i.val < 71 := by simpa only [imageSize] using i.isLt
  have hc : code e (e.base + addr i.val) := by
    unfold code
    rw [show e.base + addr i.val - e.base = addr i.val by bv_omega,
      addr_exact (by omega), hm.size]
    exact i.isLt
  exact (writeSize_q_unchanged _ _ _ he.2.2.2.1 _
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
    (he : entry m a) (v : Val) :
    (e.cpu.mem.writeSize .q (addr a.size) v).readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  apply readN_congr
  intro j hj
  have hw : ¬Within a.size 8 (e.cpu.regs.get .rsp + addr j) :=
    (ha.2.stackApart _ (returnSlotIsStack e ha.1.bound (by simpa using hj))).2.2
  exact writeSize_q_unchanged _ _ _ he.2.2.2.1 _ hw

structure Replay (e : Env) (m : Memory) (a : Args) where
  final : Cpu
  runPrefix : Prefix e final (path e (outcome m a)) (footprint e a (outcome m a))
  memory : final.mem = if outcome m a = .success then
    e.cpu.mem.writeSize .q (addr a.size)
      (addr (exactSize (u64At m a.room) (u64At m (a.room + 8)))) else e.cpu.mem
  status : final.regs.get .rax = if outcome m a = .success then 0 else 4
  returnAbi : Returned e final ∧ floatingState final = floatingState e.cpu
  returnLive : Live final

private theorem failAt (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {s : Cpu} {tr : List (Val × Instr)} {acs : List DataAccess}
    (past : Prefix e s tr acs) (hpc : s.rip = e.base + addr 65)
    (hpath : path e (outcome m a) = tr ++ [(e.base + addr 65, failure), (e.base + addr 70, returnInst)])
    (hacs : footprint e a (outcome m a) = acs ++ [⟨false, e.cpu.regs.get .rsp, 8⟩])
    (hexit : outcome m a ≠ .success)
    (hmem : s.mem = e.cpu.mem) (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hreg : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hfp : floatingState s = floatingState e.cpu) (hdf : s.flags.df = false) (hlive : Live s) :
    Nonempty (Replay e m a) := by
  have hcode : bytesLoaded bytes0 e.base s.mem := by
    rw [hmem, ← ha.1.loaded]
    exact ha.2.loaded
  let q := next (put s .rax 4) 5
  have hsetq : step failure s = q := movImmStep s .rax 4 hlive
  have hpq : q.rip = e.base + addr 70 := by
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
  have p1 := advance ha.1 past hcode hpc (show instrAt 65 = some failure by rfl)
    (by decide : 65 + failure.len ≤ 71) hlive hsetq (show accessOf failure s = [] by rfl) hsp
  have hretAccess : accessOf returnInst q = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    change [DataAccess.mk false (q.regs.get .rsp) 8] = _
    rw [hspq]
  have p2 := advance ha.1 p1 hcode hpq (show instrAt 70 = some returnInst by rfl)
    (by decide : 70 + returnInst.len ≤ 71) hlive hfin hretAccess hspq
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
    (hc : canonical (e.base + addr 65) = true) (hd : off + 2 + d = 65) (take : Bool)
    (htake : c.eval s.flags = take) :
    step ⟨.jcc c (addr d), 2⟩ s =
      { s with rip := e.base + addr (if take then 65 else off + 2) } := by
  have hdest : s.rip + addr 2 + addr d = e.base + addr 65 := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, hd]
  rw [step_jcc c (addr d) h (fun _ => by rwa [hdest]), htake]
  cases take
  · simp [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa using hdest

private theorem zfLogic (x : Val) (u : Bool) (f : Flags) :
    (Flags.logic .q x u f).zf = decide (x = 0) := by
  simp only [Flags.logic, Flags.fromResult, Value.isZero, trunc_q]
  by_cases h : x = 0#64 <;> simp [h]

private theorem zfShr (x : Val) (u v w : Bool) (f : Flags) :
    (Flags.shiftFlags .shr .q x (x >>> 61) 61 u v w f).zf = decide (x >>> 61 = 0) := by
  change (Flags.fromResult .q (x >>> 61) f).zf = _
  simp only [Flags.fromResult, Value.isZero, trunc_q]
  by_cases h : x >>> 61 = 0#64 <;> simp [h]

private theorem mulLow {n : Nat} (hn : n < 2 ^ 64) :
    (Value.mulPair .q (addr n) 104).1 = addr (n * 104) := by
  rw [BitVec.toNat_eq]
  simp [Value.mulPair, uval_q, Size.bits, addr_exact hn, BitVec.toNat_ofNat]

private theorem mulCarry {n : Nat} (hn : n < 2 ^ 64) :
    Value.mulOverflow .q (addr n) 104 = decide (2 ^ 64 ≤ n * 104) := by
  change ((addr ((Value.uval .q (addr n) * Value.uval .q 104) / 2 ^ 64) : Val) != 0) = _
  simp only [uval_q, addr_exact hn, show (104#64).toNat = 104 by decide, bne_iff_ne]
  by_cases h : 2 ^ 64 ≤ n * 104
  · have hz : addr (n * 104 / 2 ^ 64) ≠ 0#64 :=
      fun hh => by have := (addr_zero_iff (by omega)).mp hh; omega
    simp [h, hz]
  · have hz : addr (n * 104 / 2 ^ 64) = 0#64 :=
      (addr_zero_iff (by omega)).mpr (by omega)
    simp [h, hz]

private theorem addCarryFlag {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (f : Flags) :
    (Flags.add .q (addr x) (addr y) f).cf = decide (2 ^ 64 ≤ x + y) := by
  simp [Flags.add, Flags.addCF, Size.bits, uval_q, addr_exact hx, addr_exact hy]

theorem pathCloses (e : Env) (exit : Exit) : closes 0 (path e exit) = true := by
  cases exit <;> rfl

theorem pathLength (e : Env) (exit : Exit) : (path e exit).length ≤ 21 := by
  simp only [path, List.length_append, List.length_map, List.length_take]
  cases exit <;> simp [prefixCount, program]

private def firstSteps (e : Env) (n : Nat) : List (Val × Instr) :=
  (program.take n).map fun row => (e.base + addr row.1, row.2.1)

private def rootRead (a : Args) : DataAccess := ⟨false, addr (a.room + 8), 8⟩
private def slotRead (a : Args) : DataAccess := ⟨false, addr a.room, 8⟩

private structure CoreEq (e : Env) (s : Cpu) : Prop where
  mem : s.mem = e.cpu.mem
  sp : s.regs.get .rsp = e.cpu.regs.get .rsp
  inPtr : s.regs.get .rdi = e.cpu.regs.get .rdi
  outPtr : s.regs.get .rsi = e.cpu.regs.get .rsi
  saved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = false
  live : Live s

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

private theorem replayAdds (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (slots roots : Nat)
    (slotsEq : slots = u64At m a.room) (rootsEq : roots = u64At m (a.room + 8))
    (hz : roots ≠ 0) (hp : roots.isPowerOfTwo) (hbRoot : ¬2 ^ 64 ≤ roots * 8)
    (hbSlot : ¬2 ^ 64 ≤ slots * 104)
    (s48 : Cpu) (p48 : Prefix e s48 (firstSteps e 14) [rootRead a, slotRead a])
    (pc48 : s48.rip = e.base + addr 48) (core : CoreEq e s48)
    (partRoots : s48.regs.get .r8 = addr (roots * 8))
    (partSlots : s48.regs.get .rax = addr (slots * 104)) :
    Nonempty (Replay e m a) := by
  obtain ⟨hm, hav⟩ := ha
  let b := s48
  have hcode : bytesLoaded bytes0 e.base b.mem := by
    rw [core.mem, ← hm.loaded]
    exact hav.loaded
  have hc := bytesLoaded_canonical_at hcode 65 (by rw [imageSize]; decide)
  have hout : b.regs.get .rsi = addr a.size := core.outPtr.trans (hav.argValues 1 (by simp [argsList]))
  have live := core.live
  have sp := core.sp
  let s51 := next { put s48 .r8 (addr (roots * 8 + slots * 104)) with
    flags := Flags.add .q (addr (roots * 8)) (addr (slots * 104)) s48.flags } 3
  have st48 : step addParts s48 = s51 := by
    rw [addPartsStep s48 live, partRoots, partSlots]
    change next { put s48 .r8 (addr (roots * 8) + addr (slots * 104)) with
      flags := Flags.add .q (addr (roots * 8)) (addr (slots * 104)) s48.flags } 3 = _
    rw [← BitVec.ofNat_add]
  have pc51 : s51.rip = e.base + addr 51 := by
    change s48.rip + 3 = _
    rw [pc48, BitVec.add_assoc]
    rfl
  have p51 := advance hm p48 hcode pc48 (show instrAt 48 = some addParts by rfl)
    (by decide : 48 + addParts.len ≤ 71) live st48 (show accessOf addParts s48 = [] by rfl) sp
  by_cases hbParts : 2 ^ 64 ≤ roots * 8 + slots * 104
  · let f := { s51 with rip := e.base + addr 65 }
    have hb : (.b : Cc).eval s51.flags = true := by
      change (Flags.add .q (addr (roots * 8)) (addr (slots * 104)) _).cf = _
      rw [addCarryFlag (Nat.lt_of_not_ge hbRoot) (Nat.lt_of_not_ge hbSlot)]
      simp [hbParts]
    have hst : step jcParts s51 = f := branchStep .b e pc51 live hc
      (by decide : 51 + 2 + 12 = 65) true hb
    have pf := advance hm p51 hcode pc51 (show instrAt 51 = some jcParts by rfl)
      (by decide : 51 + jcParts.len ≤ 71) live hst (show accessOf jcParts s51 = [] by rfl) sp
    have hexit : outcome m a = .partsOverflow := by
      change exitFor (u64At m a.room) (u64At m (a.room + 8)) = _
      rw [← slotsEq, ← rootsEq]
      simp [exitFor, hz, hp, hbRoot, hbSlot, hbParts]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ core.mem sp ?_ core.fp core.df live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · exact regsPreserved (s := f) (t := e.cpu)
        (core.saved .rbx (by simp [sysvCalleeSaved])) (core.saved .rbp (by simp [sysvCalleeSaved]))
        (core.saved .r12 (by simp [sysvCalleeSaved])) (core.saved .r13 (by simp [sysvCalleeSaved]))
        (core.saved .r14 (by simp [sysvCalleeSaved])) (core.saved .r15 (by simp [sysvCalleeSaved]))
  let s53 := { s51 with rip := e.base + addr 53 }
  have hb51 : (.b : Cc).eval s51.flags = false := by
    change (Flags.add .q (addr (roots * 8)) (addr (slots * 104)) _).cf = _
    rw [addCarryFlag (Nat.lt_of_not_ge hbRoot) (Nat.lt_of_not_ge hbSlot)]
    simp [hbParts]
  have st51 : step jcParts s51 = s53 := branchStep .b e pc51 live hc
    (by decide : 51 + 2 + 12 = 65) false hb51
  have pc53 : s53.rip = e.base + addr 53 := rfl
  have p53 := advance hm p51 hcode pc51 (show instrAt 51 = some jcParts by rfl)
    (by decide : 51 + jcParts.len ≤ 71) live st51 (show accessOf jcParts s51 = [] by rfl) sp
  let s57 := next { put s53 .r8 (addr (exactSize slots roots)) with
    flags := Flags.add .q (addr (roots * 8 + slots * 104)) 64 s53.flags } 4
  have st53 : step addFixed s53 = s57 := by
    rw [addFixedStep s53 live]
    change next { put s53 .r8 (addr (roots * 8 + slots * 104) + addr 64) with
      flags := Flags.add .q (addr (roots * 8 + slots * 104)) 64 s53.flags } 4 = _
    rw [← BitVec.ofNat_add]
    rfl
  have pc57 : s57.rip = e.base + addr 57 := by
    change s53.rip + 4 = _
    rw [pc53, BitVec.add_assoc]
    rfl
  have p57 := advance hm p53 hcode pc53 (show instrAt 53 = some addFixed by rfl)
    (by decide : 53 + addFixed.len ≤ 71) live st53 (show accessOf addFixed s53 = [] by rfl) sp
  by_cases hbFixed : 2 ^ 64 ≤ exactSize slots roots
  · let f := { s57 with rip := e.base + addr 65 }
    have hb : (.b : Cc).eval s57.flags = true := by
      change (Flags.add .q (addr (roots * 8 + slots * 104)) (addr 64) _).cf = _
      rw [addCarryFlag (Nat.lt_of_not_ge hbParts) (by decide : 64 < 2 ^ 64)]
      change decide (2 ^ 64 ≤ exactSize slots roots) = _
      simp [hbFixed]
    have hst : step jcFixed s57 = f := branchStep .b e pc57 live hc
      (by decide : 57 + 2 + 6 = 65) true hb
    have pf := advance hm p57 hcode pc57 (show instrAt 57 = some jcFixed by rfl)
      (by decide : 57 + jcFixed.len ≤ 71) live hst (show accessOf jcFixed s57 = [] by rfl) sp
    have hexit : outcome m a = .fixedOverflow := by
      change exitFor (u64At m a.room) (u64At m (a.room + 8)) = _
      rw [← slotsEq, ← rootsEq]
      simp [exitFor, hz, hp, hbRoot, hbSlot, hbParts, hbFixed]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ core.mem sp ?_ core.fp core.df live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · exact regsPreserved (s := f) (t := e.cpu)
        (core.saved .rbx (by simp [sysvCalleeSaved])) (core.saved .rbp (by simp [sysvCalleeSaved]))
        (core.saved .r12 (by simp [sysvCalleeSaved])) (core.saved .r13 (by simp [sysvCalleeSaved]))
        (core.saved .r14 (by simp [sysvCalleeSaved])) (core.saved .r15 (by simp [sysvCalleeSaved]))
  let s59 := { s57 with rip := e.base + addr 59 }
  have hb57 : (.b : Cc).eval s57.flags = false := by
    change (Flags.add .q (addr (roots * 8 + slots * 104)) (addr 64) _).cf = _
    rw [addCarryFlag (Nat.lt_of_not_ge hbParts) (by decide : 64 < 2 ^ 64)]
    change decide (2 ^ 64 ≤ exactSize slots roots) = _
    simp [hbFixed]
  have st57 : step jcFixed s57 = s59 := branchStep .b e pc57 live hc
    (by decide : 57 + 2 + 6 = 65) false hb57
  have pc59 : s59.rip = e.base + addr 59 := rfl
  have p59 := advance hm p57 hcode pc57 (show instrAt 57 = some jcFixed by rfl)
    (by decide : 57 + jcFixed.len ≤ 71) live st57 (show accessOf jcFixed s57 = [] by rfl) sp
  let sizeWord := addr (exactSize slots roots)
  let s62 := next { s59 with mem := e.cpu.mem.writeSize .q (addr a.size) sizeWord } 3
  have st59 : step storeSize s59 = s62 := by
    rw [storeStep s59 live]
    change next { s59 with mem := b.mem.writeSize .q (b.regs.get .rsi) sizeWord } 3 = _
    rw [hout, core.mem]
  have pc62 : s62.rip = e.base + addr 62 := by
    change s59.rip + 3 = _
    rw [pc59, BitVec.add_assoc]
    rfl
  have ac59 : accessOf storeSize s59 = [⟨true, addr a.size, 8⟩] := by
    change [DataAccess.mk true (b.regs.get .rsi + 0 + 0) 8] = _
    simp [hout]
  have p62 := advance hm p59 hcode pc59 (show instrAt 59 = some storeSize by rfl)
    (by decide : 59 + storeSize.len ≤ 71) live st59 ac59 sp
  have hstored : bytesLoaded bytes0 e.base s62.mem := codePreserved e m a ⟨hm, hav⟩ he sizeWord
  let s64 := next { put s62 .rax 0 with
    flags := Flags.logic .d 0 (s62.oracle.bits s62.oracle.cursor) s62.flags
    oracle := { s62.oracle with cursor := s62.oracle.cursor + 1 } } 2
  have st62 : step success s62 = s64 := successStep s62 live
  have pc64 : s64.rip = e.base + addr 64 := by
    change s62.rip + 2 = _
    rw [pc62, BitVec.add_assoc]
    rfl
  have p64 := advance hm p62 hstored pc62 (show instrAt 62 = some success by rfl)
    (by decide : 62 + success.len ≤ 71) live st62 (show accessOf success s62 = [] by rfl) sp
  have hReadRet : s64.mem.readSize .q (s64.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    change (e.cpu.mem.writeSize .q (addr a.size) sizeWord).readSize .q (b.regs.get .rsp) = _
    rw [sp]
    exact retReadPreserved e m a ⟨hm, hav⟩ he sizeWord
  let final := { put s64 .rsp (e.cpu.regs.get .rsp + 8) with
    rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) }
  have hs64 : s64.regs.get .rsp = e.cpu.regs.get .rsp := sp
  have hfinal : step returnInst s64 = final := by
    rw [returnStep s64 live (by rw [hReadRet]; exact hav.returnCanonical), hReadRet, hs64]
  have pFinal := advance hm p64 hstored pc64 (show instrAt 64 = some returnInst by rfl)
    (by decide : 64 + returnInst.len ≤ 71) live hfinal
    (show accessOf returnInst s64 = [⟨false, e.cpu.regs.get .rsp, 8⟩] by
      change [DataAccess.mk false (b.regs.get .rsp) 8] = _
      rw [sp]) sp
  have hexit : outcome m a = .success := by
    change exitFor (u64At m a.room) (u64At m (a.room + 8)) = _
    rw [← slotsEq, ← rootsEq]
    simp [exitFor, hz, hp, hbRoot, hbSlot, hbParts, hbFixed]
  refine ⟨⟨final, ?_, ?_, ?_, ?_, live⟩⟩
  · rw [hexit]
    exact pFinal
  · rw [hexit, ite_eq_left rfl, ← slotsEq, ← rootsEq]
  · rw [hexit]; rfl
  · exact ⟨⟨rfl, rfl, regsPreserved (s := final) (t := e.cpu)
      (core.saved .rbx (by simp [sysvCalleeSaved])) (core.saved .rbp (by simp [sysvCalleeSaved]))
      (core.saved .r12 (by simp [sysvCalleeSaved])) (core.saved .r13 (by simp [sysvCalleeSaved]))
      (core.saved .r14 (by simp [sysvCalleeSaved])) (core.saved .r15 (by simp [sysvCalleeSaved])), core.df⟩, core.fp⟩

private theorem replayMul (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (slots roots : Nat)
    (slotsEq : slots = u64At m a.room) (rootsEq : roots = u64At m (a.room + 8))
    (hz : roots ≠ 0) (hp : roots.isPowerOfTwo) (hbRoot : ¬2 ^ 64 ≤ roots * 8)
    (s27 : Cpu) (p27 : Prefix e s27 (firstSteps e 9) [rootRead a])
    (pc27 : s27.rip = e.base + addr 27) (core : CoreEq e s27)
    (input : s27.regs.get .rax = addr roots) :
    Nonempty (Replay e m a) := by
  obtain ⟨hm, hav⟩ := ha
  let b := s27
  let slotWord := addr slots
  have hs : slots < 2 ^ 64 := slotsEq.symm ▸ DbSize.u64At_lt m a.room
  have hcode : bytesLoaded bytes0 e.base b.mem := by
    rw [core.mem, ← hm.loaded]
    exact hav.loaded
  have hc := bytesLoaded_canonical_at hcode 65 (by rw [imageSize]; decide)
  have hin : b.regs.get .rdi = addr a.room := core.inPtr.trans (hav.argValues 0 (by simp [argsList]))
  have hsf : Fits a.room 8 := by have := he.2.1; unfold Fits at *; omega
  have hsLoad : b.mem.readSize .q (b.regs.get .rdi) = addr slots := by
    rw [core.mem, hin, slotsEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ hav.memory hsf
  have live := core.live
  have sp := core.sp
  let s35 := next (put s27 .r8 (addr (roots * 8))) 8
  have st27 : step rootBytes s27 = s35 := by
    rw [rootBytesStep s27 live, input]
    change next (put s27 .r8 (addr roots * addr 8)) 8 = _
    rw [← BitVec.ofNat_mul]
  have pc35 : s35.rip = e.base + addr 35 := by
    change s27.rip + 8 = _
    rw [pc27, BitVec.add_assoc]
    rfl
  have p35 := advance hm p27 hcode pc27 (show instrAt 27 = some rootBytes by rfl)
    (by decide : 27 + rootBytes.len ≤ 71) live st27 (show accessOf rootBytes s27 = [] by rfl) sp
  let s38 := next (put s35 .rax slotWord) 3
  have st35 : step loadSlots s35 = s38 := by
    rw [movMemStep s35 0 3 live]
    change next (put s35 .rax (b.mem.readSize .q (b.regs.get .rdi + 0#64))) 3 = s38
    simp only [BitVec.add_zero]
    change next (put s35 .rax (b.mem.readSize .q (b.regs.get .rdi))) 3 = _
    rw [hsLoad]
  have pc38 : s38.rip = e.base + addr 38 := by
    change s35.rip + 3 = _
    rw [pc35, BitVec.add_assoc]
    rfl
  have ac35 : accessOf loadSlots s35 = [⟨false, addr a.room, 8⟩] := by
    change [DataAccess.mk false (b.regs.get .rdi + 0 + 0) 8] = _
    simp [hin]
  have p38 := advance hm p35 hcode pc35 (show instrAt 35 = some loadSlots by rfl)
    (by decide : 35 + loadSlots.len ≤ 71) live st35 ac35 sp
  let s43 := next (put s38 .rcx 104) 5
  have st38 : step loadStride s38 = s43 := movImmStep s38 .rcx 104 live
  have pc43 : s43.rip = e.base + addr 43 := by
    change s38.rip + 5 = _
    rw [pc38, BitVec.add_assoc]
    rfl
  have p43 := advance hm p38 hcode pc38 (show instrAt 38 = some loadStride by rfl)
    (by decide : 38 + loadStride.len ≤ 71) live st38 (show accessOf loadStride s38 = [] by rfl) sp
  let s46 := next { put (put s43 .rax (addr (slots * 104))) .rdx
      (Value.mulPair .q slotWord 104).2 with
    flags := Flags.mulFlags (decide (2 ^ 64 ≤ slots * 104))
      (s43.oracle.bits s43.oracle.cursor) (s43.oracle.bits (s43.oracle.cursor + 1))
      (s43.oracle.bits (s43.oracle.cursor + 2)) (s43.oracle.bits (s43.oracle.cursor + 3)) s43.flags
    oracle := { s43.oracle with cursor := s43.oracle.cursor + 4 } } 3
  have st43 : step mulSlots s43 = s46 := by
    rw [mulSlotsStep s43 live]
    change next { put (put s43 .rax (Value.mulPair .q slotWord 104).1) .rdx
      (Value.mulPair .q slotWord 104).2 with
      flags := Flags.mulFlags (Value.mulOverflow .q slotWord 104) _ _ _ _ _
      oracle := _ } 3 = _
    rw [mulLow hs, mulCarry hs]
  have pc46 : s46.rip = e.base + addr 46 := by
    change s43.rip + 3 = _
    rw [pc43, BitVec.add_assoc]
    rfl
  have p46 := advance hm p43 hcode pc43 (show instrAt 43 = some mulSlots by rfl)
    (by decide : 43 + mulSlots.len ≤ 71) live st43 (show accessOf mulSlots s43 = [] by rfl) sp
  by_cases hbSlot : 2 ^ 64 ≤ slots * 104
  · let f := { s46 with rip := e.base + addr 65 }
    have hb : (.b : Cc).eval s46.flags = true := by
      change decide (2 ^ 64 ≤ slots * 104) = _
      simp [hbSlot]
    have hst : step jcMul s46 = f := branchStep .b e pc46 live hc
      (by decide : 46 + 2 + 17 = 65) true hb
    have pf := advance hm p46 hcode pc46 (show instrAt 46 = some jcMul by rfl)
      (by decide : 46 + jcMul.len ≤ 71) live hst (show accessOf jcMul s46 = [] by rfl) sp
    have hexit : outcome m a = .slotOverflow := by
      change exitFor (u64At m a.room) (u64At m (a.room + 8)) = _
      rw [← slotsEq, ← rootsEq]
      simp [exitFor, hz, hp, hbRoot, hbSlot]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ core.mem sp ?_ core.fp core.df live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · exact regsPreserved (s := f) (t := e.cpu)
        (core.saved .rbx (by simp [sysvCalleeSaved])) (core.saved .rbp (by simp [sysvCalleeSaved]))
        (core.saved .r12 (by simp [sysvCalleeSaved])) (core.saved .r13 (by simp [sysvCalleeSaved]))
        (core.saved .r14 (by simp [sysvCalleeSaved])) (core.saved .r15 (by simp [sysvCalleeSaved]))
  let s48 := { s46 with rip := e.base + addr 48 }
  have hb46 : (.b : Cc).eval s46.flags = false := by
    change decide (2 ^ 64 ≤ slots * 104) = _
    simp [hbSlot]
  have st46 : step jcMul s46 = s48 := branchStep .b e pc46 live hc
    (by decide : 46 + 2 + 17 = 65) false hb46
  have pc48 : s48.rip = e.base + addr 48 := rfl
  have p48 := advance hm p46 hcode pc46 (show instrAt 46 = some jcMul by rfl)
    (by decide : 46 + jcMul.len ≤ 71) live st46 (show accessOf jcMul s46 = [] by rfl) sp
  apply replayAdds e m a ⟨hm, hav⟩ he slots roots slotsEq rootsEq hz hp hbRoot hbSlot
    s48 p48 pc48 ?_ rfl rfl
  exact ⟨core.mem, sp, core.inPtr, core.outPtr, regsPreserved (s := s48) (t := e.cpu)
    (core.saved .rbx (by simp [sysvCalleeSaved])) (core.saved .rbp (by simp [sysvCalleeSaved]))
    (core.saved .r12 (by simp [sysvCalleeSaved])) (core.saved .r13 (by simp [sysvCalleeSaved]))
    (core.saved .r14 (by simp [sysvCalleeSaved])) (core.saved .r15 (by simp [sysvCalleeSaved])), core.fp, core.df, live⟩

theorem replay (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨hm, hav⟩ := ha
  let b := e.cpu
  let slots := u64At m a.room
  let roots := u64At m (a.room + 8)
  have hr : roots < 2 ^ 64 := DbSize.u64At_lt _ _
  have hstart : b.rip = e.base + addr 0 := by rw [hav.pc, hm.offset]
  have hcode : bytesLoaded bytes0 e.base b.mem := by simpa only [hm.loaded] using hav.loaded
  have hc := bytesLoaded_canonical_at hcode 65 (by rw [imageSize]; decide)
  have hin : b.regs.get .rdi = addr a.room := hav.argValues 0 (by simp [argsList])
  have hrf : Fits (a.room + 8) 8 := by have := he.2.1; unfold Fits at *; omega
  have hrLoad : b.mem.readSize .q (b.regs.get .rdi + 8) = addr roots := by
    rw [hin, ← show addr 8 = (8 : Val) by rfl, ← BitVec.ofNat_add]
    exact readSize_q_eq_ofNat_u64At _ _ _ hav.memory hrf
  let rootsWord := addr roots
  let s0 := b
  have p0 : Prefix e s0 [] [] := initial e
  have pc0 : s0.rip = e.base + addr 0 := hstart

  let s4 := next (put s0 .rax rootsWord) 4
  have st0 : step loadRoots s0 = s4 := by
    rw [movMemStep s0 8 4 hav.live]
    change next (put s0 .rax (b.mem.readSize .q (b.regs.get .rdi + 8))) 4 = s4
    rw [hrLoad]
  have pc4 : s4.rip = e.base + addr 4 := by
    change s0.rip + 4 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have ac0 : accessOf loadRoots s0 = [⟨false, addr (a.room + 8), 8⟩] := by
    change [DataAccess.mk false (b.regs.get .rdi + 0 + 8) 8] = _
    have hp : b.regs.get .rdi + 0 + 8 = addr (a.room + 8) := by
      rw [hin]
      change (addr a.room + 0#64) + addr 8 = _
      rw [BitVec.add_zero, ← BitVec.ofNat_add]
    rw [hp]
  have p4 := advance hm p0 hcode pc0 (show instrAt 0 = some loadRoots by rfl)
    (by decide : 0 + loadRoots.len ≤ 71) hav.live st0 ac0 rfl
  let s7 := next { s4 with
    flags := Flags.logic .q rootsWord (s4.oracle.bits s4.oracle.cursor) s4.flags
    oracle := { s4.oracle with cursor := s4.oracle.cursor + 1 } } 3
  have st4 : step testRoots s4 = s7 := by
    rw [testRegStep s4 .rax hav.live]
    change next { s4 with
      flags := Flags.logic .q (rootsWord &&& rootsWord) _ _
      oracle := _ } 3 = _
    rw [BitVec.and_self]
  have pc7 : s7.rip = e.base + addr 7 := by
    change s4.rip + 3 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have p7 := advance hm p4 hcode pc4 (show instrAt 4 = some testRoots by rfl)
    (by decide : 4 + testRoots.len ≤ 71) hav.live st4 (show accessOf testRoots s4 = [] by rfl) rfl
  by_cases hz : roots = 0
  · let f := { s7 with rip := e.base + addr 65 }
    have hb : (.e : Cc).eval s7.flags = true := by
      change (Flags.logic .q rootsWord _ _).zf = _
      rw [zfLogic]
      simp [rootsWord, hz]
    have hst : step jzRoots s7 = f := branchStep .e e pc7 hav.live hc
      (by decide : 7 + 2 + 56 = 65) true hb
    have pf := advance hm p7 hcode pc7 (show instrAt 7 = some jzRoots by rfl)
      (by decide : 7 + jzRoots.len ≤ 71) hav.live hst (show accessOf jzRoots s7 = [] by rfl) rfl
    have hexit : outcome m a = .zeroRoots := by
      change exitFor slots roots = _
      simp [exitFor, hz]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ rfl rfl ?_ rfl hav.direction hav.live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · intro g hg
      have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
        simpa [sysvCalleeSaved] using hg
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let s9 := { s7 with rip := e.base + addr 9 }
  have hb7 : (.e : Cc).eval s7.flags = false := by
    change (Flags.logic .q rootsWord _ _).zf = _
    rw [zfLogic]
    simp [rootsWord, addr_zero_iff hr, hz]
  have st7 : step jzRoots s7 = s9 := branchStep .e e pc7 hav.live hc
    (by decide : 7 + 2 + 56 = 65) false hb7
  have pc9 : s9.rip = e.base + addr 9 := rfl
  have p9 := advance hm p7 hcode pc7 (show instrAt 7 = some jzRoots by rfl)
    (by decide : 7 + jzRoots.len ≤ 71) hav.live st7 (show accessOf jzRoots s7 = [] by rfl) rfl
  let s13 := next (put s9 .rcx (rootsWord - 1)) 4
  have st9 : step priorRoot s9 = s13 := by
    rw [priorRootStep s9 hav.live]
    change next (put s9 .rcx (rootsWord + -(1#64))) 4 = s13
    rw [← BitVec.sub_eq_add_neg]
    rfl
  have pc13 : s13.rip = e.base + addr 13 := by
    change s9.rip + 4 = _
    rw [pc9, BitVec.add_assoc]
    rfl
  have p13 := advance hm p9 hcode pc9 (show instrAt 9 = some priorRoot by rfl)
    (by decide : 9 + priorRoot.len ≤ 71) hav.live st9 (show accessOf priorRoot s9 = [] by rfl) rfl
  let s16 := next { s13 with
    flags := Flags.logic .q (rootsWord &&& (rootsWord - 1)) (s13.oracle.bits s13.oracle.cursor) s13.flags
    oracle := { s13.oracle with cursor := s13.oracle.cursor + 1 } } 3
  have st13 : step testAnd s13 = s16 := testRegStep s13 .rcx hav.live
  have pc16 : s16.rip = e.base + addr 16 := by
    change s13.rip + 3 = _
    rw [pc13, BitVec.add_assoc]
    rfl
  have p16 := advance hm p13 hcode pc13 (show instrAt 13 = some testAnd by rfl)
    (by decide : 13 + testAnd.len ≤ 71) hav.live st13 (show accessOf testAnd s13 = [] by rfl) rfl
  by_cases hp : ¬roots.isPowerOfTwo
  · let f := { s16 with rip := e.base + addr 65 }
    have hb : (.ne : Cc).eval s16.flags = true := by
      change (!(Flags.logic .q (rootsWord &&& (rootsWord - 1)) _ _).zf) = _
      rw [zfLogic]
      simp [rootsWord, rootsTest hr hz, hp]
    have hst : step jnzAnd s16 = f := branchStep .ne e pc16 hav.live hc
      (by decide : 16 + 2 + 47 = 65) true hb
    have pf := advance hm p16 hcode pc16 (show instrAt 16 = some jnzAnd by rfl)
      (by decide : 16 + jnzAnd.len ≤ 71) hav.live hst (show accessOf jnzAnd s16 = [] by rfl) rfl
    have hexit : outcome m a = .invalidRoots := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ rfl rfl ?_ rfl hav.direction hav.live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · intro g hg
      have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
        simpa [sysvCalleeSaved] using hg
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hp : roots.isPowerOfTwo := Classical.not_not.mp hp
  let s18 := { s16 with rip := e.base + addr 18 }
  have hb16 : (.ne : Cc).eval s16.flags = false := by
    change (!(Flags.logic .q (rootsWord &&& (rootsWord - 1)) _ _).zf) = _
    rw [zfLogic]
    simp [rootsWord, rootsTest hr hz, hp]
  have st16 : step jnzAnd s16 = s18 := branchStep .ne e pc16 hav.live hc
    (by decide : 16 + 2 + 47 = 65) false hb16
  have pc18 : s18.rip = e.base + addr 18 := rfl
  have p18 := advance hm p16 hcode pc16 (show instrAt 16 = some jnzAnd by rfl)
    (by decide : 16 + jnzAnd.len ≤ 71) hav.live st16 (show accessOf jnzAnd s16 = [] by rfl) rfl
  let s21 := next (put s18 .rcx rootsWord) 3
  have st18 : step copyRoots s18 = s21 := movRegStep s18 hav.live
  have pc21 : s21.rip = e.base + addr 21 := by
    change s18.rip + 3 = _
    rw [pc18, BitVec.add_assoc]
    rfl
  have p21 := advance hm p18 hcode pc18 (show instrAt 18 = some copyRoots by rfl)
    (by decide : 18 + copyRoots.len ≤ 71) hav.live st18 (show accessOf copyRoots s18 = [] by rfl) rfl
  let s25 := next { put s21 .rcx (rootsWord >>> 61) with
    flags := Flags.shiftFlags .shr .q rootsWord (rootsWord >>> 61) 61
      (s21.oracle.bits s21.oracle.cursor) (s21.oracle.bits (s21.oracle.cursor + 1))
      (s21.oracle.bits (s21.oracle.cursor + 2)) s21.flags
    oracle := { s21.oracle with cursor := s21.oracle.cursor + 3 } } 4
  have st21 : step shiftRoots s21 = s25 := shiftRootsStep s21 hav.live
  have pc25 : s25.rip = e.base + addr 25 := by
    change s21.rip + 4 = _
    rw [pc21, BitVec.add_assoc]
    rfl
  have p25 := advance hm p21 hcode pc21 (show instrAt 21 = some shiftRoots by rfl)
    (by decide : 21 + shiftRoots.len ≤ 71) hav.live st21 (show accessOf shiftRoots s21 = [] by rfl) rfl
  by_cases hbRoot : 2 ^ 64 ≤ roots * 8
  · let f := { s25 with rip := e.base + addr 65 }
    have hb : (.ne : Cc).eval s25.flags = true := by
      change (!(Flags.shiftFlags .shr .q rootsWord (rootsWord >>> 61) 61 _ _ _ _).zf) = _
      rw [zfShr]
      simp [rootsWord, rootBytesHigh hr, Nat.not_lt.mpr hbRoot]
    have hst : step jnzShift s25 = f := branchStep .ne e pc25 hav.live hc
      (by decide : 25 + 2 + 38 = 65) true hb
    have pf := advance hm p25 hcode pc25 (show instrAt 25 = some jnzShift by rfl)
      (by decide : 25 + jnzShift.len ≤ 71) hav.live hst (show accessOf jnzShift s25 = [] by rfl) rfl
    have hexit : outcome m a = .rootOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ rfl rfl ?_ rfl hav.direction hav.live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · intro g hg
      have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
        simpa [sysvCalleeSaved] using hg
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let s27 := { s25 with rip := e.base + addr 27 }
  have hb25 : (.ne : Cc).eval s25.flags = false := by
    change (!(Flags.shiftFlags .shr .q rootsWord (rootsWord >>> 61) 61 _ _ _ _).zf) = _
    rw [zfShr]
    simp [rootsWord, rootBytesHigh hr, Nat.lt_of_not_ge hbRoot]
  have st25 : step jnzShift s25 = s27 := branchStep .ne e pc25 hav.live hc
    (by decide : 25 + 2 + 38 = 65) false hb25
  have pc27 : s27.rip = e.base + addr 27 := rfl
  have p27 := advance hm p25 hcode pc25 (show instrAt 25 = some jnzShift by rfl)
    (by decide : 25 + jnzShift.len ≤ 71) hav.live st25 (show accessOf jnzShift s25 = [] by rfl) rfl
  apply replayMul e m a ⟨hm, hav⟩ he slots roots rfl rfl hz hp hbRoot s27 p27 pc27 ?_ rfl
  exact ⟨rfl, rfl, rfl, rfl, regsPreserved rfl rfl rfl rfl rfl rfl, rfl, hav.direction, hav.live⟩

end Lantern.Proofs.X86_64.lantern_db_size
