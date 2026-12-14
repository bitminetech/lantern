import LanternProofs.X86_64.lantern_store_size.Execution

namespace Lantern.Proofs.X86_64.lantern_store_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_store_size
open Lantern.Reference Lantern.Reference.StoreSize Lantern.Proofs.StoreSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def prefixCount : Exit → Nat
  | .validatorOverflow => 4
  | .nodeOverflow => 9
  | .partsOverflow => 11
  | .fixedOverflow => 13
  | .success => 16

def path (e : Env) (p : Preset) (exit : Exit) : List (Val × Instr) :=
  (((program p).take (prefixCount exit)).map fun row => (e.base + addr row.1, row.2.1)) ++
  if exit = .success then [] else [(e.base + addr 50, failure), (e.base + addr 55, returnInst)]

def readsNodes (exit : Exit) : Bool := prefixCount exit ≥ 9

def footprint (e : Env) (a : Args) (exit : Exit) : List DataAccess :=
  [⟨false, addr (a.room + 8), 8⟩] ++
  (if readsNodes exit then [⟨false, addr a.room, 8⟩] else []) ++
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
    (r : Prefix e s tr acs) (hmem : bytesLoaded (rawImage p) e.base s.mem)
    (hpc : s.rip = e.base + addr off) (hop : instrAt p off = some i) (hsz : off + i.len ≤ 56)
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
    bytesLoaded (rawImage a.preset) e.base (e.cpu.mem.writeSize .q (addr a.size) v) := by
  rcases ha with ⟨hm, hav⟩
  have hl := hav.loaded
  rw [hm.loaded] at hl
  refine ⟨hl.1, fun i => ⟨(hl.2 i).1, ?_⟩⟩
  have hi : i.val < 56 := by simpa only [imageSize] using i.isLt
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
  runPrefix : Prefix e final (path e a.preset (outcome m a)) (footprint e a (outcome m a))
  memory : final.mem = if outcome m a = .success then
    e.cpu.mem.writeSize .q (addr a.size)
      (addr (exactSize a.preset (u64At m a.room) (u64At m (a.room + 8)))) else e.cpu.mem
  status : final.regs.get .rax = if outcome m a = .success then 0 else 4
  returnAbi : Returned e final ∧ floatingState final = floatingState e.cpu
  returnLive : Live final

private theorem failAt (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {s : Cpu} {tr : List (Val × Instr)} {acs : List DataAccess}
    (past : Prefix e s tr acs) (hpc : s.rip = e.base + addr 50)
    (hpath : path e a.preset (outcome m a) = tr ++ [(e.base + addr 50, failure), (e.base + addr 55, returnInst)])
    (hacs : footprint e a (outcome m a) = acs ++ [⟨false, e.cpu.regs.get .rsp, 8⟩])
    (hexit : outcome m a ≠ .success)
    (hmem : s.mem = e.cpu.mem) (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hreg : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hfp : floatingState s = floatingState e.cpu) (hdf : s.flags.df = false) (hlive : Live s) :
    Nonempty (Replay e m a) := by
  have hcode : bytesLoaded (rawImage a.preset) e.base s.mem := by
    rw [hmem, ← ha.1.loaded]
    exact ha.2.loaded
  let q := next (put s .rax 4) 5
  have hsetq : step failure s = q := movImmStep s .rax 4 hlive
  have hpq : q.rip = e.base + addr 55 := by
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
  have p1 := advance ha.1 past hcode hpc (show instrAt a.preset 50 = some failure by rfl)
    (by decide : 50 + failure.len ≤ 56) hlive hsetq (show accessOf failure s = [] by rfl) hsp
  have hretAccess : accessOf returnInst q = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    change [DataAccess.mk false (q.regs.get .rsp) 8] = _
    rw [hspq]
  have p2 := advance ha.1 p1 hcode hpq (show instrAt a.preset 55 = some returnInst by rfl)
    (by decide : 55 + returnInst.len ≤ 56) hlive hfin hretAccess hspq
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
    (hc : canonical (e.base + addr 50) = true) (hd : off + 2 + d = 50) (take : Bool)
    (htake : c.eval s.flags = take) :
    step ⟨.jcc c (addr d), 2⟩ s =
      { s with rip := e.base + addr (if take then 50 else off + 2) } := by
  have hdest : s.rip + addr 2 + addr d = e.base + addr 50 := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, hd]
  rw [step_jcc c (addr d) h (fun _ => by rwa [hdest]), htake]
  cases take
  · simp [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa using hdest

private theorem zfShr (x : Val) (u v w : Bool) (f : Flags) :
    (Flags.shiftFlags .shr .q x (x >>> 59) 59 u v w f).zf = decide (x >>> 59 = 0) := by
  change (Flags.fromResult .q (x >>> 59) f).zf = _
  simp only [Flags.fromResult, Value.isZero, trunc_q]
  by_cases h : x >>> 59 = 0#64 <;> simp [h]

private theorem addr_zero_iff {n : Nat} (hn : n < 2 ^ 64) : addr n = 0#64 ↔ n = 0 := by
  rw [BitVec.toNat_eq, addr_exact hn]
  rfl

private theorem mulLow (p : Preset) {n : Nat} (hn : n < 2 ^ 64) :
    (Value.mulPair .q (addr n) (addr (nodeStride p))).1 = addr (n * nodeStride p) := by
  rw [BitVec.toNat_eq]
  simp [Value.mulPair, uval_q, Size.bits, addr_exact hn, addr_exact (stride_lt p), BitVec.toNat_ofNat]

private theorem mulCarry (p : Preset) {n : Nat} (hn : n < 2 ^ 64) :
    Value.mulOverflow .q (addr n) (addr (nodeStride p)) = decide (2 ^ 64 ≤ n * nodeStride p) := by
  change ((addr ((Value.uval .q (addr n) * Value.uval .q (addr (nodeStride p))) / 2 ^ 64) : Val) != 0) = _
  simp only [uval_q, addr_exact hn, addr_exact (stride_lt p), bne_iff_ne]
  have bound : n * nodeStride p < 2 ^ 128 := by
    cases p <;> simp only [stride_mainnet, stride_minimal] <;> omega
  by_cases h : 2 ^ 64 ≤ n * nodeStride p
  · have hz : addr (n * nodeStride p / 2 ^ 64) ≠ 0#64 :=
      fun hh => by have := (addr_zero_iff (by omega)).mp hh; omega
    simp [h, hz]
  · have hz : addr (n * nodeStride p / 2 ^ 64) = 0#64 :=
      (addr_zero_iff (by omega)).mpr (by omega)
    simp [h, hz]

private theorem addCarryFlag {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (f : Flags) :
    (Flags.add .q (addr x) (addr y) f).cf = decide (2 ^ 64 ≤ x + y) := by
  simp [Flags.add, Flags.addCF, Size.bits, uval_q, addr_exact hx, addr_exact hy]

theorem pathCloses (e : Env) (p : Preset) (exit : Exit) : closes 0 (path e p exit) = true := by
  cases exit <;> rfl

theorem pathLength (e : Env) (p : Preset) (exit : Exit) : (path e p exit).length ≤ 16 := by
  simp only [path, List.length_append, List.length_map, List.length_take]
  cases exit <;> simp [prefixCount, program]

private def firstSteps (e : Env) (p : Preset) (n : Nat) : List (Val × Instr) :=
  ((program p).take n).map fun row => (e.base + addr row.1, row.2.1)

private def validatorRead (a : Args) : DataAccess := ⟨false, addr (a.room + 8), 8⟩
private def nodeRead (a : Args) : DataAccess := ⟨false, addr a.room, 8⟩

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
    (he : entry m a) (nodes validators : Nat)
    (nodesEq : nodes = u64At m a.room) (validatorsEq : validators = u64At m (a.room + 8))
    (hbValidator : ¬2 ^ 64 ≤ validators * 32)
    (hbNode : ¬2 ^ 64 ≤ nodes * nodeStride a.preset)
    (s30 : Cpu) (p30 : Prefix e s30 (firstSteps e a.preset 9) [validatorRead a, nodeRead a])
    (pc30 : s30.rip = e.base + addr 30) (core : CoreEq e s30)
    (partValidators : s30.regs.get .r8 = addr (validators * 32))
    (partNodes : s30.regs.get .rax = addr (nodes * nodeStride a.preset)) :
    Nonempty (Replay e m a) := by
  obtain ⟨hm, hav⟩ := ha
  let b := s30
  have hcode : bytesLoaded (rawImage a.preset) e.base b.mem := by
    rw [core.mem, ← hm.loaded]
    exact hav.loaded
  have hc := bytesLoaded_canonical_at hcode 50 (by rw [imageSize]; decide)
  have hout : b.regs.get .rsi = addr a.size := core.outPtr.trans (hav.argValues 1 (by simp [argsList]))
  have live := core.live
  have sp := core.sp
  let s33 := next { put s30 .r8 (addr (validators * 32 + nodes * nodeStride a.preset)) with
    flags := Flags.add .q (addr (validators * 32)) (addr (nodes * nodeStride a.preset)) s30.flags } 3
  have st30 : step addParts s30 = s33 := by
    rw [addPartsStep s30 live, partValidators, partNodes]
    change next { put s30 .r8 (addr (validators * 32) + addr (nodes * nodeStride a.preset)) with
      flags := Flags.add .q (addr (validators * 32)) (addr (nodes * nodeStride a.preset)) s30.flags } 3 = _
    rw [← BitVec.ofNat_add]
  have pc33 : s33.rip = e.base + addr 33 := by
    change s30.rip + 3 = _
    rw [pc30, BitVec.add_assoc]
    rfl
  have p33 := advance hm p30 hcode pc30 (show instrAt a.preset 30 = some addParts by rfl)
    (by decide : 30 + addParts.len ≤ 56) live st30 (show accessOf addParts s30 = [] by rfl) sp
  by_cases hbParts : 2 ^ 64 ≤ validators * 32 + nodes * nodeStride a.preset
  · let f := { s33 with rip := e.base + addr 50 }
    have hb : (.b : Cc).eval s33.flags = true := by
      change (Flags.add .q (addr (validators * 32)) (addr (nodes * nodeStride a.preset)) _).cf = _
      rw [addCarryFlag (Nat.lt_of_not_ge hbValidator) (Nat.lt_of_not_ge hbNode)]
      simp [hbParts]
    have hst : step jcParts s33 = f := branchStep .b e pc33 live hc
      (by decide : 33 + 2 + 15 = 50) true hb
    have pf := advance hm p33 hcode pc33 (show instrAt a.preset 33 = some jcParts by rfl)
      (by decide : 33 + jcParts.len ≤ 56) live hst (show accessOf jcParts s33 = [] by rfl) sp
    have hexit : outcome m a = .partsOverflow := by
      change exitFor a.preset (u64At m a.room) (u64At m (a.room + 8)) = _
      rw [← nodesEq, ← validatorsEq]
      simp [exitFor, hbValidator, hbNode, hbParts]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ core.mem sp ?_ core.fp core.df live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · exact regsPreserved (s := f) (t := e.cpu)
        (core.saved .rbx (by simp [sysvCalleeSaved])) (core.saved .rbp (by simp [sysvCalleeSaved]))
        (core.saved .r12 (by simp [sysvCalleeSaved])) (core.saved .r13 (by simp [sysvCalleeSaved]))
        (core.saved .r14 (by simp [sysvCalleeSaved])) (core.saved .r15 (by simp [sysvCalleeSaved]))
  let s35 := { s33 with rip := e.base + addr 35 }
  have hb33 : (.b : Cc).eval s33.flags = false := by
    change (Flags.add .q (addr (validators * 32)) (addr (nodes * nodeStride a.preset)) _).cf = _
    rw [addCarryFlag (Nat.lt_of_not_ge hbValidator) (Nat.lt_of_not_ge hbNode)]
    simp [hbParts]
  have st33 : step jcParts s33 = s35 := branchStep .b e pc33 live hc
    (by decide : 33 + 2 + 15 = 50) false hb33
  have pc35 : s35.rip = e.base + addr 35 := rfl
  have p35 := advance hm p33 hcode pc33 (show instrAt a.preset 33 = some jcParts by rfl)
    (by decide : 33 + jcParts.len ≤ 56) live st33 (show accessOf jcParts s33 = [] by rfl) sp
  let s42 := next { put s35 .r8 (addr (exactSize a.preset nodes validators)) with
    flags := Flags.add .q (addr (validators * 32 + nodes * nodeStride a.preset)) 2224 s35.flags } 7
  have st35 : step addFixed s35 = s42 := by
    rw [addFixedStep s35 live]
    change next { put s35 .r8 (addr (validators * 32 + nodes * nodeStride a.preset) + addr 2224) with
      flags := Flags.add .q (addr (validators * 32 + nodes * nodeStride a.preset)) 2224 s35.flags } 7 = _
    rw [← BitVec.ofNat_add]
    rfl
  have pc42 : s42.rip = e.base + addr 42 := by
    change s35.rip + 7 = _
    rw [pc35, BitVec.add_assoc]
    rfl
  have p42 := advance hm p35 hcode pc35 (show instrAt a.preset 35 = some addFixed by rfl)
    (by decide : 35 + addFixed.len ≤ 56) live st35 (show accessOf addFixed s35 = [] by rfl) sp
  by_cases hbFixed : 2 ^ 64 ≤ exactSize a.preset nodes validators
  · let f := { s42 with rip := e.base + addr 50 }
    have hb : (.b : Cc).eval s42.flags = true := by
      change (Flags.add .q (addr (validators * 32 + nodes * nodeStride a.preset)) (addr 2224) _).cf = _
      rw [addCarryFlag (Nat.lt_of_not_ge hbParts) (by decide : 2224 < 2 ^ 64)]
      change decide (2 ^ 64 ≤ exactSize a.preset nodes validators) = _
      simp [hbFixed]
    have hst : step jcFixed s42 = f := branchStep .b e pc42 live hc
      (by decide : 42 + 2 + 6 = 50) true hb
    have pf := advance hm p42 hcode pc42 (show instrAt a.preset 42 = some jcFixed by rfl)
      (by decide : 42 + jcFixed.len ≤ 56) live hst (show accessOf jcFixed s42 = [] by rfl) sp
    have hexit : outcome m a = .fixedOverflow := by
      change exitFor a.preset (u64At m a.room) (u64At m (a.room + 8)) = _
      rw [← nodesEq, ← validatorsEq]
      simp [exitFor, hbValidator, hbNode, hbParts, hbFixed]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ core.mem sp ?_ core.fp core.df live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · exact regsPreserved (s := f) (t := e.cpu)
        (core.saved .rbx (by simp [sysvCalleeSaved])) (core.saved .rbp (by simp [sysvCalleeSaved]))
        (core.saved .r12 (by simp [sysvCalleeSaved])) (core.saved .r13 (by simp [sysvCalleeSaved]))
        (core.saved .r14 (by simp [sysvCalleeSaved])) (core.saved .r15 (by simp [sysvCalleeSaved]))
  let s44 := { s42 with rip := e.base + addr 44 }
  have hb42 : (.b : Cc).eval s42.flags = false := by
    change (Flags.add .q (addr (validators * 32 + nodes * nodeStride a.preset)) (addr 2224) _).cf = _
    rw [addCarryFlag (Nat.lt_of_not_ge hbParts) (by decide : 2224 < 2 ^ 64)]
    change decide (2 ^ 64 ≤ exactSize a.preset nodes validators) = _
    simp [hbFixed]
  have st42 : step jcFixed s42 = s44 := branchStep .b e pc42 live hc
    (by decide : 42 + 2 + 6 = 50) false hb42
  have pc44 : s44.rip = e.base + addr 44 := rfl
  have p44 := advance hm p42 hcode pc42 (show instrAt a.preset 42 = some jcFixed by rfl)
    (by decide : 42 + jcFixed.len ≤ 56) live st42 (show accessOf jcFixed s42 = [] by rfl) sp
  let sizeWord := addr (exactSize a.preset nodes validators)
  let s47 := next { s44 with mem := e.cpu.mem.writeSize .q (addr a.size) sizeWord } 3
  have st44 : step storeSize s44 = s47 := by
    rw [storeStep s44 live]
    change next { s44 with mem := b.mem.writeSize .q (b.regs.get .rsi) sizeWord } 3 = _
    rw [hout, core.mem]
  have pc47 : s47.rip = e.base + addr 47 := by
    change s44.rip + 3 = _
    rw [pc44, BitVec.add_assoc]
    rfl
  have ac44 : accessOf storeSize s44 = [⟨true, addr a.size, 8⟩] := by
    change [DataAccess.mk true (b.regs.get .rsi + 0 + 0) 8] = _
    simp [hout]
  have p47 := advance hm p44 hcode pc44 (show instrAt a.preset 44 = some storeSize by rfl)
    (by decide : 44 + storeSize.len ≤ 56) live st44 ac44 sp
  have hstored : bytesLoaded (rawImage a.preset) e.base s47.mem := codePreserved e m a ⟨hm, hav⟩ he sizeWord
  let s49 := next { put s47 .rax 0 with
    flags := Flags.logic .d 0 (s47.oracle.bits s47.oracle.cursor) s47.flags
    oracle := { s47.oracle with cursor := s47.oracle.cursor + 1 } } 2
  have st47 : step success s47 = s49 := successStep s47 live
  have pc49 : s49.rip = e.base + addr 49 := by
    change s47.rip + 2 = _
    rw [pc47, BitVec.add_assoc]
    rfl
  have p49 := advance hm p47 hstored pc47 (show instrAt a.preset 47 = some success by rfl)
    (by decide : 47 + success.len ≤ 56) live st47 (show accessOf success s47 = [] by rfl) sp
  have hReadRet : s49.mem.readSize .q (s49.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    change (e.cpu.mem.writeSize .q (addr a.size) sizeWord).readSize .q (b.regs.get .rsp) = _
    rw [sp]
    exact retReadPreserved e m a ⟨hm, hav⟩ he sizeWord
  let final := { put s49 .rsp (e.cpu.regs.get .rsp + 8) with
    rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) }
  have hs64 : s49.regs.get .rsp = e.cpu.regs.get .rsp := sp
  have hfinal : step returnInst s49 = final := by
    rw [returnStep s49 live (by rw [hReadRet]; exact hav.returnCanonical), hReadRet, hs64]
  have pFinal := advance hm p49 hstored pc49 (show instrAt a.preset 49 = some returnInst by rfl)
    (by decide : 49 + returnInst.len ≤ 56) live hfinal
    (show accessOf returnInst s49 = [⟨false, e.cpu.regs.get .rsp, 8⟩] by
      change [DataAccess.mk false (b.regs.get .rsp) 8] = _
      rw [sp]) sp
  have hexit : outcome m a = .success := by
    change exitFor a.preset (u64At m a.room) (u64At m (a.room + 8)) = _
    rw [← nodesEq, ← validatorsEq]
    simp [exitFor, hbValidator, hbNode, hbParts, hbFixed]
  refine ⟨⟨final, ?_, ?_, ?_, ?_, live⟩⟩
  · rw [hexit]
    exact pFinal
  · rw [hexit, ite_eq_left rfl, ← nodesEq, ← validatorsEq]
  · rw [hexit]; rfl
  · exact ⟨⟨rfl, rfl, regsPreserved (s := final) (t := e.cpu)
      (core.saved .rbx (by simp [sysvCalleeSaved])) (core.saved .rbp (by simp [sysvCalleeSaved]))
      (core.saved .r12 (by simp [sysvCalleeSaved])) (core.saved .r13 (by simp [sysvCalleeSaved]))
      (core.saved .r14 (by simp [sysvCalleeSaved])) (core.saved .r15 (by simp [sysvCalleeSaved])), core.df⟩, core.fp⟩

private theorem replayMul (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (nodes validators : Nat)
    (nodesEq : nodes = u64At m a.room) (validatorsEq : validators = u64At m (a.room + 8))
    (hbValidator : ¬2 ^ 64 ≤ validators * 32)
    (s13 : Cpu) (p13 : Prefix e s13 (firstSteps e a.preset 4) [validatorRead a])
    (pc13 : s13.rip = e.base + addr 13) (core : CoreEq e s13)
    (input : s13.regs.get .r8 = addr validators) :
    Nonempty (Replay e m a) := by
  obtain ⟨hm, hav⟩ := ha
  let b := s13
  let nodeWord := addr nodes
  have hs : nodes < 2 ^ 64 := nodesEq.symm ▸ StoreSize.u64At_lt m a.room
  have hcode : bytesLoaded (rawImage a.preset) e.base b.mem := by
    rw [core.mem, ← hm.loaded]
    exact hav.loaded
  have hc := bytesLoaded_canonical_at hcode 50 (by rw [imageSize]; decide)
  have hin : b.regs.get .rdi = addr a.room := core.inPtr.trans (hav.argValues 0 (by simp [argsList]))
  have hsf : Fits a.room 8 := by have := he.2.1; unfold Fits at *; omega
  have hsLoad : b.mem.readSize .q (b.regs.get .rdi) = addr nodes := by
    rw [core.mem, hin, nodesEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ hav.memory hsf
  have live := core.live
  have sp := core.sp
  let s17 := next { put s13 .r8 (addr (validators * 32)) with
    flags := Flags.shiftFlags .shl .q (addr validators) (addr (validators * 32)) 5
      (s13.oracle.bits s13.oracle.cursor) (s13.oracle.bits (s13.oracle.cursor + 1))
      (s13.oracle.bits (s13.oracle.cursor + 2)) s13.flags
    oracle := { s13.oracle with cursor := s13.oracle.cursor + 3 } } 4
  have st13 : step validatorBytes s13 = s17 := by
    rw [validatorBytesStep s13 live, input, validatorBytesLow]
  have pc17 : s17.rip = e.base + addr 17 := by
    change s13.rip + 4 = _
    rw [pc13, BitVec.add_assoc]
    rfl
  have p17 := advance hm p13 hcode pc13 (show instrAt a.preset 13 = some validatorBytes by rfl)
    (by decide : 13 + validatorBytes.len ≤ 56) live st13 (show accessOf validatorBytes s13 = [] by rfl) sp
  let s20 := next (put s17 .rax nodeWord) 3
  have st17 : step loadNodes s17 = s20 := by
    rw [movMemStep s17 .rax 0 3 live]
    change next (put s17 .rax (b.mem.readSize .q (b.regs.get .rdi + 0#64))) 3 = s20
    simp only [BitVec.add_zero]
    change next (put s17 .rax (b.mem.readSize .q (b.regs.get .rdi))) 3 = _
    rw [hsLoad]
  have pc20 : s20.rip = e.base + addr 20 := by
    change s17.rip + 3 = _
    rw [pc17, BitVec.add_assoc]
    rfl
  have ac17 : accessOf loadNodes s17 = [⟨false, addr a.room, 8⟩] := by
    change [DataAccess.mk false (b.regs.get .rdi + 0 + 0) 8] = _
    simp [hin]
  have p20 := advance hm p17 hcode pc17 (show instrAt a.preset 17 = some loadNodes by rfl)
    (by decide : 17 + loadNodes.len ≤ 56) live st17 ac17 sp
  let s25 := next (put s20 .rcx (addr (nodeStride a.preset))) 5
  have st20 : step (loadStride a.preset) s20 = s25 := by
    unfold loadStride
    rw [movImmStep s20 .rcx _ live]
    rw [show Value.trunc .d (addr (nodeStride a.preset)) = addr (nodeStride a.preset)
      by cases a.preset <;> decide]
  have pc25 : s25.rip = e.base + addr 25 := by
    change s20.rip + 5 = _
    rw [pc20, BitVec.add_assoc]
    rfl
  have p25 := advance hm p20 hcode pc20 (show instrAt a.preset 20 = some (loadStride a.preset) by rfl)
    (by decide : 20 + 5 ≤ 56) live st20 (show accessOf (loadStride a.preset) s20 = [] by rfl) sp
  let s28 := next { put (put s25 .rax (addr (nodes * nodeStride a.preset))) .rdx
      (Value.mulPair .q nodeWord (addr (nodeStride a.preset))).2 with
    flags := Flags.mulFlags (decide (2 ^ 64 ≤ nodes * nodeStride a.preset))
      (s25.oracle.bits s25.oracle.cursor) (s25.oracle.bits (s25.oracle.cursor + 1))
      (s25.oracle.bits (s25.oracle.cursor + 2)) (s25.oracle.bits (s25.oracle.cursor + 3)) s25.flags
    oracle := { s25.oracle with cursor := s25.oracle.cursor + 4 } } 3
  have st25 : step mulNodes s25 = s28 := by
    rw [mulNodesStep s25 live]
    change next { put (put s25 .rax (Value.mulPair .q nodeWord (addr (nodeStride a.preset))).1) .rdx
      (Value.mulPair .q nodeWord (addr (nodeStride a.preset))).2 with
      flags := Flags.mulFlags (Value.mulOverflow .q nodeWord (addr (nodeStride a.preset))) _ _ _ _ _
      oracle := _ } 3 = _
    rw [mulLow a.preset hs, mulCarry a.preset hs]
  have pc28 : s28.rip = e.base + addr 28 := by
    change s25.rip + 3 = _
    rw [pc25, BitVec.add_assoc]
    rfl
  have p28 := advance hm p25 hcode pc25 (show instrAt a.preset 25 = some mulNodes by rfl)
    (by decide : 25 + mulNodes.len ≤ 56) live st25 (show accessOf mulNodes s25 = [] by rfl) sp
  by_cases hbNode : 2 ^ 64 ≤ nodes * nodeStride a.preset
  · let f := { s28 with rip := e.base + addr 50 }
    have hb : (.b : Cc).eval s28.flags = true := by
      change decide (2 ^ 64 ≤ nodes * nodeStride a.preset) = _
      simp [hbNode]
    have hst : step jcMul s28 = f := branchStep .b e pc28 live hc
      (by decide : 28 + 2 + 20 = 50) true hb
    have pf := advance hm p28 hcode pc28 (show instrAt a.preset 28 = some jcMul by rfl)
      (by decide : 28 + jcMul.len ≤ 56) live hst (show accessOf jcMul s28 = [] by rfl) sp
    have hexit : outcome m a = .nodeOverflow := by
      change exitFor a.preset (u64At m a.room) (u64At m (a.room + 8)) = _
      rw [← nodesEq, ← validatorsEq]
      simp [exitFor, hbValidator, hbNode]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ core.mem sp ?_ core.fp core.df live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · exact regsPreserved (s := f) (t := e.cpu)
        (core.saved .rbx (by simp [sysvCalleeSaved])) (core.saved .rbp (by simp [sysvCalleeSaved]))
        (core.saved .r12 (by simp [sysvCalleeSaved])) (core.saved .r13 (by simp [sysvCalleeSaved]))
        (core.saved .r14 (by simp [sysvCalleeSaved])) (core.saved .r15 (by simp [sysvCalleeSaved]))
  let s30 := { s28 with rip := e.base + addr 30 }
  have hb28 : (.b : Cc).eval s28.flags = false := by
    change decide (2 ^ 64 ≤ nodes * nodeStride a.preset) = _
    simp [hbNode]
  have st28 : step jcMul s28 = s30 := branchStep .b e pc28 live hc
    (by decide : 28 + 2 + 20 = 50) false hb28
  have pc30 : s30.rip = e.base + addr 30 := rfl
  have p30 := advance hm p28 hcode pc28 (show instrAt a.preset 28 = some jcMul by rfl)
    (by decide : 28 + jcMul.len ≤ 56) live st28 (show accessOf jcMul s28 = [] by rfl) sp
  apply replayAdds e m a ⟨hm, hav⟩ he nodes validators nodesEq validatorsEq hbValidator hbNode
    s30 p30 pc30 ?_ rfl rfl
  exact ⟨core.mem, sp, core.inPtr, core.outPtr, regsPreserved (s := s30) (t := e.cpu)
    (core.saved .rbx (by simp [sysvCalleeSaved])) (core.saved .rbp (by simp [sysvCalleeSaved]))
    (core.saved .r12 (by simp [sysvCalleeSaved])) (core.saved .r13 (by simp [sysvCalleeSaved]))
    (core.saved .r14 (by simp [sysvCalleeSaved])) (core.saved .r15 (by simp [sysvCalleeSaved])), core.fp, core.df, live⟩

private theorem replayWords (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (nodes validators : Nat)
    (hNodes : nodes = u64At m a.room) (hValidators : validators = u64At m (a.room + 8)) :
    Nonempty (Replay e m a) := by
  obtain ⟨hm, hav⟩ := ha
  let b := e.cpu
  have hr : validators < 2 ^ 64 := hValidators.symm ▸ StoreSize.u64At_lt m (a.room + 8)
  have hstart : b.rip = e.base + addr 0 := by rw [hav.pc, hm.offset]
  have hcode : bytesLoaded (rawImage a.preset) e.base b.mem := by simpa only [hm.loaded] using hav.loaded
  have hc := bytesLoaded_canonical_at hcode 50 (by rw [imageSize]; decide)
  have hin : b.regs.get .rdi = addr a.room := hav.argValues 0 (by simp [argsList])
  have hrf : Fits (a.room + 8) 8 := by have := he.2.1; unfold Fits at *; omega
  have hrLoad : b.mem.readSize .q (b.regs.get .rdi + 8) = addr validators := by
    rw [hin, ← show addr 8 = (8 : Val) by rfl, ← BitVec.ofNat_add]
    rw [hValidators]
    exact readSize_q_eq_ofNat_u64At _ _ _ hav.memory hrf
  let validatorsWord := addr validators
  let s0 := b
  have p0 : Prefix e s0 [] [] := initial e
  have pc0 : s0.rip = e.base + addr 0 := hstart

  let s4 := next (put s0 .r8 validatorsWord) 4
  have st0 : step loadValidators s0 = s4 := by
    rw [movMemStep s0 .r8 8 4 hav.live]
    change next (put s0 .r8 (b.mem.readSize .q (b.regs.get .rdi + 8))) 4 = s4
    rw [hrLoad]
  have pc4 : s4.rip = e.base + addr 4 := by
    change s0.rip + 4 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have ac0 : accessOf loadValidators s0 = [⟨false, addr (a.room + 8), 8⟩] := by
    change [DataAccess.mk false (b.regs.get .rdi + 0 + 8) 8] = _
    have hp : b.regs.get .rdi + 0 + 8 = addr (a.room + 8) := by
      rw [hin]
      change (addr a.room + 0#64) + addr 8 = _
      rw [BitVec.add_zero, ← BitVec.ofNat_add]
    rw [hp]
  have p4 := advance hm p0 hcode pc0 (show instrAt a.preset 0 = some loadValidators by rfl)
    (by decide : 0 + loadValidators.len ≤ 56) hav.live st0 ac0 rfl
  let s7 := next (put s4 .rcx validatorsWord) 3
  have st4 : step copyValidators s4 = s7 := movRegStep s4 hav.live
  have pc7 : s7.rip = e.base + addr 7 := by
    change s4.rip + 3 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have p7 := advance hm p4 hcode pc4 (show instrAt a.preset 4 = some copyValidators by rfl)
    (by decide : 4 + copyValidators.len ≤ 56) hav.live st4 (show accessOf copyValidators s4 = [] by rfl) rfl
  let s11 := next { put s7 .rcx (validatorsWord >>> 59) with
    flags := Flags.shiftFlags .shr .q validatorsWord (validatorsWord >>> 59) 59
      (s7.oracle.bits s7.oracle.cursor) (s7.oracle.bits (s7.oracle.cursor + 1))
      (s7.oracle.bits (s7.oracle.cursor + 2)) s7.flags
    oracle := { s7.oracle with cursor := s7.oracle.cursor + 3 } } 4
  have st7 : step shiftValidators s7 = s11 := shiftValidatorsStep s7 hav.live
  have pc11 : s11.rip = e.base + addr 11 := by
    change s7.rip + 4 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have p11 := advance hm p7 hcode pc7 (show instrAt a.preset 7 = some shiftValidators by rfl)
    (by decide : 7 + shiftValidators.len ≤ 56) hav.live st7 (show accessOf shiftValidators s7 = [] by rfl) rfl
  by_cases hbValidator : 2 ^ 64 ≤ validators * 32
  · let f := { s11 with rip := e.base + addr 50 }
    have hb : (.ne : Cc).eval s11.flags = true := by
      change (!(Flags.shiftFlags .shr .q validatorsWord (validatorsWord >>> 59) 59 _ _ _ _).zf) = _
      rw [zfShr]
      simp [validatorsWord, validatorBytesHigh hr, Nat.not_lt.mpr hbValidator]
    have hst : step jnzShift s11 = f := branchStep .ne e pc11 hav.live hc
      (by decide : 11 + 2 + 37 = 50) true hb
    have pf := advance hm p11 hcode pc11 (show instrAt a.preset 11 = some jnzShift by rfl)
      (by decide : 11 + jnzShift.len ≤ 56) hav.live hst (show accessOf jnzShift s11 = [] by rfl) rfl
    have hexit : outcome m a = .validatorOverflow := by
      unfold outcome
      rw [← hNodes, ← hValidators, exitFor, ite_eq_left hbValidator]
    have hs : f.regs.get .rsp = e.cpu.regs.get .rsp := by
      change (put s7 .rcx (validatorsWord >>> 59)).regs.get .rsp = _
      rfl
    refine failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ ?_ rfl hs ?_ rfl hav.direction hav.live
    · rw [hexit]; rfl
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · intro g hg
      have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
        simpa [sysvCalleeSaved] using hg
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let s13 := { s11 with rip := e.base + addr 13 }
  have hb11 : (.ne : Cc).eval s11.flags = false := by
    change (!(Flags.shiftFlags .shr .q validatorsWord (validatorsWord >>> 59) 59 _ _ _ _).zf) = _
    rw [zfShr]
    simp [validatorsWord, validatorBytesHigh hr, Nat.lt_of_not_ge hbValidator]
  have st11 : step jnzShift s11 = s13 := branchStep .ne e pc11 hav.live hc
    (by decide : 11 + 2 + 37 = 50) false hb11
  have pc13 : s13.rip = e.base + addr 13 := rfl
  have p13 := advance hm p11 hcode pc11 (show instrAt a.preset 11 = some jnzShift by rfl)
    (by decide : 11 + jnzShift.len ≤ 56) hav.live st11 (show accessOf jnzShift s11 = [] by rfl) rfl
  apply replayMul e m a ⟨hm, hav⟩ he nodes validators hNodes hValidators hbValidator s13 p13 pc13 ?_ rfl
  exact ⟨rfl, rfl, rfl, rfl, regsPreserved rfl rfl rfl rfl rfl rfl, rfl, hav.direction, hav.live⟩

theorem replay (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) : Nonempty (Replay e m a) :=
  replayWords e m a ha he _ _ rfl rfl

end Lantern.Proofs.X86_64.lantern_store_size
