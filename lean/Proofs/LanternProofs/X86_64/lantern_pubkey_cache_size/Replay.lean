import LanternProofs.X86_64.lantern_pubkey_cache_size.Execution

namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def ok (m : Memory) (a : Args) : Prop := u64At m a.validators ≤ maxValidators a.preset

instance (m : Memory) (a : Args) : Decidable (ok m a) := inferInstanceAs (Decidable (_ ≤ _))

def path (e : Env) (a : Args) (fits : Bool) : List (Val × Instr) :=
  [(e.base + addr 0, subSp), (e.base + 4, loadCount), (e.base + 7, loadLimit a.preset),
    (e.base + 17, compare), (e.base + 20, branch)] ++
  if fits then
    [(e.base + 22, multiply), (e.base + 29, addFixed a.preset), (e.base + 35, storeSize),
      (e.base + 38, success), (e.base + 40, addSp), (e.base + 44, returnInst)]
  else [(e.base + 45, failure), (e.base + 50, addSp), (e.base + 54, returnInst)]

def savedSp (e : Env) : Val := e.cpu.regs.get .rsp - 24

def observedSp (e : Env) (fit : Bool) : List Val :=
  [e.cpu.regs.get .rsp] ++ List.replicate (if fit then 9 else 6) (savedSp e) ++ [e.cpu.regs.get .rsp]

def observedAccess (e : Env) (a : Args) (fit : Bool) : List DataAccess :=
  [⟨false, addr a.validators, 8⟩] ++ (if fit then [⟨true, addr a.size, 8⟩] else []) ++
    [⟨false, e.cpu.regs.get .rsp, 8⟩]

private theorem savedSp_eq (e : Env) : savedSp e + 24 = e.cpu.regs.get .rsp := by
  unfold savedSp
  exact BitVec.sub_add_cancel _ _

private theorem run_at (e : Env) (p : Preset) (f : Fork) (hm : Match e p f)
    {s t last : Cpu} {off : Nat} {i : Instr} {tr : List (Val × Instr)}
    (hs : Live s) (hl : bytesLoaded (presetBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hop : instrAt p off = some i) (hsz : off + i.len ≤ 55)
    (ht : step i s = t) (rest : Run e.fetch t tr last) :
    Run e.fetch s ((e.base + addr off, i) :: tr) last := by
  rw [← pc]
  subst t
  exact .step hs (fetch hm hl pc hop hsz) rest

private theorem codePreserved (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (v : Val) :
    bytesLoaded (presetBytes a.preset) e.base (e.cpu.mem.writeSize .q (addr a.size) v) := by
  rcases ha with ⟨hm, hav⟩
  have hl := hav.loaded
  rw [hm.2.2.2.2.1] at hl
  refine ⟨hl.1, fun i => ⟨(hl.2 i).1, ?_⟩⟩
  have hc : code e (e.base + addr i.val) := by
    unfold code
    rw [show e.base + addr i.val - e.base = addr i.val by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]]
    have hi : i.val < 55 := by simpa only [imageSize] using i.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hm.2.2.1]
    exact i.isLt
  have hw : ¬ Within a.size 8 (e.base + addr i.val) :=
    fun ht => hav.dataApart _ ht hc
  rw [writeSize_q_unchanged _ _ _ he.2.2.2.1 _ hw]
  exact (hl.2 i).2

theorem returnSlotIsStack (e : Env) (hb : e.bound = 32)
    {j : Nat} (hj : j < 8) : stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [hb]
  change (e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - 32#64)).toNat < 32
  have heq : e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - 32#64) =
      24#64 + addr j := by bv_omega
  rw [heq, ← show addr 24 = 24#64 by rfl, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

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
    (ha.2.stackApart _ (returnSlotIsStack e ha.1.2.2.2.1 (by simpa using hj))).2.2
  exact writeSize_q_unchanged _ _ _ he.2.2.2.1 _ hw

structure Replay (e : Env) (m : Memory) (a : Args) where
  final : Cpu
  walked : Run e.fetch e.cpu (path e a (decide (ok m a))) final
  sp : (observe e.cpu ((path e a (decide (ok m a))).map Prod.snd)).map
    (fun obs => obs.1.regs.get .rsp) = observedSp e (decide (ok m a))
  accesses : accessList (observe e.cpu ((path e a (decide (ok m a))).map Prod.snd)) =
    observedAccess e a (decide (ok m a))
  memory : final.mem = if ok m a then
    e.cpu.mem.writeSize .q (addr a.size) (addr (exactSize a.preset (u64At m a.validators)))
    else e.cpu.mem
  status : final.regs.get .rax = if ok m a then 0 else 4
  returnAbi : Returned e final ∧ floatingState final = floatingState e.cpu
  returnLive : Live final
  mxcsr : final.mxcsr = e.cpu.mxcsr
  fsBase : final.fsBase = e.cpu.fsBase
  gsBase : final.gsBase = e.cpu.gsBase

private theorem joinRun (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨hm, hav⟩ := ha
  have hstart : e.cpu.rip = e.base + addr 0 := by rw [hav.pc, hm.2.1]
  have hcode : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    simpa only [hm.2.2.2.2.1] using hav.loaded
  have hin : e.cpu.regs.get .rdi = addr a.validators := hav.argValues 0 (by change 0 < 2; decide)
  have hout : e.cpu.regs.get .rsi = addr a.size := hav.argValues 1 (by change 1 < 2; decide)
  have hcount := readSize_q_eq_ofNat_u64At e.cpu.mem m a.validators hav.memory he.2.1
  have hcountNat : (addr (u64At m a.validators)).toNat = u64At m a.validators := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (PubkeyCacheSize.u64At_lt m a.validators)]
  have hlimNat : (addr (maxValidators a.preset)).toNat = maxValidators a.preset := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (max_lt_word _)]
  have hbranchCanon := bytesLoaded_canonical_at hcode 45 (by rw [imageSize]; decide)

  let b := e.cpu
  let s1 := next
    { put b .rsp (savedSp e) with flags := Flags.sub .q (b.regs.get .rsp) 24 b.flags } 4
  let s2 := next (put s1 .rax (addr (u64At m a.validators))) 3
  let s3 := next (put s2 .rcx (addr (maxValidators a.preset))) 10
  let cmpFlags := Flags.sub .q (addr (u64At m a.validators)) (addr (maxValidators a.preset)) s3.flags
  let s4 := next { s3 with flags := cmpFlags } 3

  have h01 : step subSp e.cpu = s1 := stepSub b hav.live
  have h12 : step loadCount s1 = s2 := by
    rw [stepLoad s1 hav.live]
    change next (put s1 .rax (e.cpu.mem.readSize .q (s1.regs.get .rdi))) 3 = s2
    rw [show s1.regs.get .rdi = b.regs.get .rdi by rfl, hin, hcount]
  have h23 : step (loadLimit a.preset) s2 = s3 := stepLimit _ _ hav.live
  have h34 : step compare s3 = s4 := by rw [stepCompare s3 hav.live]; rfl
  have hpc1 : s1.rip = e.base + addr 4 := by
    change e.cpu.rip + 4 = _
    rw [hstart]; simp
  have hpc2 : s2.rip = e.base + addr 7 := by
    change s1.rip + 3 = _
    rw [hpc1, BitVec.add_assoc]; rfl
  have hpc3 : s3.rip = e.base + addr 17 := by
    change s2.rip + 10 = _
    rw [hpc2, BitVec.add_assoc]; rfl
  have hpc4 : s4.rip = e.base + addr 20 := by
    change s3.rip + 3 = _
    rw [hpc3, BitVec.add_assoc]; rfl
  have hja : step branch s4 = next s4 (if decide (ok m a) then 2 else 25) := by
    have hc : canonical (s4.rip + 25) = true := by
      rw [hpc4, BitVec.add_assoc]
      exact hbranchCanon
    rw [stepBranch s4 hav.live hc]
    change next s4 (if Cc.a.eval (Flags.sub .q _ _ s3.flags) then 25 else 2) = _
    rw [above, hcountNat, hlimNat]
    by_cases ht : ok m a
    · have hn : ¬ (maxValidators a.preset < u64At m a.validators) := Nat.not_lt_of_ge ht
      simp [ht, hn]
    · have hn : maxValidators a.preset < u64At m a.validators := Nat.lt_of_not_ge ht
      simp [ht, hn]

  have tr0 {tr last} (h : Run e.fetch s4 tr last) :
      Run e.fetch e.cpu ([(e.base + addr 0, subSp), (e.base + 4, loadCount),
        (e.base + 7, loadLimit a.preset), (e.base + 17, compare)] ++ tr) last := by
    refine run_at e a.preset a.fork hm hav.live hcode hstart rfl (by decide) h01 ?_
    refine run_at e a.preset a.fork hm hav.live hcode hpc1 rfl (by decide) h12 ?_
    refine run_at e a.preset a.fork hm hav.live hcode hpc2 rfl (by change 7 + 10 ≤ 55; decide) h23 ?_
    exact run_at e a.preset a.fork hm hav.live hcode hpc3 rfl (by decide) h34 h

  by_cases hg : ok m a
  · let s5 := next s4 2
    let n := u64At m a.validators
    let s6 := next { put s5 .rax (addr (n * 152)) with
        flags := Flags.mulFlags (Value.imulOverflow .q (addr n) 152)
          (s5.oracle.bits s5.oracle.cursor) (s5.oracle.bits (s5.oracle.cursor + 1))
          (s5.oracle.bits (s5.oracle.cursor + 2)) (s5.oracle.bits (s5.oracle.cursor + 3)) s5.flags
        oracle := { s5.oracle with cursor := s5.oracle.cursor + 4 } } 7
    let s7 := next { put s6 .rax (addr (exactSize a.preset n)) with
        flags := Flags.add .q (s6.regs.get .rax) (addr (fixedBytes a.preset)) s6.flags } 6
    let sizeWord := addr (exactSize a.preset n)
    let s8 := next { s7 with mem := e.cpu.mem.writeSize .q (addr a.size) sizeWord } 3
    let s9 := next { put s8 .rax 0 with
        flags := Flags.logic .d 0 (s8.oracle.bits s8.oracle.cursor) s8.flags
        oracle := { s8.oracle with cursor := s8.oracle.cursor + 1 } } 2
    let s10 := next { put s9 .rsp (b.regs.get .rsp) with
        flags := Flags.add .q (savedSp e) 24 s9.flags } 4
    let sf := { put s10 .rsp (b.regs.get .rsp + 8) with
          rip := b.mem.readSize .q (b.regs.get .rsp) }

    have h45 : step branch s4 = s5 := by simpa only [hg, decide_true, Bool.true_eq, ite_true] using hja
    have h56 : step multiply s5 = s6 :=
      stepMultiply s5 n hav.live rfl (Nat.lt_of_le_of_lt hg (max_lt_sign _))
    have h67 : step (addFixed a.preset) s6 = s7 := by
      rw [addFixed, stepAdd s6 .rax _ _ hav.live]
      have hs : s6.regs.get .rax = addr (n * 152) := rfl
      have heq : s6.regs.get .rax + addr (fixedBytes a.preset) = addr (exactSize a.preset n) := by
        rw [hs, ← BitVec.ofNat_add]
        congr 1
        change n * 152 + fixedBytes a.preset = fixedBytes a.preset + 152 * n
        omega
      rw [heq]; rfl
    have h78 : step storeSize s7 = s8 := by
      rw [stepStore s7 hav.live]
      change next { s7 with mem := e.cpu.mem.writeSize .q (b.regs.get .rsi) sizeWord } 3 = _
      rw [hout]
    have h89 : step success s8 = s9 := stepZero s8 hav.live
    have h90 : step addSp s9 = s10 := by
      rw [stepAdd s9 .rsp _ _ hav.live]
      change next { put s9 .rsp (savedSp e + 24) with flags := Flags.add .q (savedSp e) 24 s9.flags } 4 = _
      rw [savedSp_eq]
    have hretRead : s10.mem.readSize .q (s10.regs.get .rsp) = b.mem.readSize .q (b.regs.get .rsp) :=
      retReadPreserved e m a ⟨hm, hav⟩ he _
    have hr : step returnInst s10 = sf := by
      rw [stepReturn s10 hav.live (by rw [hretRead]; exact hav.returnCanonical), hretRead]
      rfl
    have hpc5 : s5.rip = e.base + addr 22 := by change s4.rip + 2 = _; rw [hpc4, BitVec.add_assoc]; rfl
    have hpc6 : s6.rip = e.base + addr 29 := by change s5.rip + 7 = _; rw [hpc5, BitVec.add_assoc]; rfl
    have hpc7 : s7.rip = e.base + addr 35 := by change s6.rip + 6 = _; rw [hpc6, BitVec.add_assoc]; rfl
    have hpc8 : s8.rip = e.base + addr 38 := by change s7.rip + 3 = _; rw [hpc7, BitVec.add_assoc]; rfl
    have hpc9 : s9.rip = e.base + addr 40 := by change s8.rip + 2 = _; rw [hpc8, BitVec.add_assoc]; rfl
    have hpc10 : s10.rip = e.base + addr 44 := by change s9.rip + 4 = _; rw [hpc9, BitVec.add_assoc]; rfl
    have hstored : bytesLoaded (presetBytes a.preset) e.base s8.mem := codePreserved e m a ⟨hm, hav⟩ he _

    refine ⟨⟨sf, ?_, ?_, ?_, ?_, ?_, ?_, hav.live, rfl, rfl, rfl⟩⟩
    · simp only [path, hg, decide_true, Bool.true_eq, ite_true]
      refine tr0 (run_at e a.preset a.fork hm hav.live hcode hpc4 rfl (by decide) h45 ?_)
      refine run_at e a.preset a.fork hm hav.live hcode hpc5 rfl (by decide) h56 ?_
      refine run_at e a.preset a.fork hm hav.live hcode hpc6 rfl (by change 29 + 6 ≤ 55; decide) h67 ?_
      refine run_at e a.preset a.fork hm hav.live hcode hpc7 rfl (by decide) h78 ?_
      refine run_at e a.preset a.fork hm hav.live hstored hpc8 rfl (by decide) h89 ?_
      refine run_at e a.preset a.fork hm hav.live hstored hpc9 rfl (by decide) h90 ?_
      exact run_at e a.preset a.fork hm hav.live hstored hpc10 rfl (by decide) hr (.nil _)
    · simp only [path, hg, decide_true, Bool.true_eq, ite_true, List.cons_append, List.append_nil, List.nil_append,
        List.map_cons, List.map_nil, Prod.snd, observe, h01, h12, h23, h34, h45, h56, h67, h78, h89, h90]
      rfl
    · simp only [path, hg, decide_true, Bool.true_eq, ite_true, List.cons_append, List.append_nil, List.nil_append,
        List.map_cons, List.map_nil, Prod.snd, observe, h01, h12, h23, h34, h45, h56, h67, h78, h89, h90]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, accessOf, dataAccesses,
        subSp, loadCount, loadLimit, compare, branch, multiply, addFixed, storeSize,
        success, failure, addSp, returnInst, operandAccess, Option.getD_some, Size.bytes,
        Ea.addr, Ea.offset, Bool.false_eq_true, ite_false, BitVec.zero_add, BitVec.add_zero, List.nil_append, List.append_nil,
        List.cons_append]
      have hsrc : s1.regs.get .rdi + (0 : Val) + 0 = b.regs.get .rdi := by
        change b.regs.get .rdi + (0 : Val) + 0 = b.regs.get .rdi
        bv_omega
      have hdst : s7.regs.get .rsi + (0 : Val) + 0 = b.regs.get .rsi := by
        change b.regs.get .rsi + (0 : Val) + 0 = b.regs.get .rsi
        bv_omega
      rw [hsrc, hdst]
      change ([⟨false, b.regs.get .rdi, 8⟩, ⟨true, b.regs.get .rsi, 8⟩,
        ⟨false, b.regs.get .rsp, 8⟩] : List DataAccess) = _
      rw [hin, hout]
      rfl
    · simp only [hg, ite_true]; rfl
    · simp only [hg, ite_true]; rfl
    · refine ⟨⟨rfl, rfl, ?_, hav.direction⟩, rfl⟩
      intro g hg'
      have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
        simpa [sysvCalleeSaved] using hg'
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · let s5 := next s4 25
    let s6 := next (put s5 .rax 4) 5
    let s7 := next { put s6 .rsp (b.regs.get .rsp) with
        flags := Flags.add .q (savedSp e) 24 s6.flags } 4
    let sf := { put s7 .rsp (b.regs.get .rsp + 8) with
          rip := b.mem.readSize .q (b.regs.get .rsp) }

    have h45 : step branch s4 = s5 := by simpa only [hg, decide_false, Bool.false_eq_true, ite_false] using hja
    have h56 : step failure s5 = s6 := stepFour s5 hav.live
    have h67 : step addSp s6 = s7 := by
      rw [stepAdd s6 .rsp _ _ hav.live]
      change next { put s6 .rsp (savedSp e + 24) with flags := Flags.add .q (savedSp e) 24 s6.flags } 4 = _
      rw [savedSp_eq]
    have hr : step returnInst s7 = sf := stepReturn s7 hav.live hav.returnCanonical
    have hpc5 : s5.rip = e.base + addr 45 := by change s4.rip + 25 = _; rw [hpc4, BitVec.add_assoc]; rfl
    have hpc6 : s6.rip = e.base + addr 50 := by change s5.rip + 5 = _; rw [hpc5, BitVec.add_assoc]; rfl
    have hpc7 : s7.rip = e.base + addr 54 := by change s6.rip + 4 = _; rw [hpc6, BitVec.add_assoc]; rfl

    refine ⟨⟨sf, ?_, ?_, ?_, ?_, ?_, ?_, hav.live, rfl, rfl, rfl⟩⟩
    · simp only [path, hg, decide_false, Bool.false_eq_true, ite_false]
      refine tr0 (run_at e a.preset a.fork hm hav.live hcode hpc4 rfl (by decide) h45 ?_)
      refine run_at e a.preset a.fork hm hav.live hcode hpc5 rfl (by decide) h56 ?_
      refine run_at e a.preset a.fork hm hav.live hcode hpc6 rfl (by decide) h67 ?_
      exact run_at e a.preset a.fork hm hav.live hcode hpc7 rfl (by decide) hr (.nil _)
    · simp only [path, hg, decide_false, Bool.false_eq_true, ite_false, List.cons_append, List.append_nil, List.nil_append,
        List.map_cons, List.map_nil, Prod.snd, observe, h01, h12, h23, h34, h45, h56, h67]
      rfl
    · simp only [path, hg, decide_false, Bool.false_eq_true, ite_false, List.cons_append, List.append_nil, List.nil_append,
        List.map_cons, List.map_nil, Prod.snd, observe, h01, h12, h23, h34, h45, h56, h67]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, accessOf, dataAccesses,
        subSp, loadCount, loadLimit, compare, branch, multiply, addFixed, storeSize,
        success, failure, addSp, returnInst, operandAccess, Option.getD_some, Size.bytes,
        Ea.addr, Ea.offset, Bool.false_eq_true, ite_false, BitVec.zero_add, BitVec.add_zero, List.nil_append, List.append_nil,
        List.cons_append]
      have hsrc : s1.regs.get .rdi + (0 : Val) + 0 = b.regs.get .rdi := by
        change b.regs.get .rdi + (0 : Val) + 0 = b.regs.get .rdi
        bv_omega
      rw [hsrc]
      change ([⟨false, b.regs.get .rdi, 8⟩, ⟨false, b.regs.get .rsp, 8⟩] : List DataAccess) = _
      rw [hin]
      rfl
    · simp only [hg, ite_false]; rfl
    · simp only [hg, ite_false]; rfl
    · refine ⟨⟨rfl, rfl, ?_, hav.direction⟩, rfl⟩
      intro g hg'
      have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
        simpa [sysvCalleeSaved] using hg'
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem replay (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) : Nonempty (Replay e m a) := joinRun e m a ha he

theorem pathCloses (e : Env) (a : Args) (b : Bool) : closes 0 (path e a b) = true := by
  cases b <;> rfl

end Lantern.Proofs.X86_64.lantern_pubkey_cache_size
