import LanternProofs.X86_64.lantern_api_pending_kind.Execution

namespace Lantern.Proofs.X86_64.lantern_api_pending_kind

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_api_pending_kind
open Lantern.Reference Lantern.Reference.ApiPendingKind
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_node_pending (Prefix)

set_option maxHeartbeats 7000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def footprint (e : Env) (a : Args) : List DataAccess :=
  [⟨false, addr a.op, 8⟩, ⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩]

structure Frame (e : Env) (s : Cpu) : Prop where
  mem : s.mem = e.cpu.mem
  sp : s.regs.get .rsp = e.cpu.regs.get .rsp
  out : s.regs.get .rsi = e.cpu.regs.get .rsi
  saved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g
  fp : floating s = floating e.cpu
  df : s.flags.df = false
  live : Live s

structure Point (e : Env) (off : Nat) (tr : List (Val × Instr)) (acs : List DataAccess) where
  state : Cpu
  prefixOk : Prefix e state tr acs
  pc : state.rip = e.base + addr off
  frame : Frame e state

def enter (ha : admitted e m a) : Point e 0 [] [] :=
  ⟨e.cpu, ⟨.nil _, rfl, by simp [observe]⟩, by rw [ha.2.pc, ha.1.offset],
    ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, ha.2.direction, ha.2.live⟩⟩

theorem fetch {e : Env} {a : Args} (hm : Match e a.preset) {s : Cpu}
    (hload : bytesLoaded bytes0 e.base s.mem) (hpc : s.rip = e.base + addr off)
    (hi : instrAt off = some i) (hfit : off + i.len ≤ 34) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hi (by rwa [imageSize])

theorem Point.code (p : Point e off tr acs) (ha : admitted e m a) :
    bytesLoaded bytes0 e.base p.state.mem := by
  rw [p.frame.mem, ← ha.1.loaded]
  exact ha.2.loaded

theorem Point.advance (p : Point e off tr acs) (ha : admitted e m a)
    {i : Instr} (hi : instrAt off = some i) (hfit : off + i.len ≤ 34)
    (stepEq : step i p.state = s) (access : accessOf i p.state = acc) :
    Prefix e s (tr ++ [(e.base + addr off, i)]) (acs ++ acc) :=
  Prefix.advance p.prefixOk p.pc (fetch ha.1 (p.code ha) p.pc hi hfit)
    p.frame.live stepEq access p.frame.sp

theorem Point.reindex_state (p : Point e i tr acs) (hi : i = j) :
    (hi ▸ p : Point e j tr acs).state = p.state := by cases hi; rfl

theorem Point.afterPC (p : Point e off tr acs) (n : Nat) :
    p.state.rip + addr n = e.base + addr (off + n) := by
  rw [p.pc, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem cleanPut (f : Frame e s) (r : GPR) (v : Val) (n : Nat)
    (hr : r = .rax ∨ r = .rdx) : Frame e (next (put s r v) n) := by
  have h (g : GPR) (hg : g = .rsp ∨ g = .rsi ∨ g ∈ sysvCalleeSaved) : g ≠ r := by
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl <;> decide
  exact ⟨f.mem, (regs_set_ne _ r .rsp (Ne.symm (h .rsp (Or.inl rfl))) v).trans f.sp,
    (regs_set_ne _ r .rsi (Ne.symm (h .rsi (Or.inr (Or.inl rfl)))) v).trans f.out,
    fun g hg => (regs_set_ne _ r g (Ne.symm (h g (Or.inr (Or.inr hg)))) v).trans (f.saved g hg),
    f.fp, f.df, f.live⟩

def putPoint (p : Point e off tr acs) (ha : admitted e m a)
    {i : Instr} (hi : instrAt off = some i) (hfit : off + i.len ≤ 34)
    (hr : r = .rax ∨ r = .rdx) (stepEq : step i p.state = next (put p.state r v) i.len)
    (access : accessOf i p.state = acc) :
    Point e (off + i.len) (tr ++ [(e.base + addr off, i)]) (acs ++ acc) :=
  ⟨_, p.advance ha hi hfit stepEq access, p.afterPC i.len, cleanPut p.frame r v i.len hr⟩

def cmpPoint (p : Point e off tr acs) (ha : admitted e m a) (v : Val)
    (hi : instrAt off = some (cmp v)) (hf : off + 4 ≤ 34) :
    Point e (off + 4) (tr ++ [(e.base + addr off, cmp v)]) acs := by
  let s := next {p.state with flags := Flags.sub .q (p.state.regs.get .rdx) v p.state.flags} 4
  have pref := p.advance ha hi hf (cmpStep p.state v p.frame.live) (show accessOf (cmp v) p.state = [] by rfl)
  exact ⟨s, by simpa only [List.append_nil] using pref, p.afterPC 4,
    ⟨p.frame.mem, p.frame.sp, p.frame.out, p.frame.saved, p.frame.fp, p.frame.df, p.frame.live⟩⟩

theorem cmpPoint_eval (p : Point e off tr acs) (ha : admitted e m a) (v : Val)
    (hi : instrAt off = some (cmp v)) (hf : off + 4 ≤ 34)
    (cc : Cc) (h : p.state.regs.get .rdx = op) :
    cc.eval (cmpPoint p ha v hi hf).state.flags = cc.eval (Flags.sub .q op v p.state.flags) := by
  change cc.eval (Flags.sub .q (p.state.regs.get .rdx) v p.state.flags) = _
  rw [h]

def branchPoint (p : Point e off tr acs) (ha : admitted e m a)
    {cc : Cc} {delta : Nat} {b : Bool}
    (lookup : instrAt off = some ⟨.jcc cc (addr delta), 2⟩) (hf : off + 2 ≤ 34)
    (dest : off + 2 + delta = 28) (choice : cc.eval p.state.flags = b) :
    Point e (if b then 28 else off + 2)
      (tr ++ [(e.base + addr off, ⟨.jcc cc (addr delta), 2⟩)]) acs := by
  have hpc : p.state.rip + addr 2 + addr delta = e.base + addr 28 := by
    rw [p.afterPC 2, BitVec.add_assoc, ← BitVec.ofNat_add, dest]
  have hc := bytesLoaded_canonical_at (p.code ha) 28 (by decide)
  let s := {p.state with rip := e.base + addr (if b then 28 else off + 2)}
  have hstep : step ⟨.jcc cc (addr delta), 2⟩ p.state = s := by
    rw [step_jcc cc (addr delta) p.frame.live (fun _ => by simpa only [hpc] using hc), choice]
    cases b
    · change {p.state with rip := p.state.rip + addr 2} = _
      rw [p.afterPC 2]
      rfl
    · change {p.state with rip := p.state.rip + addr 2 + addr delta} = _
      rw [hpc]
      rfl
  have pref := p.advance ha lookup hf hstep (show accessOf ⟨.jcc cc (addr delta), 2⟩ p.state = [] by rfl)
  exact ⟨s, by simpa only [List.append_nil] using pref, rfl,
    ⟨p.frame.mem, p.frame.sp, p.frame.out, p.frame.saved, p.frame.fp, p.frame.df, p.frame.live⟩⟩

theorem slotStack (e : Env) (hb : e.bound = 8) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [hb, show e.cpu.regs.get .rsp + 8 - addr 8 = e.cpu.regs.get .rsp by bv_omega,
    show e.cpu.regs.get .rsp + addr j - e.cpu.regs.get .rsp = addr j by bv_omega]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

theorem storeLoaded (ha : admitted e m a) (he : Entry m a) (v : Val) :
    bytesLoaded bytes0 e.base (e.cpu.mem.writeSize .q (addr a.out) v) := by
  have hl := ha.2.loaded
  rw [ha.1.loaded] at hl
  refine ⟨hl.1, fun i => ⟨(hl.2 i).1, ?_⟩⟩
  have hc : code e (e.base + addr i.val) := by
    unfold code
    rw [show e.base + addr i.val - e.base = addr i.val by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have hh : i.val < 34 := i.isLt; omega), ha.1.size]
    exact i.isLt
  exact (writeSize_q_unchanged _ _ _ he.outFits _
    (fun hw => ha.2.dataApart _ hw hc)).trans (hl.2 i).2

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

theorem storedSlot (ha : admitted e m a) (he : Entry m a) (v : Val) :
    (e.cpu.mem.writeSize .q (addr a.out) v).readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  apply readN_congr
  intro j hj
  exact writeSize_q_unchanged _ _ _ he.outFits _
      (ha.2.stackApart _ (slotStack e ha.1.bound (by simpa using hj))).2.2

structure Replay (e : Env) (a : Args) (k : Kind) where
  final : Cpu
  walked : Prefix e final (path e k) (footprint e a)
  memory : final.mem = e.cpu.mem.writeSize .q (addr a.out) (addr k.number)
  status : final.regs.get .rax = 0
  abi : Returned e final ∧ floating final = floating e.cpu
  live : Live final

private theorem finish (ha : admitted e m a) (he : Entry m a)
    (p : Point e 28 tr [⟨false, addr a.op, 8⟩]) (k : Kind)
    (hval : p.state.regs.get .rax = addr k.number)
    (hpath : path e k = tr ++ [(e.base + addr 28, store), (e.base + addr 31, zero), (e.base + addr 33, ret)]) :
    Nonempty (Replay e a k) := by
  let w := next {p.state with mem := e.cpu.mem.writeSize .q (addr a.out) (addr k.number)} 3
  have hout : p.state.regs.get .rsi = addr a.out := p.frame.out.trans (ha.2.argValues 1 (by simp [argsList]))
  have hsw : step store p.state = w := by
    rw [storeStep _ p.frame.live, hout, hval, p.frame.mem]
  have hwaccess : accessOf store p.state = [⟨true, addr a.out, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hout]
  have pw := p.advance ha (show instrAt 28 = some store by rfl) (by decide) hsw hwaccess
  have hwpc : w.rip = e.base + addr 31 := p.afterPC 3
  let z := clear w
  have hloaded : bytesLoaded bytes0 e.base z.mem := storeLoaded ha he (addr k.number)
  have hlive : Live z := p.frame.live
  have hzpc : z.rip = e.base + addr 33 := by
    change w.rip + addr 2 = _
    rw [hwpc, BitVec.add_assoc]
    rfl
  have pz := Prefix.advance pw hwpc
    (fetch ha.1 hloaded hwpc (show instrAt 31 = some zero by rfl) (by decide))
    (show Live w from p.frame.live) (zeroStep w p.frame.live)
    (show accessOf zero w = [] by rfl) (show w.regs.get .rsp = _ from p.frame.sp)
  have hzsp : z.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (p.state.regs.set .rax 0).get .rsp = _
    rw [regs_set_ne _ _ _ (by decide : GPR.rax ≠ .rsp), p.frame.sp]
  have hback : z.mem.readSize .q (z.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hzsp]
    exact storedSlot ha he (addr k.number)
  let f := {put z .rsp (z.regs.get .rsp + 8) with rip := z.mem.readSize .q (z.regs.get .rsp)}
  have hf := Prefix.advance pz hzpc
    (fetch ha.1 hloaded hzpc (show instrAt 33 = some ret by rfl) (by decide)) hlive
    (retStep z hlive (hback.symm ▸ ha.2.returnCanonical))
    (show accessOf ret z = [⟨false, e.cpu.regs.get .rsp, 8⟩] by
      change [DataAccess.mk false (z.regs.get .rsp) 8] = _
      rw [hzsp]) hzsp
  refine ⟨⟨f, ?_, rfl, ?_, ?_, hlive⟩⟩
  · rw [hpath]
    simpa only [footprint, List.append_assoc, List.singleton_append, List.append_nil, List.cons_append, List.nil_append] using hf
  · change ((p.state.regs.set .rax 0).set .rsp (z.regs.get .rsp + 8)).get .rax = 0
    rw [regs_set_ne _ _ _ (by decide : GPR.rsp ≠ .rax), regs_set_same]
  · refine ⟨⟨hback, ?_, ?_, p.frame.df⟩, p.frame.fp⟩
    · change (z.regs.set .rsp (z.regs.get .rsp + 8)).get .rsp = _
      rw [regs_set_same, hzsp]
    · intro g hg
      have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
        simpa [sysvCalleeSaved] using hg
      have ha : g ≠ .rax := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hs : g ≠ .rsp := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      change ((p.state.regs.set .rax 0).set .rsp (z.regs.get .rsp + 8)).get g = _
      rw [regs_set_ne _ _ _ (Ne.symm hs), regs_set_ne _ _ _ (Ne.symm ha), p.frame.saved g hg]

theorem replay (ha : admitted e m a) (he : Entry m a) (k : Kind)
    (opEq : u64At m a.op = operation k) : Nonempty (Replay e a k) := by
  let p := enter ha
  have hop : p.state.regs.get .rdi = addr a.op := ha.2.argValues 0 (by simp [argsList])
  have hread : p.state.mem.readSize .q (p.state.regs.get .rdi) = addr (operation k) := by
    rw [hop, p.frame.mem, readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.opFits, opEq]
  have stepload : step loadOp p.state = next (put p.state .rdx (addr (operation k))) 3 := by
    rw [loadStep _ p.frame.live, hread]
  have acc : accessOf loadOp p.state = [⟨false, addr a.op, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hop]
  let p3 := putPoint (r := .rdx) (v := addr (operation k)) p ha (show instrAt 0 = some loadOp by rfl) (by decide)
    (Or.inr rfl) stepload acc
  let p8 := putPoint (r := .rax) (v := Value.trunc .d 2) (acc := []) p3 ha (show instrAt 3 = some (imm 2) by rfl) (by decide)
    (Or.inl rfl) (immStep p3.state 2 p3.frame.live) rfl
  let p12 := cmpPoint p8 ha 14 (by rfl) (by decide)
  have v3 : p3.state.regs.get .rdx = addr (operation k) := by
    change (p.state.regs.set .rdx (addr (operation k))).get .rdx = _
    exact regs_set_same _ _ _
  have v12 : p12.state.regs.get .rdx = addr (operation k) := by
    change (p3.state.regs.set .rax (Value.trunc .d 2)).get .rdx = _
    rw [regs_set_ne _ _ _ (by decide : GPR.rax ≠ .rdx), v3]
  have heq : Cc.e.eval p12.state.flags = (k == .consolidations) := by
    change Cc.e.eval (Flags.sub .q (p12.state.regs.get .rdx) 14 p8.state.flags) = _
    rw [v12]
    cases k <;> rfl
  let b := branchPoint p12 ha (b := k == .consolidations) (cc := .e) (delta := 14)
    (by rfl) (by decide) (by decide) heq
  by_cases hk : k = .consolidations
  · subst k
    apply finish ha he b .consolidations
    · change (p3.state.regs.set .rax (Value.trunc .d 2)).get .rax = 2#64
      rw [regs_set_same]
      rfl
    · rfl
  have fall : (if k == .consolidations then 28 else 12 + 2) = 14 := by simp [hk]
  let p14 : Point e 14 _ _ := fall ▸ b
  have v14 : p14.state.regs.get .rdx = addr (operation k) := by
    change (fall ▸ b : Point e 14 _ _).state.regs.get .rdx = _
    rw [Point.reindex_state]
    exact v12
  let p18 := putPoint (r := .rax) (acc := []) p14 ha (show instrAt 14 = some (adjust (-75)) by rfl) (by decide)
    (Or.inl rfl) (adjustStep p14.state (-75) p14.frame.live) rfl
  let p22 := cmpPoint p18 ha 78 (by rfl) (by decide)
  have v18 : p18.state.regs.get .rdx = addr (operation k) := by
    change (p14.state.regs.set .rax _).get .rdx = _
    rw [regs_set_ne _ _ _ (by decide : GPR.rax ≠ .rdx), v14]
  let builder := (k == .builderPayments) || (k == .builderWithdrawals)
  have hge : Cc.ae.eval p22.state.flags = builder := by
    have flagEq (f : Flags) : Cc.ae.eval (Flags.sub .q (addr (operation k)) 78 f) = builder := by
      cases k <;> rfl
    exact (cmpPoint_eval p18 ha 78 rfl (by decide) .ae v18).trans (flagEq _)
  let c := branchPoint p22 ha (b := builder) (cc := .ae) (delta := 4)
    (by rfl) (by decide) (by decide) hge
  cases hb : builder with
  | true =>
    have yes : (if builder then 28 else 22 + 2) = 28 := by simp [hb]
    let dst : Point e 28 _ _ := yes ▸ c
    have hd : dst.state.regs.get .rax = addr k.number := by
      have vv : (p14.state.regs.get .rdx + (-75 : Val)) = addr k.number := by
        rw [v14]
        cases k <;> first | rfl | (simp [builder] at hb)
      change (yes ▸ c : Point e 28 _ _).state.regs.get .rax = _
      rw [Point.reindex_state]
      change (p14.state.regs.set .rax (p14.state.regs.get .rdx + (-75 : Val))).get .rax = _
      exact (regs_set_same _ _ _).trans vv
    exact finish ha he dst k hd (by cases k <;> first | rfl | (simp [builder] at hb))
  | false =>
    have no : (if builder then 28 else 22 + 2) = 24 := by simp [hb]
    let p24 : Point e 24 _ _ := no ▸ c
    have v24 : p24.state.regs.get .rdx = addr (operation k) := by
      change (no ▸ c : Point e 24 _ _).state.regs.get .rdx = _
      rw [Point.reindex_state]
      exact v18
    have val : p24.state.regs.get .rdx + (-15 : Val) = addr k.number := by
      rw [v24]
      cases k <;> first | rfl | contradiction | (simp [builder] at hb)
    let dst := putPoint (r := .rax) (acc := []) p24 ha (show instrAt 24 = some (adjust (-15)) by rfl) (by decide)
      (Or.inl rfl) (adjustStep p24.state (-15) p24.frame.live) rfl
    apply finish ha he dst k
    · change (p24.state.regs.set .rax (p24.state.regs.get .rdx + (-15 : Val))).get .rax = _
      exact (regs_set_same _ _ _).trans val
    · cases k <;> first | rfl | contradiction | (simp [builder] at hb)

end Lantern.Proofs.X86_64.lantern_api_pending_kind
