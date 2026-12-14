import LanternProofs.X86_64.lantern_node_eth1_check.Execution

namespace Lantern.Proofs.X86_64.lantern_node_eth1_check

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev sp (e : Env) := e.cpu.regs.get .rsp
abbrev slot (e : Env) (n : Nat) := sp e - addr n
abbrev retAddr (e : Env) := e.cpu.mem.readSize .q (sp e)

def setSp (s : Cpu) (v : Val) (n : Nat) : Cpu := put s .rsp v n

def pushState (s : Cpu) (address value : Val) (n : Nat) : Cpu :=
  setSp (s.writeMem .q address value) address n

def popState (s : Cpu) (reg : GPR) (address value : Val) (n : Nat) : Cpu :=
  put (s.setReg .q .rsp (address + 8)) reg value n

def moveSp (s : Cpu) (increase : Bool) (old : Val) : Cpu :=
  if increase then setSp (s.setFlags (Flags.add .q old 40 s.flags)) (old + 40) 4
  else setSp (s.setFlags (Flags.sub .q old 40 s.flags)) (old - 40) 4

theorem pushStep (s : Cpu) (r : GPR) (n : Nat) (h : s.ms = none) :
    X86.step (push r n) s = pushState s (s.regs.get .rsp - 8) (s.regs.get r) n := by
  simp [X86.step, Cpu.stopped, h, push, Cpu.push, Size.bytes, Cpu.readOperand,
    getReg_q, pushState, setSp, put]

theorem popStep (s : Cpu) (r : GPR) (n : Nat) (h : s.ms = none) :
    X86.step (pop r n) s =
      popState s r (s.regs.get .rsp) (s.mem.readSize .q (s.regs.get .rsp)) n := by
  simp [X86.step, Cpu.stopped, h, pop, Cpu.popValue, Size.bytes, Cpu.writeOperand,
    Cpu.readMem, popState, put]

theorem subStep (s : Cpu) (h : s.ms = none) :
    X86.step subSp s = moveSp s false (s.regs.get .rsp) := by
  simp [X86.step, Cpu.stopped, h, subSp, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Flags.subResult, getReg_q, moveSp, setSp, put]

theorem addStep (s : Cpu) (h : s.ms = none) :
    X86.step addSp s = moveSp s true (s.regs.get .rsp) := by
  simp [X86.step, Cpu.stopped, h, addSp, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Flags.addResult, getReg_q, moveSp, setSp, put]

def clear (s : Cpu) (r : GPR) : Cpu :=
  put (s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)) r 0 2

theorem clearCxStep (s : Cpu) (h : s.ms = none) :
    X86.step zeroCx s = clear s .rcx := by
  simp [X86.step, Cpu.stopped, h, zeroCx, clear, put, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView, Value.trunc]

theorem openStep (s : Cpu) (h : s.ms = none) :
    X86.step openInst s = put s .rcx 1 5 := by
  simp [X86.step, Cpu.stopped, h, openInst, put, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView, Value.trunc]
  rw [show (1#64 &&& Size.d.mask &&& Size.d.mask) = 1 by decide]
  rfl

def compare (s : Cpu) (x y : Val) : Cpu :=
  (s.setFlags (Flags.sub .q x y s.flags)).setRip (s.rip + 7)

theorem compareStep (s : Cpu) (p : Preset) (h : s.ms = none) :
    X86.step (compareInst p) s =
      compare s (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr (requestsOffset p))) := by
  simp [X86.step, Cpu.stopped, h, compareInst, compare, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]

def choose (s : Cpu) (bit : Bool) : Cpu := put s .rcx (if bit then 1 else 0) 3

theorem nonzeroStep (s : Cpu) (h : s.ms = none) (hc : s.regs.get .rcx = 0) :
    X86.step nonzeroInst s = choose s (!s.flags.zf) := by
  rw [nonzeroInst, X86.step_setcc_reg .ne .rcx h]
  unfold choose put
  simp only [Cc.eval, hc]
  by_cases hz : s.flags.zf = true
  · simp [hz, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, Size.mask]
  · have hf : s.flags.zf = false := Bool.eq_false_iff.mpr hz
    simp [hf, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, Size.mask]

theorem compareZF (s : Cpu) (x y : Val) : (compare s x y).flags.zf = decide (x = y) := by
  simp only [compare, Cpu.setFlags, Cpu.setRip, Flags.sub, Flags.subResult,
    Flags.fromResult, Value.isZero, trunc_q, beq_iff_eq]
  by_cases h : x = y
  · subst y
    simp
  · have hn : x - y ≠ 0 := by bv_omega
    simpa [h] using hn

theorem addrSlot (e : Env) (n j : Nat) (hb : e.bound = 96) (hn : n ≤ 88) (hj : j < 8) :
    stack e (slot e n + addr j) := by
  unfold stack stackLow slot
  rw [hb]
  change (sp e - addr n + addr j - (sp e + 8 - 96)).toNat < 96
  have hn' : (addr n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hj' : (addr j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  bv_omega

theorem writeOutside (mem : Mem) (loc val q : Val)
    (outside : ∀ j < 8, q ≠ loc + addr j) :
    (mem.writeSize .q loc val).read q = mem.read q :=
  X86.writeN_frame mem loc q val 8 (fun j hj => (outside j hj).symm)

theorem readOutside (mem : Mem) (loc val q : Val)
    (outside : ∀ i < 8, ∀ j < 8, q + addr i ≠ loc + addr j) :
    (mem.writeSize .q loc val).readSize .q q = mem.readSize .q q := by
  apply Mem.readN_congr
  intro j hj
  exact writeOutside mem loc val _ (outside j hj)

theorem readOtherSlot (mem : Mem) (e : Env) (dst src : Nat) (v : Val)
    (hd : dst ≤ 88) (hs : src ≤ 88) (sep : dst + 8 ≤ src ∨ src + 8 ≤ dst) :
    (mem.writeSize .q (slot e dst) v).readSize .q (slot e src) =
      mem.readSize .q (slot e src) := by
  apply readOutside
  intro i hi j hj
  have hw (k : Nat) (hk : k < 100) : (addr k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 := hw dst (by omega)
  have h2 := hw src (by omega)
  have h3 := hw i (by omega)
  have h4 := hw j (by omega)
  unfold slot
  bv_omega

theorem stackAway {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (n : Nat) (hn : n ≤ 88) (q : Val) (hq : ¬stack e q) :
    ∀ j < 8, q ≠ slot e n + addr j := by
  intro j hj h
  exact hq (h ▸ addrSlot e n j ha.1.bound hn hj)

theorem stateByte {m : Memory} {a : Args} (he : Entry m a) (offset index : Nat)
    (h : offset + 8 ≤ a.stateBytes) (hi : index < 8) :
    readable m a (addr (a.state + offset) + addr index) := by
  rw [← BitVec.ofNat_add, Nat.add_assoc]
  simpa only [readable, BitVec.ofNat_add] using
    within_of_add he.stateFits (show offset + index < a.stateBytes by omega)

theorem outByte {m : Memory} {a : Args} (he : Entry m a) (offset index : Nat)
    (h : offset ≤ 8) (hi : index < 8) :
    writable m a (addr (a.out + offset) + addr index) := by
  rw [← BitVec.ofNat_add, Nat.add_assoc]
  simpa only [writable, BitVec.ofNat_add] using
    within_of_add he.outFits (show offset + index < outBytes by change _ < 16; omega)

theorem preserveStackRead {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (he : Entry m a) (mem : Mem) (dst src : Nat) (hd : dst ≤ 8) (hs : src ≤ 88) (v : Val) :
    (mem.writeSize .q (addr (a.out + dst)) v).readSize .q (slot e src) =
      mem.readSize .q (slot e src) := by
  apply readOutside
  intro i hi j hj eq
  have s := addrSlot e src i ha.1.bound hs hi
  exact (ha.2.stackApart _ s).2.2 (eq ▸ outByte he dst j hd hj)

theorem preserveLoaded {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {mem mem' : Mem} (same : ∀ q, code e q → mem'.read q = mem.read q)
    (load : bytesLoaded (image a.preset a.fork) e.base mem) :
    bytesLoaded (image a.preset a.fork) e.base mem' := by
  refine ⟨load.1, fun k => ⟨(load.2 k).1, ?_⟩⟩
  rw [same _ ?_]
  · exact (load.2 k).2
  · unfold code
    rw [ha.1.textSize]
    have hk := k.isLt
    have hf := load.1
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk

theorem loadSaved {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (n : Nat) (hn : n ≤ 88) {mem : Mem} (v : Val)
    (load : bytesLoaded (image a.preset a.fork) e.base mem) :
    bytesLoaded (image a.preset a.fork) e.base (mem.writeSize .q (slot e n) v) := by
  apply preserveLoaded ha (load := load)
  intro q hq
  exact writeOutside mem _ _ _ (stackAway ha n hn q (fun hs => (ha.2.stackApart q hs).1 hq))

theorem loadStored {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : Entry m a)
    (n : Nat) (hn : n ≤ 8) {mem : Mem} (v : Val)
    (load : bytesLoaded (image a.preset a.fork) e.base mem) :
    bytesLoaded (image a.preset a.fork) e.base (mem.writeSize .q (addr (a.out + n)) v) := by
  apply preserveLoaded ha (load := load)
  intro q hq
  apply writeOutside
  intro j hj h
  exact ha.2.dataApart _ (h ▸ outByte he n j hn hj) hq

theorem stackHeight (e : Env) (off : Nat) (h : off ≤ 88) :
    (sp e + 8 - slot e off).toNat = off + 8 := by
  have hn : (addr off).toNat = off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold slot
  bv_omega

theorem addrWordFits {m : Memory} {a : Args} (he : Entry m a) (off : Nat)
    (h : off + 8 ≤ a.stateBytes) : Fits (a.state + off) 8 := by
  have := he.stateFits
  unfold Fits at *
  omega

theorem stateRead {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : Entry m a)
    {mem : Mem} (same : ∀ q, ¬stack e q → mem.read q = e.cpu.mem.read q)
    (off : Nat) (h : off + 8 ≤ a.stateBytes) :
    mem.readSize .q (addr (a.state + off)) = addr (u64At m (a.state + off)) := by
  rw [show mem.readSize .q (addr (a.state + off)) =
      e.cpu.mem.readSize .q (addr (a.state + off)) by
    apply Mem.readN_congr
    intro j hj
    exact same _ (fun hs => (ha.2.stackApart _ hs).2.1 (stateByte he off j h hj))]
  exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (addrWordFits he off h)

@[simp] theorem putPC (s : Cpu) (r : GPR) (v : Val) (n : Nat) :
    (put s r v n).rip = s.rip + addr n := rfl
@[simp] theorem putRegSame (s : Cpu) (r : GPR) (v : Val) (n : Nat) :
    (put s r v n).regs.get r = v := setReg_q_same s r v
@[simp] theorem putRegOther (s : Cpu) (r g : GPR) (v : Val) (n : Nat) (h : g ≠ r) :
    (put s r v n).regs.get g = s.regs.get g := setReg_q_ne s r g v h
@[simp] theorem setRegSame (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .q r v).regs.get r = v := setReg_q_same s r v
@[simp] theorem setRegOther (s : Cpu) (r g : GPR) (v : Val) (h : g ≠ r) :
    (s.setReg .q r v).regs.get g = s.regs.get g := setReg_q_ne s r g v h

def linear (e : Env) (pc : Nat) (instructions : List Instr) : List (Val × Instr) :=
  (offsets pc instructions).map fun (offset, instr) => (e.base + addr offset, instr)

structure Walk (e : Env) (s final : Cpu) (pc : Nat) (instructions : List Instr)
    (accesses : List DataAccess) (heights : List Nat) : Prop where
  run : Lantern.Models.X86_64.Run e.fetch s (linear e pc instructions) final
  raw : accessList (observe s instructions) = accesses
  height : (observe s instructions).map (fun (st, _) => (sp e + 8 - st.regs.get .rsp).toNat) = heights

theorem Walk.empty (e : Env) (s : Cpu) (pc : Nat) : Walk e s s pc [] [] [] :=
  ⟨.nil _, rfl, rfl⟩

theorem Walk.cons {e : Env} {s next final : Cpu} {off : Nat} {i : Instr} {is : List Instr}
    {here other : List DataAccess} {height : Nat} {heights : List Nat}
    (hpc : s.rip = e.base + addr off) (hfetch : e.fetch s = some i)
    (hlive : s.ms = none) (hs : X86.step i s = next)
    (haccess : accessOf i s = here) (hheight : (sp e + 8 - s.regs.get .rsp).toNat = height)
    (rest : Walk e next final (off + i.len) is other heights) :
    Walk e s final off (i :: is) (here ++ other) (height :: heights) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [linear, offsets, List.map_cons, hpc] using
      (Lantern.Models.X86_64.Run.step hlive hfetch (hs.symm ▸ rest.run))
  · rw [observe, hs]
    change accessOf i s ++ accessList (observe next is) = here ++ other
    rw [haccess, rest.raw]
  · rw [observe, hs, List.map_cons]
    change (sp e + 8 - s.regs.get .rsp).toNat ::
      (observe next is).map _ = height :: heights
    rw [hheight, rest.height]

theorem WalkStep {e : Env} {s next : Cpu} {off : Nat} {i : Instr}
    {here : List DataAccess} {height : Nat} (hpc : s.rip = e.base + addr off)
    (hfetch : e.fetch s = some i) (hlive : s.ms = none) (hs : X86.step i s = next)
    (haccess : accessOf i s = here) (hheight : (sp e + 8 - s.regs.get .rsp).toNat = height) :
    Walk e s next off [i] here [height] := by
  simpa only [List.append_nil] using Walk.cons hpc hfetch hlive hs haccess hheight
    (Walk.empty e next (off + i.len))


def span (is : List Instr) : Nat := (is.map Instr.len).sum

theorem offsetsAppend (pc : Nat) (is js : List Instr) :
    offsets pc (is ++ js) = offsets pc is ++ offsets (pc + span is) js := by
  induction is generalizing pc with
  | nil => simp [span, offsets]
  | cons i is ih =>
    simp only [List.cons_append, offsets, ih, span, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem linearInstrs (e : Env) (pc : Nat) (is : List Instr) :
    (linear e pc is).map Prod.snd = is := by
  induction is generalizing pc with
  | nil => rfl
  | cons i is ih =>
    change i :: (linear e (pc + i.len) is).map Prod.snd = _
    rw [ih]

theorem Walk.append {e : Env} {s mid final : Cpu} {pc : Nat} {is js : List Instr}
    {a b : List DataAccess} {h k : List Nat}
    (first : Walk e s mid pc is a h) (last : Walk e mid final (pc + span is) js b k) :
    Walk e s final pc (is ++ js) (a ++ b) (h ++ k) := by
  have next := run_foldl_eq first.run
  rw [linearInstrs] at next
  refine ⟨?_, ?_, ?_⟩
  · simpa only [linear, offsetsAppend, List.map_append] using first.run.append last.run
  · rw [observe_append, next]
    change accessList (observe s is ++ observe mid js) = _
    have hmem : accessList (observe s is ++ observe mid js) =
        accessList (observe s is) ++ accessList (observe mid js) := List.flatMap_append
    rw [hmem, first.raw, last.raw]
  · rw [observe_append, next, List.map_append, first.height, last.height]

theorem imageFetchValid (p : Preset) (f : Fork) :
    ∀ j : Fin (program p f).length, let item := (program p f)[j]
      instrAt p f item.1 = some item.2 ∧ item.1 + item.2.len ≤ (image p f).size := by
  cases p <;> cases f <;> decide +revert

theorem fetchMember {e : Env} {a : Args} (matchEnv : Match e a) {s : Cpu}
    (loaded : bytesLoaded (image a.preset a.fork) e.base s.mem) {off : Nat} {i : Instr}
    (pc : s.rip = e.base + addr off) (member : (off, i) ∈ program a.preset a.fork) :
    e.fetch s = some i := by
  obtain ⟨n, hn, eq⟩ := List.mem_iff_getElem.mp member
  have h := imageFetchValid a.preset a.fork ⟨n, hn⟩
  change instrAt a.preset a.fork ((program a.preset a.fork)[n]).1 =
      some ((program a.preset a.fork)[n]).2 ∧
    ((program a.preset a.fork)[n]).1 + ((program a.preset a.fork)[n]).2.len ≤ _ at h
  rw [eq] at h
  exact fetch matchEnv loaded pc h.1 h.2

end Lantern.Proofs.X86_64.lantern_node_eth1_check
