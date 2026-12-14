import LanternProofs.X86_64.lantern_db_layout.Execution

namespace Lantern.Proofs.X86_64.lantern_db_layout

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_db_layout
open Lantern.Reference Lantern.Reference.DbLayout
open Lantern.Proofs.DbLayout
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def path (e : Env) : List (Val × Instr) :=
  program.map fun row => (e.base + addr row.1, row.2.1)

theorem pathCloses (e : Env) : closes 0 (path e) = true := rfl

def footprint (e : Env) (a : Args) : List DataAccess :=
  [⟨false, addr a.room, 8⟩, ⟨true, addr a.layout, 8⟩, ⟨true, addr (a.layout + 8), 8⟩,
   ⟨true, addr (a.layout + 16), 8⟩, ⟨false, addr (a.room + 8), 8⟩,
   ⟨true, addr (a.layout + 24), 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩]

structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ obs ∈ observe e.cpu (tr.map Prod.snd), obs.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem initial (e : Env) : Prefix e e.cpu [] [] :=
  ⟨.nil _, rfl, by simp [observe]⟩

private theorem extendPrefix {e : Env} {p : Preset} (hm : Match e p)
    {s t : Cpu} {tr : List (Val × Instr)} {acs ac : List DataAccess} {off : Nat} {i : Instr}
    (r : Prefix e s tr acs) (hmem : bytesLoaded bytes0 e.base s.mem)
    (hpc : s.rip = e.base + addr off) (hop : instrAt off = some i) (hsz : off + i.len ≤ 37)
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
  rw [heq, addr_exact (by omega)]
  exact hj

private def wordStore (m : Mem) (a : Args) (off n : Nat) :=
  m.writeSize .q (addr (a.layout + off)) (addr n)

private theorem wordFrame {m : Memory} {a : Args} (he : entry m a)
    (mem : Mem) {off n : Nat} (ho : off + 8 ≤ layoutBytes) :
    ∀ p, ¬writable m a p → (wordStore mem a off n).read p = mem.read p := by
  intro p hp
  apply writeSize_q_unchanged _ _ _ (shortWordFits (layoutFits he) ho)
  unfold writable at hp
  unfold Within at hp ⊢
  omega

private theorem wordWritten {m : Memory} {a : Args} (he : entry m a)
    (mem : Mem) {off n : Nat} (ho : off + 8 ≤ layoutBytes) (hn : n < 2 ^ 64) :
    WordWrite mem.read (wordStore mem a off n).read (a.layout + off) n := by
  have hf := shortWordFits (layoutFits he) ho
  refine ⟨fun p hp => writeSize_q_unchanged _ _ _ hf p hp, hn, ?_⟩
  rw [wordStore, u64At, Mem.writeSize, show Size.q.bytes = 8 from rfl, readLE_write8 _ _ _ hf, addr_exact hn]

private theorem keepCode (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (mem mem' : Mem) (hs : bytesLoaded bytes0 e.base mem)
    (h : ∀ p, ¬writable m a p → mem'.read p = mem.read p) :
    bytesLoaded bytes0 e.base mem' := by
  refine ⟨hs.1, fun i => ⟨(hs.2 i).1, ?_⟩⟩
  have hi : i.val < 37 := by simpa only [imageSize] using i.isLt
  have hc : code e (e.base + addr i.val) := by
    unfold code
    rw [show e.base + addr i.val - e.base = addr i.val by bv_omega,
      addr_exact (by omega), ha.1.size]
    exact i.isLt
  exact (h _ (fun hw => ha.2.1.dataApart _ hw hc)).trans (hs.2 i).2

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
    rw [BitVec.add_assoc, ← show addr 1 = (1 : Val) by rfl, offsetAddr]
    exact h (1 + j) (by omega)

private theorem sameRead (m m' : Mem) (base : Val)
    (h : ∀ j < 8, m.read (base + addr j) = m'.read (base + addr j)) :
    m.readSize .q base = m'.readSize .q base :=
  readN_congr m m' base 8 h

structure Replay (e : Env) (m : Memory) (a : Args) where
  final : Cpu
  runPrefix : Prefix e final (path e) (footprint e a)
  written : Writes m final.mem.read a (parts (roomSlots m a) (roomRoots m a))
  status : final.regs.get .rax = 0
  returnAbi : Returned e final ∧ floatingState final = floatingState e.cpu
  returnLive : Live final

private theorem savedOther (g : GPR) (h : g ∈ sysvCalleeSaved) :
    (.rsp : GPR) ≠ g ∧ (.rax : GPR) ≠ g := by
  have hc : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
    simpa [sysvCalleeSaved] using h
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private structure Frame (e : Env) (s : Cpu) : Prop where
  sameReg : ∀ g, (.rax : GPR) ≠ g → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  floating : floatingState s = floatingState e.cpu
  live : Live s

private theorem Frame.writeResult {e : Env} {s : Cpu} (f : Frame e s)
    (v len : Val) (flags : Flags) (oracle : Oracle) (hd : flags.df = s.flags.df) :
    Frame e (next { put s .rax v with flags := flags, oracle := oracle } len) := by
  refine ⟨?_, hd.trans f.direction, f.floating, f.live⟩
  intro g hg
  change (s.regs.set .rax v).get g = _
  rw [Regs.get_set_ne _ _ _ _ hg, f.sameReg g hg]

private structure Cursor (e : Env) (off : Nat) (mem : Mem) (acc : Val)
    (tr : List (Val × Instr)) (acs : List DataAccess) where
  state : Cpu
  prefixRun : Prefix e state tr acs
  pc : state.rip = e.base + addr off
  memory : state.mem = mem
  result : state.regs.get .rax = acc
  frame : Frame e state

private theorem Cursor.nextPC {e : Env} {off mem acc tr acs}
    (c : Cursor e off mem acc tr acs) (len : Nat) :
    c.state.rip + addr len = e.base + addr (off + len) := by
  rw [c.pc, BitVec.add_assoc, ← BitVec.ofNat_add]

private def Cursor.advance {e : Env} {p : Preset} {off mem acc tr acs}
    (c : Cursor e off mem acc tr acs) (hm : Match e p)
    {t : Cpu} {mem' : Mem} {acc' : Val} {i : Instr} {data : List DataAccess}
    (hcode : bytesLoaded bytes0 e.base mem) (hop : instrAt off = some i)
    (hsize : off + i.len ≤ 37) (hs : step i c.state = t) (hd : accessOf i c.state = data)
    (hpc : t.rip = c.state.rip + addr i.len) (hf : Frame e t)
    (hmem : t.mem = mem') (hacc : t.regs.get .rax = acc') :
    Cursor e (off + i.len) mem' acc' (tr ++ [(e.base + addr off, i)]) (acs ++ data) :=
  ⟨t, extendPrefix hm c.prefixRun (c.memory.symm ▸ hcode) c.pc hop hsize c.frame.live hs hd
    (c.frame.sameReg .rsp (by decide)), hpc.trans (c.nextPC i.len), hmem, hacc, hf⟩

private def loadWord {e : Env} {p : Preset} {off mem acc tr acs}
    (c : Cursor e off mem acc tr acs) (hm : Match e p) (dst : Nat) (disp : Val) (len : Nat)
    (value : Val) (hcode : bytesLoaded bytes0 e.base mem)
    (hop : instrAt off = some (load disp len)) (hsize : off + len ≤ 37)
    (haddr : e.cpu.regs.get .rdi + disp = addr dst)
    (hword : mem.readSize .q (addr dst) = value) :
    Cursor e (off + len) mem value
      (tr ++ [(e.base + addr off, load disp len)]) (acs ++ [⟨false, addr dst, 8⟩]) := by
  let s := c.state
  let t := next (put s .rax value) (addr len)
  have hread : s.regs.get .rdi + disp = addr dst := by
    rw [c.frame.sameReg .rdi (by decide), haddr]
  refine c.advance hm hcode hop hsize (t := t) ?_ ?_ rfl
    (c.frame.writeResult value (addr len) s.flags s.oracle rfl) c.memory ?_
  · rw [loadStep _ _ _ c.frame.live, hread, c.memory, hword]
  · rw [loadAccess, hread]
  · change (s.regs.set .rax value).get .rax = value
    exact Regs.get_set_same _ _ _

private def storeConstant {e : Env} {p : Preset} {off mem acc tr acs}
    (c : Cursor e off mem acc tr acs) (hm : Match e p) (a : Args)
    (hcode : bytesLoaded bytes0 e.base mem) (hop : instrAt off = some storeFixed)
    (hsize : off + 7 ≤ 37) (hout : e.cpu.regs.get .rsi = addr a.layout) :
    Cursor e (off + 7) (wordStore mem a 0 64) acc
      (tr ++ [(e.base + addr off, storeFixed)]) (acs ++ [⟨true, addr a.layout, 8⟩]) := by
  let t := next { c.state with mem := wordStore mem a 0 64 } 7
  have hptr : c.state.regs.get .rsi = addr a.layout :=
    (c.frame.sameReg .rsi (by decide)).trans hout
  have hf : Frame e t := ⟨c.frame.sameReg, c.frame.direction, c.frame.floating, c.frame.live⟩
  refine c.advance hm hcode hop hsize (t := t) ?_ ?_ rfl hf rfl c.result
  · rw [storeFixedStep _ c.frame.live, hptr, c.memory]
    rfl
  · rw [storeFixedAccess, hptr]

private def storeWord {e : Env} {p : Preset} {off mem n tr acs}
    (c : Cursor e off mem (addr n) tr acs) (hm : Match e p) (a : Args) (dst : Nat)
    (hcode : bytesLoaded bytes0 e.base mem) (hop : instrAt off = some (store (addr dst)))
    (hsize : off + 4 ≤ 37) (hout : e.cpu.regs.get .rsi = addr a.layout) :
    Cursor e (off + 4) (wordStore mem a dst n) (addr n)
      (tr ++ [(e.base + addr off, store (addr dst))]) (acs ++ [⟨true, addr (a.layout + dst), 8⟩]) := by
  let t := next { c.state with mem := wordStore mem a dst n } 4
  have hptr : c.state.regs.get .rsi + addr dst = addr (a.layout + dst) := by
    rw [c.frame.sameReg .rsi (by decide), hout, offsetAddr]
  have hf : Frame e t := ⟨c.frame.sameReg, c.frame.direction, c.frame.floating, c.frame.live⟩
  refine c.advance hm hcode hop hsize (t := t) ?_ ?_ rfl hf rfl c.result
  · rw [storeRegStep _ _ c.frame.live, hptr, c.memory, c.result]
    rfl
  · rw [storeAccess, hptr]

private def scaleSlots {e : Env} {p : Preset} {off mem acc tr acs}
    (c : Cursor e off mem acc tr acs) (hm : Match e p)
    (hcode : bytesLoaded bytes0 e.base mem) (hop : instrAt off = some scale)
    (hsize : off + 4 ≤ 37) (hrange : 2 * acc.toNat < 2 ^ 64) :
    Cursor e (off + 4) mem (acc * 104) (tr ++ [(e.base + addr off, scale)]) acs := by
  let s := c.state
  let f := Flags.mulFlags (Value.imulOverflow .q acc 104)
    (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
    (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
  let o := { s.oracle with cursor := s.oracle.cursor + 4 }
  let t := next { put s .rax (acc * 104) with flags := f, oracle := o } 4
  have hs : 2 * (s.regs.get .rax).toNat < 2 ^ 64 := c.result.symm ▸ hrange
  have hstep : step scale s = t := by
    rw [scaleStep s c.frame.live hs, c.result]
  simpa only [List.append_nil] using c.advance hm hcode hop hsize hstep
    (data := []) rfl rfl (c.frame.writeResult _ _ _ _ rfl) c.memory (by
      change (s.regs.set .rax (acc * 104)).get .rax = (acc * 104)
      exact Regs.get_set_same _ _ _)

private def addHeader {e : Env} {p : Preset} {off mem acc tr acs}
    (c : Cursor e off mem acc tr acs) (hm : Match e p) (value : Val)
    (hcode : bytesLoaded bytes0 e.base mem) (hop : instrAt off = some addFixed)
    (hsize : off + 4 ≤ 37) (hv : acc + 64 = value) :
    Cursor e (off + 4) mem value (tr ++ [(e.base + addr off, addFixed)]) acs := by
  let s := c.state
  let f := Flags.add .q acc 64 s.flags
  let t := next { put s .rax value with flags := f } 4
  have hstep : step addFixed s = t := by
    rw [addStep s c.frame.live, c.result, hv]
  simpa only [List.append_nil] using c.advance hm hcode hop hsize hstep
    (data := []) rfl rfl (c.frame.writeResult _ _ _ _ rfl) c.memory (by
      change (s.regs.set .rax value).get .rax = value
      exact Regs.get_set_same _ _ _)

private def clearResult {e : Env} {p : Preset} {off mem acc tr acs}
    (c : Cursor e off mem acc tr acs) (hm : Match e p)
    (hcode : bytesLoaded bytes0 e.base mem) (hop : instrAt off = some setOK)
    (hsize : off + 2 ≤ 37) :
    Cursor e (off + 2) mem 0 (tr ++ [(e.base + addr off, setOK)]) acs := by
  let s := c.state
  let f := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
  let o := { s.oracle with cursor := s.oracle.cursor + 1 }
  let t := next { put s .rax 0 with flags := f, oracle := o } 2
  have hstep : step setOK s = t := lantern_db_size.successStep s c.frame.live
  simpa only [List.append_nil] using c.advance hm hcode hop hsize hstep
    (data := []) rfl rfl (c.frame.writeResult _ _ _ _ rfl) c.memory (by
      change (s.regs.set .rax 0).get .rax = 0
      exact Regs.get_set_same _ _ _)

private theorem finish {e : Env} {m : Memory} {a : Args} {off mem tr acs}
    (ha : admitted e m a) (c : Cursor e off mem 0 tr acs)
    (hcode : bytesLoaded bytes0 e.base mem) (hop : instrAt off = some ret) (hsize : off + 1 ≤ 37)
    (hret : mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hw : Writes m mem.read a (parts (roomSlots m a) (roomRoots m a)))
    (ht : tr ++ [(e.base + addr off, ret)] = path e)
    (hd : acs ++ [⟨false, e.cpu.regs.get .rsp, 8⟩] = footprint e a) :
    Nonempty (Replay e m a) := by
  let s := c.state
  have hsp : s.regs.get .rsp = e.cpu.regs.get .rsp := c.frame.sameReg .rsp (by decide)
  have hpc : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hsp, c.memory, hret]
  let t := { put s .rsp (s.regs.get .rsp + 8) with rip := s.mem.readSize .q (s.regs.get .rsp) }
  have hcanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by
    rw [hpc]
    exact ha.2.1.returnCanonical
  have hr := extendPrefix ha.1 c.prefixRun (c.memory.symm ▸ hcode) c.pc hop hsize c.frame.live
    (lantern_db_size.returnStep s c.frame.live hcanonical : step ret s = t)
    (show accessOf ret s = [⟨false, e.cpu.regs.get .rsp, 8⟩] by
      change [DataAccess.mk false (s.regs.get .rsp) 8] = _
      rw [hsp]) hsp
  rw [ht, hd] at hr
  refine ⟨⟨t, hr, ?_, ?_, ⟨⟨hpc, ?_, ?_, c.frame.direction⟩, c.frame.floating⟩, c.frame.live⟩⟩
  · change Writes m s.mem.read a _
    rw [c.memory]
    exact hw
  · change (s.regs.set .rsp (s.regs.get .rsp + 8)).get .rax = 0
    rw [Regs.get_set_ne _ _ _ _ (by decide : (.rsp : GPR) ≠ .rax), c.result]
  · change (s.regs.set .rsp (s.regs.get .rsp + 8)).get .rsp = _
    rw [Regs.get_set_same, hsp]
  · intro g hg
    obtain ⟨hs, hx⟩ := savedOther g hg
    change (s.regs.set .rsp (s.regs.get .rsp + 8)).get g = _
    rw [Regs.get_set_ne _ _ _ _ hs, c.frame.sameReg g hx]

theorem replay (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) : Nonempty (Replay e m a) := by
  let s := e.cpu
  have hi := ha.2.1
  have hload : bytesLoaded bytes0 e.base s.mem := ha.1.loaded ▸ hi.loaded
  have hLive : Live s := hi.live
  have hRoom : s.regs.get .rdi = addr a.room := hi.argValues 0 (by simp [argsList])
  have hOut : s.regs.get .rsi = addr a.layout := hi.argValues 1 (by simp [argsList])
  have hpc : s.rip = e.base := by simpa [ha.1.offset] using hi.pc
  have hsf := shortWordFits he.2.1 (k := 0) (by decide)
  have hrf := shortWordFits he.2.1 (k := 8) (by decide)
  let val := parts (roomSlots m a) (roomRoots m a)
  let m1 := wordStore s.mem a 0 val.slotsOffset
  let m2 := wordStore m1 a 8 val.slotsCount
  let m3 := wordStore m2 a 16 val.rootsOffset
  let m4 := wordStore m3 a 24 val.rootsCount
  have f1 := wordFrame he s.mem (off := 0) (n := val.slotsOffset) (by decide)
  have f2 := wordFrame he m1 (off := 8) (n := val.slotsCount) (by decide)
  have f3 := wordFrame he m2 (off := 16) (n := val.rootsOffset) (by decide)
  have f4 := wordFrame he m3 (off := 24) (n := val.rootsCount) (by decide)
  have hcode1 := keepCode e m a ha s.mem m1 hload f1
  have hcode2 := keepCode e m a ha m1 m2 hcode1 f2
  have hcode3 := keepCode e m a ha m2 m3 hcode2 f3
  have hcode4 := keepCode e m a ha m3 m4 hcode3 f4
  have hr : m3.readSize .q (addr (a.room + 8)) = addr val.rootsCount := by
    have hf : m3.readSize .q (addr (a.room + 8)) = s.mem.readSize .q (addr (a.room + 8)) := by
      apply sameRead
      intro j hj
      have hw := roomOutsideLayout he (roomByte he (off := 8) (i := j) (by omega))
      exact (f3 _ hw).trans ((f2 _ hw).trans (f1 _ hw))
    rw [hf]
    exact readSize_q_eq_ofNat_u64At _ _ _ hi.memory hrf
  have hs : s.mem.readSize .q (addr a.room) = addr val.slotsCount :=
    readSize_q_eq_ofNat_u64At _ _ _ hi.memory hsf
  have hmul : addr val.slotsCount * 104 + 64 = addr val.rootsOffset :=
    rootOffsetWord (roomSlots m a) (roomRoots m a)
  have hslotsWord : 2 * (addr val.slotsCount).toNat < 2 ^ 64 := by
    rw [addr_exact (show val.slotsCount < 2 ^ 64 from DbSize.u64At_lt m a.room)]
    have hrange := he.2.2.2.2.2.2.1.2
    change roomRoots m a * 8 + roomSlots m a * 104 + 64 < 2 ^ 64 at hrange
    change 2 * roomSlots m a < 2 ^ 64
    omega
  have hretWord : m4.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    apply sameRead
    intro j hj
    have hw := (hi.stackApart _ (returnSlotIsStack e ha.1.bound hj)).2.2
    exact (f4 _ hw).trans ((f3 _ hw).trans ((f2 _ hw).trans (f1 _ hw)))
  have ww := wordsWritten (p := val) he
    (wordWritten he s.mem (off := 0) (by decide) (by decide : 64 < 2 ^ 64))
    (wordWritten he m1 (off := 8) (by decide) (DbSize.u64At_lt m _))
    (wordWritten he m2 (off := 16) (by decide) (rootOffset_lt he.2.2.2.2.2.2.1))
    (wordWritten he m3 (off := 24) (by decide) (DbSize.u64At_lt m _))
  have hw : Writes m m4.read a val := { ww with frame := fun p hp => (ww.frame p hp).trans (hi.memory p) }
  let c0 : Cursor e 0 s.mem (s.regs.get .rax) [] [] :=
    ⟨s, initial e, by simpa using hpc, rfl, rfl, ⟨fun _ _ => rfl, hi.direction, rfl, hLive⟩⟩
  let c1 := loadWord c0 ha.1 a.room 0 3 (addr val.slotsCount) hload rfl (by decide)
    (by change s.regs.get .rdi + 0#64 = _; rwa [BitVec.add_zero]) hs
  let c2 := storeConstant c1 ha.1 a hload rfl (by decide) hOut
  let c3 := storeWord c2 ha.1 a 8 hcode1 rfl (by decide) hOut
  let c4 := scaleSlots c3 ha.1 hcode2 rfl (by decide) hslotsWord
  let c5 := addHeader c4 ha.1 (addr val.rootsOffset) hcode2 rfl (by decide) hmul
  let c6 := storeWord c5 ha.1 a 16 hcode2 rfl (by decide) hOut
  let c7 := loadWord c6 ha.1 (a.room + 8) 8 4 (addr val.rootsCount) hcode3 rfl (by decide)
    (by change s.regs.get .rdi + addr 8 = _; rw [hRoom, offsetAddr]) hr
  let c8 := storeWord c7 ha.1 a 24 hcode3 rfl (by decide) hOut
  let c9 := clearResult c8 ha.1 hcode4 rfl (by decide)
  exact finish ha c9 hcode4 rfl (by decide) hretWord hw rfl rfl

end Lantern.Proofs.X86_64.lantern_db_layout
