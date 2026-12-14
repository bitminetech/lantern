import LanternProofs.ARM64.lantern_db_layout.Execution

namespace Lantern.Proofs.ARM64.lantern_db_layout

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_db_layout
open Lantern.Reference Lantern.Reference.DbLayout Lantern.Proofs.DbLayout
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open lantern_committee_cache_size (canRead_of_perm_mono canWrite_of_perm_eq)

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.state.sp,
    match off with
    | 0 => [⟨false, addr a.room, 8⟩]
    | 8 => [⟨true, addr a.layout, 8⟩, ⟨true, addr (a.layout + 8), 8⟩]
    | 20 => [⟨false, addr (a.room + 8), 8⟩]
    | 24 => [⟨true, addr (a.layout + 16), 8⟩, ⟨true, addr (a.layout + 24), 8⟩]
    | _ => [], none⟩

def events (e : Env) (a : Args) : List Event :=
  (List.range 9).map fun i => atOffset e a (4 * i)

private structure Prefix (e : Env) (s : State) (evs : List Event) : Prop where
  walk : ∀ {f tail}, DWalk e.prog e.mkEvent 0 s f tail → DWalk e.prog e.mkEvent 0 e.state f (evs ++ tail)

private theorem initial (e : Env) : Prefix e e.state [] := ⟨fun h => h⟩

private theorem advance {e : Env} {p : Preset} (hm : Match e p)
    {s t : State} {prior : List Event} {i : Fin 9}
    (pref : Prefix e s prior) (hmem : e.prog.CodeLoaded s.mem)
    (hp : s.pc = e.base + addr (4 * i.val)) (hlive : s.status = .Running)
    (hc : isReturn instrs[i.val]! = false) (hn : isCall instrs[i.val]! = false)
    (hstep : e.prog.evalInst instrs[i.val]! s = t)
    (hev : event instrs[i.val]! s = atOffset e a (4 * i.val)) :
    Prefix e t (prior ++ [atOffset e a (4 * i.val)]) := by
  constructor
  intro f tail rest
  have hwalk : DWalk e.prog e.mkEvent 0 s f (e.mkEvent instrs[i.val]! s :: tail) := by
    apply dwalk_flat_step hlive (fetch hm hmem hp) hc hn
    rwa [hstep]
  have stepEvent : e.mkEvent instrs[i.val]! s = atOffset e a (4 * i.val) := by
    rw [hm.event, hev]
  rw [stepEvent] at hwalk
  simpa only [List.append_assoc, List.singleton_append] using pref.walk hwalk

private theorem fetchLast {e : Env} {p : Preset} (hm : Match e p)
    {s f : State} {prior : List Event} {i : Fin 9}
    (pref : Prefix e s prior) (hmem : e.prog.CodeLoaded s.mem)
    (hp : s.pc = e.base + addr (4 * i.val)) (hlive : s.status = .Running)
    (hi : instrs[i.val]! = retInst) (hstep : e.prog.evalInst retInst s = f)
    (hev : event retInst s = atOffset e a (4 * i.val)) :
    DWalk e.prog e.mkEvent 0 e.state f (prior ++ [atOffset e a (4 * i.val)]) := by
  have hf := fetch hm hmem hp
  rw [hi] at hf
  have alive : (e.prog.evalInst retInst s).status = .Running := by rw [lantern_db_size.retStep]; exact hlive
  have h := DWalk.last hlive hf (by rfl : isReturn retInst = true) alive (mkEv := e.mkEvent)
  rw [hstep] at h
  have hEvent : e.mkEvent retInst s = atOffset e a (4 * i.val) := by
    rw [hm.event, hev]
  rw [hEvent] at h
  exact pref.walk h

private def wordStore (mem : Arm64.Memory) (a : Args) (off n : Nat) :=
  mem.write64 (addr (a.layout + off)) (addr n)

private theorem wordFrame {m : Lantern.Reference.Memory} {a : Args} (he : entry m a)
    (mem : Arm64.Memory) {off n : Nat} (ho : off + 8 ≤ layoutBytes) :
    ∀ p, ¬writable m a p → (wordStore mem a off n).read8 p = mem.read8 p := by
  intro p hp
  apply read8_write64_outside _ _ (shortWordFits (layoutFits he) ho)
  unfold writable at hp
  unfold Within at hp ⊢
  omega

private theorem wordWritten {m : Lantern.Reference.Memory} {a : Args} (he : entry m a)
    (mem : Arm64.Memory) {off n : Nat} (ho : off + 8 ≤ layoutBytes) (hn : n < 2 ^ 64) :
    WordWrite mem.read8 (wordStore mem a off n).read8 (a.layout + off) n := by
  have hf := shortWordFits (layoutFits he) ho
  exact ⟨fun p hp => read8_write64_outside mem _ hf _ p hp, hn,
    (readLE_write64 _ _ _ hf).trans (addr_exact hn)⟩

private theorem keepCode (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (mem : Arm64.Memory) {off n : Nat}
    (hs : e.prog.CodeLoaded mem)
    (h : ∀ p, ¬writable m a p → (wordStore mem a off n).read8 p = mem.read8 p) :
    e.prog.CodeLoaded (wordStore mem a off n) := by
  unfold Program.CodeLoaded at hs ⊢
  obtain ⟨hal, hfit, hbytes⟩ := hs
  refine ⟨hal, hfit, fun j hj => ?_⟩
  let p := e.prog.base + addr j
  have hlen : e.prog.code.length = 36 := by
    rw [ha.1.program, program, ofWords_code_length, Array.length_toList, wordsSize]
  have hb : e.prog.base = e.base := by rw [ha.1.program]; rfl
  have hbounds : e.base.toNat + 36 ≤ 2 ^ 64 := by simpa only [ha.1.size] using ha.2.1.placed
  have hj' : j < 36 := by rwa [hlen] at hj
  have hpc : p.toNat = e.base.toNat + j := by
    change (e.prog.base + addr j).toNat = _
    rw [hb, BitVec.toNat_add, addr_exact (by omega), Nat.mod_eq_of_lt (by omega)]
  have hi : image e p := by unfold image Within; rw [hpc, ha.1.size]; omega
  obtain ⟨rd, perm, lazy⟩ := hbytes j hj
  exact ⟨(h _ (fun hw => ha.2.1.dataApart _ hw hi)).trans rd,
    (perm_write64 mem _ p _).trans perm, isLazyFree_write64_false mem _ p _ lazy⟩

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e a)
  written : Writes m final.mem.read8 a (parts (roomSlots m a) (roomRoots m a))
  status : final.readReg64 (r 0) = 0
  returnAbi : Returned e final ∧ floatingState final = floatingState e.state
  running : final.status = .Running

private theorem pcNext {e : Env} {b : BitVec 64} {n : Nat} (h : b = e.base + addr n) :
    b + 4 = e.base + addr (n + 4) := by
  rw [h, BitVec.add_assoc, ← show addr 4 = (4 : BitVec 64) by rfl, offsetAddr]

private theorem readAdvance (s : State) (k : Nat) :
    s.advancePC.readReg64 (r k) = s.readReg64 (r k) := rfl

private theorem readSetMem (s : State) (m : Arm64.Memory) (k : Nat) :
    (s.setMem m).readReg64 (r k) = s.readReg64 (r k) := rfl

private theorem readPut (s : State) (i j : Nat) (v : BitVec 64)
    (h : BitVec.ofNat 5 j ≠ BitVec.ofNat 5 i) :
    (put s i v).readReg64 (r j) = s.readReg64 (r j) :=
  writeReg64_readReg64_diff s _ _ v h

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) : Nonempty (Replay e m a) := by
  let s := e.state
  let p := e.prog
  let val := parts (roomSlots m a) (roomRoots m a)
  have hi := ha.2.1
  have hIn : s.readReg64 (r 0) = addr a.room := hi.argRegs 0 (by simp [argsList])
  have hOut : s.readReg64 (r 1) = addr a.layout := hi.argRegs 1 (by simp [argsList])
  have hLive : s.status = .Running := hi.running
  have hpc : s.pc = e.base + addr 0 := by rw [hi.pc, ha.1.offset]
  let m1 := wordStore s.mem a 0 val.slotsOffset
  let m2 := wordStore m1 a 8 val.slotsCount
  let m3 := wordStore m2 a 16 val.rootsOffset
  let m4 := wordStore m3 a 24 val.rootsCount
  have f1 := wordFrame he s.mem (off := 0) (n := val.slotsOffset) (by decide)
  have f2 := wordFrame he m1 (off := 8) (n := val.slotsCount) (by decide)
  have f3 := wordFrame he m2 (off := 16) (n := val.rootsOffset) (by decide)
  have f4 := wordFrame he m3 (off := 24) (n := val.rootsCount) (by decide)
  have pc1 := keepCode e m a ha s.mem hi.loaded f1
  have pc2 := keepCode e m a ha m1 pc1 f2
  have pc3 := keepCode e m a ha m2 pc2 f3
  have pc4 := keepCode e m a ha m3 pc3 f4
  have hwr (off : Nat) (ho : off + 8 ≤ layoutBytes) :
      s.mem.canWrite (addr (a.layout + off)) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    exact (hi.writePerm _ (layoutByte he (by omega : off + j < layoutBytes))).2
  have hrd (off : Nat) (ho : off + 8 ≤ 16) :
      s.mem.canRead (addr (a.room + off)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact hi.readPerm _ (roomByte he (by omega : off + j < 16))
  have hp2 (q : Lantern.Reference.Address) : m2.perm q = s.mem.perm q :=
    (perm_write64 m1 _ q _).trans (perm_write64 s.mem _ q _)
  have hl2 (q : Lantern.Reference.Address) : s.mem.isLazyFree q = false → m2.isLazyFree q = false :=
    fun h => isLazyFree_write64_false m1 _ q _ (isLazyFree_write64_false s.mem _ q _ h)
  have hSlots : s.mem.read64 (addr a.room) = addr val.slotsCount := by
    apply BitVec.eq_of_toNat_eq
    change (s.mem.read64 (addr a.room)).toNat = (addr (u64At m a.room)).toNat
    rw [read64_toNat_eq_u64At _ _ hi.memory, addr_exact (DbSize.u64At_lt m _)]
  have hRoots : m2.read64 (addr (a.room + 8)) = addr val.rootsCount := by
    apply BitVec.eq_of_toNat_eq
    change (m2.read64 (addr (a.room + 8))).toNat = (addr (u64At m (a.room + 8))).toNat
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl), addr_exact (DbSize.u64At_lt m _)]
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    have hr := roomByte he (off := 8) (i := j) (by omega)
    rw [offsetAddr] at hr
    have hw := roomOutsideLayout he hr
    exact (f2 _ hw).trans ((f1 _ hw).trans (hi.memory _))
  let s1 := (put s 9 (addr val.slotsCount)).advancePC
  let s2 := (put s1 10 64).advancePC
  let s3 := (s2.setMem m2).advancePC
  let s4 := (put s3 11 104).advancePC
  let s5 := (put s4 10 (addr val.rootsOffset)).advancePC
  let s6 := (put s5 9 (addr val.rootsCount)).advancePC
  let s7 := (s6.setMem m4).advancePC
  let s8 := (put s7 0 0).advancePC
  let out := s8.setPC (s8.readReg64 (r 30))
  have hp1 : s1.pc = e.base + addr 4 := pcNext hpc
  have hp2' : s2.pc = e.base + addr 8 := pcNext hp1
  have hp3 : s3.pc = e.base + addr 12 := pcNext hp2'
  have hp4 : s4.pc = e.base + addr 16 := pcNext hp3
  have hp5 : s5.pc = e.base + addr 20 := pcNext hp4
  have hp6 : s6.pc = e.base + addr 24 := pcNext hp5
  have hp7 : s7.pc = e.base + addr 28 := pcNext hp6
  have hp8 : s8.pc = e.base + addr 32 := pcNext hp7
  have reg0 (v : BitVec 64) : v + (0 : BitVec 64) = v := BitVec.add_zero _
  have st0 : p.evalInst (loadRoom 0) s = s1 := by
    have hm0 : s.mem.canRead (s.readReg64 (r 0) + (0 : BitVec 64)) 8 = true := by
      rw [hIn, reg0]; exact hrd 0 (by decide)
    rw [lantern_db_size.loadStep p s 9 0 hm0, hIn, reg0, hSlots]
  have st1 : p.evalInst (movZ 10 64) s1 = s2 := lantern_db_size.moveStep p s1 10 64
  have st2 : p.evalInst (storePair 0) s2 = s3 := by
    have ha0 : s2.readReg64 (r 1) + (0 : BitVec 64) = addr a.layout := by
      change s.readReg64 (r 1) + 0 = _
      rw [hOut, reg0]
    rw [pairStep p s2 0 (by rw [ha0]; exact hwr 0 (by decide))
      (by rw [ha0, ← show addr 8 = 8#64 by rfl, offsetAddr]; exact hwr 8 (by decide))]
    rw [ha0, ← show addr 8 = 8#64 by rfl, offsetAddr]
    rfl
  have st3 : p.evalInst (movZ 11 104) s3 = s4 := lantern_db_size.moveStep p s3 11 104
  have st4 : p.evalInst madd s4 = s5 := by
    rw [maddStep]
    change (put s4 10 (addr val.slotsCount * 104 + 64)).advancePC = _
    exact congrArg (fun w => (put s4 10 w).advancePC)
      (rootOffsetWord (roomSlots m a) (roomRoots m a))
  have st5 : p.evalInst (loadRoom 8) s5 = s6 := by
    have hh : s5.readReg64 (r 0) + (8 : BitVec 64) = addr (a.room + 8) := by
      change s.readReg64 (r 0) + addr 8 = _
      rw [hIn, offsetAddr]
    rw [lantern_db_size.loadStep p s5 9 8 (by rw [hh]; exact canRead_of_perm_mono hp2 hl2 _ _ (hrd 8 (by decide)))]
    rw [hh]
    change (put s5 9 (m2.read64 (addr (a.room + 8)))).advancePC = _
    rw [hRoots]
  have st6 : p.evalInst (storePair 16) s6 = s7 := by
    have ha16 : s6.readReg64 (r 1) + (16 : BitVec 64) = addr (a.layout + 16) := by
      change s.readReg64 (r 1) + addr 16 = _
      rw [hOut, offsetAddr]
    rw [pairStep p s6 16
      (by rw [ha16]; exact (canWrite_of_perm_eq hp2 _ _).trans (hwr 16 (by decide)))
      (by rw [ha16, ← show addr 8 = 8#64 by rfl, offsetAddr]
          exact (canWrite_of_perm_eq hp2 _ _).trans (hwr 24 (by decide)))]
    rw [ha16, ← show addr 8 = 8#64 by rfl, offsetAddr]
    rfl
  have st7 : p.evalInst (movZ 0 0) s7 = s8 := lantern_db_size.moveStep p s7 0 0
  have ev0 : event (loadRoom 0) s = atOffset e a 0 := by
    change Event.mk s.pc s.sp [⟨false, s.readReg64 (r 0) + 0, 8⟩] none = _
    rw [hpc, hIn, reg0]
    rfl
  have ev2 : event (storePair 0) s2 = atOffset e a 8 := by
    change Event.mk s2.pc s.sp [⟨true, s.readReg64 (r 1) + 0, 8⟩,
      ⟨true, s.readReg64 (r 1) + 0 + addr 8, 8⟩] none = _
    rw [hp2', hOut, reg0, offsetAddr]
    rfl
  have ev5 : event (loadRoom 8) s5 = atOffset e a 20 := by
    change Event.mk s5.pc s.sp [⟨false, s.readReg64 (r 0) + addr 8, 8⟩] none = _
    rw [hp5, hIn, offsetAddr]
    rfl
  have ev6 : event (storePair 16) s6 = atOffset e a 24 := by
    change Event.mk s6.pc s.sp [⟨true, s.readReg64 (r 1) + addr 16, 8⟩,
      ⟨true, s.readReg64 (r 1) + addr 16 + addr 8, 8⟩] none = _
    rw [hp6, hOut, offsetAddr, offsetAddr]
    rfl
  have step1 := advance (a := a) ha.1 (i := ⟨0, by decide⟩) (initial e) hi.loaded hpc hLive rfl rfl st0 ev0
  have step2 := advance (a := a) ha.1 (i := ⟨1, by decide⟩) step1 hi.loaded hp1 hLive rfl rfl st1
    (show event (movZ 10 64) s1 = atOffset e a 4 by change Event.mk s1.pc s.sp [] none = _; rw [hp1]; rfl)
  have step3 := advance (a := a) ha.1 (i := ⟨2, by decide⟩) step2 hi.loaded hp2' hLive rfl rfl st2 ev2
  have step4 := advance (a := a) ha.1 (i := ⟨3, by decide⟩) step3 pc2 hp3 hLive rfl rfl st3
    (show event (movZ 11 104) s3 = atOffset e a 12 by change Event.mk s3.pc s.sp [] none = _; rw [hp3]; rfl)
  have step5 := advance (a := a) ha.1 (i := ⟨4, by decide⟩) step4 pc2 hp4 hLive rfl rfl st4
    (show event madd s4 = atOffset e a 16 by change Event.mk s4.pc s.sp [] none = _; rw [hp4]; rfl)
  have step6 := advance (a := a) ha.1 (i := ⟨5, by decide⟩) step5 pc2 hp5 hLive rfl rfl st5 ev5
  have step7 := advance (a := a) ha.1 (i := ⟨6, by decide⟩) step6 pc2 hp6 hLive rfl rfl st6 ev6
  have step8 := advance (a := a) ha.1 (i := ⟨7, by decide⟩) step7 pc4 hp7 hLive rfl rfl st7
    (show event (movZ 0 0) s7 = atOffset e a 28 by change Event.mk s7.pc s.sp [] none = _; rw [hp7]; rfl)
  have step9 := fetchLast (a := a) ha.1 (i := ⟨8, by decide⟩) step8 pc4 hp8 hLive rfl
    (lantern_db_size.retStep p s8)
    (show event retInst s8 = atOffset e a 32 by change Event.mk s8.pc s.sp [] none = _; rw [hp8]; rfl)
  have ww := wordsWritten (p := val) he
    (wordWritten he s.mem (off := 0) (by decide) (by decide : 64 < 2 ^ 64))
    (wordWritten he m1 (off := 8) (by decide) (DbSize.u64At_lt m _))
    (wordWritten he m2 (off := 16) (by decide) (rootOffset_lt he.2.2.2.2.2.2.1))
    (wordWritten he m3 (off := 24) (by decide) (DbSize.u64At_lt m _))
  refine ⟨⟨out, step9, {ww with frame := ?_}, rfl, ⟨?_, rfl⟩, hLive⟩⟩
  · intro q hq
    exact (ww.frame q hq).trans (hi.memory q)
  · refine ⟨rfl, rfl, ?_, rfl⟩
    intro k hlo hhi
    change s8.readReg64 (r k) = _
    have hreg (i : Nat) (h : i ≤ 11) : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 i := by
      intro heq
      have hn := congrArg BitVec.toNat heq
      change k % 32 = i % 32 at hn
      omega
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, readAdvance, readSetMem,
      readPut _ 0 k _ (hreg 0 (by decide)), readPut _ 9 k _ (hreg 9 (by decide)),
      readPut _ 10 k _ (hreg 10 (by decide)), readPut _ 11 k _ (hreg 11 (by decide))]
    rfl

end Lantern.Proofs.ARM64.lantern_db_layout
