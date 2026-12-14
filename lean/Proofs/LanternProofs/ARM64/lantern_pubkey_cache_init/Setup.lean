import LanternProofs.ARM64.lantern_pubkey_cache_init.Extent

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)
open lantern_pubkey_cache_size (Addr put movPatch execMovZ wordAddr BytesRelation canWrite_of_perm_eq)

set_option maxHeartbeats 9000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem evalStore (s : State) (src : Reg) (base : Nat) (off : Addr)
    (h : s.mem.canWrite (s.readReg64 (argReg base) + off) 8 = true) :
    run (write64 src base off) s =
      (s.setMem (s.mem.write64 (s.readReg64 (argReg base) + off) (s.readReg64 src))).advancePC := by
  have ha : evalAddrMode s (.Offset (argReg base) off) = (s.readReg64 (argReg base) + off, none) := rfl
  have hs : checkAddrSPAligned s (.Offset (argReg base) off) = true := rfl
  simp only [write64, execInstWithSvc, execStr, hs, Bool.not_true, Bool.false_eq_true,
    ite_false, ha, MemWidth.bytes, h, Arm64.Memory.writeSized]

theorem storeAt {e : Env} {m : Reference.Memory} {a : Args} {s : State} {mem : Arm64.Memory} {i : Nat}
    (ha : admitted e m a) (he : Entry m a)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent)
    (hs : Local e s mem i) (perm : ∀ p, mem.perm p = e.state.mem.perm p)
    (src : Reg) (base : Nat) (off : Addr) (w : WordWrite)
    (whereAt : s.readReg64 (argReg base) + off = addr (a.cache + w.1))
    (value : s.readReg64 src = addr w.2) (hv : w.2 < 2 ^ 64)
    (hw : w ∈ fixedWrites a.preset (u64At m a.validators) ++ entryWrites a.preset (u64At m a.validators))
    (hi : i < 39) (lookup : (instrs a.preset)[i]! = write64 src base off) :
    let mem' := mem.write64 (addr (a.cache + w.1)) (addr w.2)
    let t := (s.setMem mem').advancePC
    Local e t mem' (i + 1) ∧ (∀ p, mem'.perm p = e.state.mem.perm p) ∧
      mem'.read8 = storeWord mem.read8 (a.cache + w.1) w.2 ∧
      Segment e s t [plain e (4 * i) [⟨true, addr (a.cache + w.1), 8⟩]] := by
  intro mem' t
  have hword := wordWithin hsize (base := a.cache) hw
  have hf : Fits (a.cache + w.1) 8 := by
    have hb := he.cacheFit
    have ho := hword.2.2.1
    unfold Fits at *
    omega
  have wb : e.state.mem.canWrite (addr (a.cache + w.1)) 8 = true :=
    canWrite8_of_canWrite1 _ _ (fun j hj => (ha.2.writePerm _ (hword.2.2.2 _ (wordAddr hf hj))).2)
  have wbs : s.mem.canWrite (s.readReg64 (argReg base) + off) 8 = true := by
    rw [hs.mem, whereAt, canWrite_of_perm_eq perm]
    exact wb
  have rel : BytesRelation mem mem' (Within (a.cache + w.1) 8) :=
    ⟨fun p hp => read8_write64_outside _ _ hf _ _ hp, fun p => perm_write64 _ _ p _,
      fun p => isLazyFree_write64_false _ _ p _⟩
  have hload : e.prog.CodeLoaded mem' :=
    storesPreserveCode rel ha.1 ha.2.placed (fun p hp => ha.2.dataApart p (hword.2.2.2 p hp)) hs.loaded
  refine ⟨⟨addPC hs.pc, ⟨hs.frame.running, hs.frame.sp, hs.frame.saved, hs.frame.floating⟩,
    rfl, hload⟩, fun p => (rel.perm p).trans (perm p), exactStore _ _ _ hf hv, ?_⟩
  refine takeStep ha.1 hs hi lookup rfl rfl ?_ ?_ rfl
  · rw [evalStore _ _ _ _ wbs, hs.mem, whereAt, value]
  · change ([⟨true, s.readReg64 (argReg base) + off, 8⟩] : List DataAccess) = _
    rw [whereAt]

theorem makeConstant {e : Env} {p : Preset} {f : Fork} {s : State} {m : Arm64.Memory} {i : Nat}
    (hm : Match e p f) (hs : Local e s m i) (k : Nat) (hk : k < 18) (v : BitVec 16)
    (hi : i < 39) (lookup : (instrs p)[i]! = movZ k v) :
    let t := put s k (v.zeroExtend 64)
    Local e t m (i + 1) ∧ Segment e s t [plain e (4 * i)] :=
  ⟨localPut hs k hk _, takeStep hm hs hi lookup rfl rfl (execMovZ _ _ _) rfl rfl⟩

theorem patchConstant {e : Env} {p : Preset} {f : Fork} {s : State} {m : Arm64.Memory} {i : Nat}
    (hm : Match e p f) (hs : Local e s m i) (k : Nat) (hk : k < 18) (v : BitVec 16) (shift : Nat)
    (old new : Addr) (hr : s.readReg64 (argReg k) = old) (hv : movPatch old v shift = new)
    (hi : i < 39) (lookup : (instrs p)[i]! = movK k v shift) :
    Local e (put s k new) m (i + 1) ∧ Segment e s (put s k new) [plain e (4 * i)] := by
  refine ⟨localPut hs k hk _, takeStep hm hs hi lookup rfl rfl ?_ rfl rfl⟩
  rw [evalMovePatch, hr, hv]

theorem addReg {e : Env} {p : Preset} {f : Fork} {s : State} {m : Arm64.Memory} {i : Nat}
    (hm : Match e p f) (hs : Local e s m i) (k rn rm : Nat) (hk : k < 18)
    (v : Addr) (hv : s.readReg64 (argReg rn) + s.readReg64 (argReg rm) = v)
    (hi : i < 39) (lookup : (instrs p)[i]! = add k rn rm) :
    Local e (put s k v) m (i + 1) ∧ Segment e s (put s k v) [plain e (4 * i)] := by
  refine ⟨localPut hs k hk _, takeStep hm hs hi lookup rfl rfl ?_ rfl rfl⟩
  rw [evalAdd]
  exact congrArg (put s k) hv

theorem subtractImm {e : Env} {p : Preset} {f : Fork} {s : State} {m : Arm64.Memory} {i : Nat}
    (hm : Match e p f) (hs : Local e s m i) (k rn : Nat) (hk : k < 18) (imm : BitVec 12)
    (v : Addr) (hv : s.readReg64 (argReg rn) - imm.zeroExtend 64 = v)
    (hi : i < 39) (lookup : (instrs p)[i]! = subtract k rn imm) :
    Local e (put s k v) m (i + 1) ∧ Segment e s (put s k v) [plain e (4 * i)] := by
  refine ⟨localPut hs k hk _, takeStep hm hs hi lookup rfl rfl ?_ rfl rfl⟩
  rw [evalSubtract]
  exact congrArg (put s k) hv

def firstFields (e : Env) (a : Args) : List Event :=
  [plain e 56, plain e 60 [⟨true, addr (a.cache + 8), 8⟩],
   plain e 64 [⟨true, addr (a.cache + 16), 8⟩], plain e 68 [⟨true, addr (a.cache + 24), 8⟩],
   plain e 72 [⟨true, addr (a.cache + sigUsed), 8⟩]]

def lastFields (e : Env) (a : Args) : List Event :=
  [plain e 76, plain e 80, plain e 84 [⟨true, addr (a.cache + sigRoom), 8⟩],
   plain e 88, plain e 92, plain e 96, plain e 100 [⟨true, addr (a.cache + syncValid), 8⟩]]

def fixedEvents (e : Env) (a : Args) : List Event := firstFields e a ++ lastFields e a

def cursorEvents (e : Env) : List Event := [plain e 104, plain e 108, plain e 112]

structure Setup (e : Env) (m : Reference.Memory) (a : Args) (start : State) where
  state : State
  ready : LoopState e a m state 0 (u64At m a.validators)
  steps : Segment e start state (fixedEvents e a ++ cursorEvents e)

private theorem inFixed (a : Args) (n : Nat) {w : WordWrite} (hw : w ∈ fixedWrites a.preset n) :
    w ∈ fixedWrites a.preset n ++ entryWrites a.preset n := List.mem_append_left _ hw

private def initialOutput (m : Reference.Memory) (a : Args) : Reference.Memory :=
  storeWord (storeWord (storeWord (storeWord m (a.cache + 8) validatorStride)
    (a.cache + 16) (fixedBytes a.preset)) (a.cache + 24) (u64At m a.validators)) (a.cache + sigUsed) 0

structure Fixed (e : Env) (m : Reference.Memory) (a : Args) (start : State) (i : Nat)
    (output : Reference.Memory) (events : List Event) where
  state : State
  mem : Arm64.Memory
  localState : Local e state mem i
  perm : ∀ p, mem.perm p = e.state.mem.perm p
  bytes : mem.read8 = output
  cache : state.readReg64 (argReg 1) = addr a.cache
  count : state.readReg64 (argReg 9) = addr (u64At m a.validators)
  stride : state.readReg64 (argReg 10) = 152
  fixed : state.readReg64 (argReg 11) = addr (fixedBytes a.preset)
  steps : Segment e start state events

private theorem replayFirstFields {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : Entry m a) (p : Prefix e m a) (q : Extent e m a p)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent) :
    Nonempty (Fixed e m a q.state 19 (initialOutput m a) (firstFields e a)) := by
  have fixedFit (preset : Preset) : fixedBytes preset < 2 ^ 64 := by cases preset <;> decide
  let n := u64At m a.validators
  let f := fixedBytes a.preset
  have l14 : Local e q.state e.state.mem 14 := by
    have l := q.localState
    rw [ite_eq_right (Nat.not_lt_of_ge hsize)] at l
    exact l
  have p14 : ∀ p, e.state.mem.perm p = e.state.mem.perm p := fun _ => rfl
  let s15 := put q.state 12 128
  obtain ⟨l15, t15⟩ := makeConstant ha.1 l14 12 (by decide) 128 (by decide) (by cases a.preset <;> rfl)
  have r15 : s15.readReg64 (argReg 12) = addr validatorStride := by
    rw [validatorStride_eq]
    exact putRead (k := 12) (by decide) _
  have cache15 : s15.readReg64 (argReg 1) = addr a.cache :=
    (putOther (s := q.state) (k := 12) (g := 1) (by decide) (by decide) (by decide) _).trans q.cache
  have fixed15 : s15.readReg64 (argReg 11) = addr f :=
    (putOther (s := q.state) (k := 12) (g := 11) (by decide) (by decide) (by decide) _).trans q.fixed
  have count15 : s15.readReg64 (argReg 9) = addr n :=
    (putOther (s := q.state) (k := 12) (g := 9) (by decide) (by decide) (by decide) _).trans q.count
  have stride15 : s15.readReg64 (argReg 10) = 152 :=
    (putOther (s := q.state) (k := 12) (g := 10) (by decide) (by decide) (by decide) _).trans q.stride
  have a15 : s15.readReg64 (argReg 1) + 8#64 = addr (a.cache + 8) := by
    rw [cache15]
    exact (BitVec.ofNat_add _ _).symm
  let m16 := e.state.mem.write64 (addr (a.cache + 8)) (addr validatorStride)
  let s16 := (s15.setMem m16).advancePC
  obtain ⟨l16, p16, b16, t16⟩ := storeAt ha he hsize l15 p14 (argReg 12) 1 8 (8, validatorStride)
    a15 r15 (by decide) (inFixed a n (by simp [fixedWrites])) (by decide) (by cases a.preset <;> rfl)
  have a16 : s16.readReg64 (argReg 1) + 16#64 = addr (a.cache + 16) := by
    change s15.readReg64 (argReg 1) + 16#64 = _
    rw [cache15]
    exact (BitVec.ofNat_add _ _).symm
  let m17 := m16.write64 (addr (a.cache + 16)) (addr f)
  let s17 := (s16.setMem m17).advancePC
  obtain ⟨l17, p17, b17, t17⟩ := storeAt ha he hsize l16 p16 (argReg 11) 1 16 (16, f)
    a16 fixed15 (fixedFit a.preset) (inFixed a n (by simp [fixedWrites, f])) (by decide)
    (by cases a.preset <;> rfl)
  have a17 : s17.readReg64 (argReg 1) + 24#64 = addr (a.cache + 24) := by
    change s15.readReg64 (argReg 1) + 24#64 = _
    rw [cache15]
    exact (BitVec.ofNat_add _ _).symm
  let m18 := m17.write64 (addr (a.cache + 24)) (addr n)
  let s18 := (s17.setMem m18).advancePC
  obtain ⟨l18, p18, b18, t18⟩ := storeAt ha he hsize l17 p17 (argReg 9) 1 24 (24, n)
    a17 count15 (PubkeyCacheSize.u64At_lt _ _) (inFixed a n (by simp [fixedWrites])) (by decide)
    (by cases a.preset <;> rfl)
  have a18 : s18.readReg64 (argReg 1) + 32#64 = addr (a.cache + sigUsed) := by
    change s15.readReg64 (argReg 1) + 32#64 = _
    rw [cache15]
    exact (BitVec.ofNat_add _ _).symm
  let m19 := m18.write64 (addr (a.cache + sigUsed)) 0
  let s19 := (s18.setMem m19).advancePC
  obtain ⟨l19, p19, b19, t19⟩ := storeAt ha he hsize l18 p18 .xzr 1 32 (sigUsed, 0)
    a18 rfl (by decide) (inFixed a n (by simp [fixedWrites])) (by decide) (by cases a.preset <;> rfl)
  have bytes : m19.read8 = initialOutput m a := by
    have memory : e.state.mem.read8 = m := funext ha.2.memory
    change m19.read8 = storeWord (storeWord (storeWord (storeWord m (a.cache + 8) validatorStride)
      (a.cache + 16) f) (a.cache + 24) n) (a.cache + sigUsed) 0
    have hb19 : m19.read8 = storeWord m18.read8 (a.cache + sigUsed) 0 := b19
    have hb18 : m18.read8 = storeWord m17.read8 (a.cache + 24) n := b18
    have hb17 : m17.read8 = storeWord m16.read8 (a.cache + 16) f := b17
    have hb16 : m16.read8 = storeWord e.state.mem.read8 (a.cache + 8) validatorStride := b16
    rw [hb19, hb18, hb17, hb16, memory]
  exact ⟨⟨s19, m19, l19, p19, bytes, cache15, count15, stride15, fixed15,
    t15.append (t16.append (t17.append (t18.append t19)))⟩⟩

private theorem replayLastFields {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : Entry m a) {start : State}
    (z : Fixed e m a start 19 (initialOutput m a) (firstFields e a))
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent) :
    Nonempty (Fixed e m a z.state 26
      (applyWrites m a.cache (fixedWrites a.preset (u64At m a.validators) ++ entryWrites a.preset 0))
      (lastFields e a)) := by
  let n := u64At m a.validators
  let s19 := z.state
  let m19 := z.mem
  have l19 := z.localState
  have p19 := z.perm
  let s20 := put s19 12 0xfff0
  obtain ⟨l20, t20⟩ := makeConstant ha.1 l19 12 (by decide) 0xfff0 (by decide) (by cases a.preset <;> rfl)
  let s21 := put s20 12 (addr sigRoomBytes)
  obtain ⟨l21, t21⟩ := patchConstant ha.1 l20 12 (by decide) 0x01ff 16 0xfff0 (addr sigRoomBytes)
    (putRead (k := 12) (by decide) _) (by decide) (by decide) (by cases a.preset <;> rfl)
  have cache20 : s20.readReg64 (argReg 1) = addr a.cache :=
    (putOther (s := s19) (k := 12) (g := 1) (by decide) (by decide) (by decide) _).trans z.cache
  have cache21 : s21.readReg64 (argReg 1) = addr a.cache :=
    (putOther (s := s20) (k := 12) (g := 1) (by decide) (by decide) (by decide) _).trans cache20
  have a21 : s21.readReg64 (argReg 1) + 40#64 = addr (a.cache + sigRoom) := by
    rw [cache21]
    exact (BitVec.ofNat_add _ _).symm
  let m22 := m19.write64 (addr (a.cache + sigRoom)) (addr sigRoomBytes)
  let s22 := (s21.setMem m22).advancePC
  obtain ⟨l22, p22, b22, t22⟩ := storeAt ha he hsize l21 p19 (argReg 12) 1 40 (sigRoom, sigRoomBytes)
    a21 (putRead (k := 12) (by decide) _) (by decide) (inFixed a n (by simp [fixedWrites])) (by decide)
    (by cases a.preset <;> rfl)
  let s23 := put s22 12 32
  obtain ⟨l23, t23⟩ := makeConstant ha.1 l22 12 (by decide) 32 (by decide) (by cases a.preset <;> rfl)
  let s24 := put s23 12 (addr syncValid)
  obtain ⟨l24, t24⟩ := patchConstant ha.1 l23 12 (by decide) 0x0200 16 32 (addr syncValid)
    (putRead (k := 12) (by decide) _) (by decide) (by decide) (by cases a.preset <;> rfl)
  have cache23 : s23.readReg64 (argReg 1) = addr a.cache :=
    (putOther (s := s22) (k := 12) (g := 1) (by decide) (by decide) (by decide) _).trans cache21
  have cache24 : s24.readReg64 (argReg 1) = addr a.cache :=
    (putOther (s := s23) (k := 12) (g := 1) (by decide) (by decide) (by decide) _).trans cache23
  let s25 := put s24 12 (addr (a.cache + syncValid))
  have h25 : s24.readReg64 (argReg 1) + s24.readReg64 (argReg 12) = addr (a.cache + syncValid) := by
    have v : s24.readReg64 (argReg 12) = addr syncValid := putRead (k := 12) (by decide) _
    rw [cache24, v]
    exact (BitVec.ofNat_add _ _).symm
  obtain ⟨l25, t25⟩ := addReg ha.1 (s := s24) l24 12 1 12 (by decide) (addr (a.cache + syncValid)) h25
    (by decide) (by cases a.preset <;> rfl)
  let m26 := m22.write64 (addr (a.cache + syncValid)) 0
  let s26 := (s25.setMem m26).advancePC
  obtain ⟨l26, p26, b26, t26⟩ := storeAt ha he hsize (s := s25) l25 p22 .xzr 12 0 (syncValid, 0)
    (by exact (BitVec.add_zero _).trans (putRead (k := 12) (by decide) _))
    rfl (by decide) (inFixed a n (by simp [fixedWrites])) (by decide) (by cases a.preset <;> rfl)
  have preserves (g : Nat) (hg : g < 31) (hne : g ≠ 12) :
      s26.readReg64 (argReg g) = s19.readReg64 (argReg g) := by
    have keepStore (s : State) (mem : Arm64.Memory) :
        ((s.setMem mem).advancePC).readReg64 (argReg g) = s.readReg64 (argReg g) := rfl
    calc
      _ = s25.readReg64 (argReg g) := keepStore s25 m26
      _ = s24.readReg64 (argReg g) := putOther (s := s24) (k := 12) (by decide) hg hne _
      _ = s23.readReg64 (argReg g) := putOther (s := s23) (k := 12) (by decide) hg hne _
      _ = s22.readReg64 (argReg g) := putOther (s := s22) (k := 12) (by decide) hg hne _
      _ = s21.readReg64 (argReg g) := keepStore s21 m22
      _ = s20.readReg64 (argReg g) := putOther (s := s20) (k := 12) (by decide) hg hne _
      _ = s19.readReg64 (argReg g) := putOther (s := s19) (k := 12) (by decide) hg hne _
  have writes : m26.read8 = applyWrites m a.cache (fixedWrites a.preset n ++ entryWrites a.preset 0) := by
    change m26.read8 = storeWord (storeWord (initialOutput m a) (a.cache + sigRoom) sigRoomBytes)
      (a.cache + syncValid) 0
    have hb26 : m26.read8 = storeWord m22.read8 (a.cache + syncValid) 0 := b26
    have hb22 : m22.read8 = storeWord z.mem.read8 (a.cache + sigRoom) sigRoomBytes := b22
    rw [hb26, hb22, z.bytes]
  exact ⟨⟨s26, m26, l26, p26, writes,
    (preserves 1 (by decide) (by decide)).trans z.cache,
    (preserves 9 (by decide) (by decide)).trans z.count,
    (preserves 10 (by decide) (by decide)).trans z.stride,
    (preserves 11 (by decide) (by decide)).trans z.fixed,
    t20.append (t21.append (t22.append (t23.append (t24.append (t25.append t26)))))⟩⟩

theorem replaySetup {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : Entry m a) (p : Prefix e m a) (q : Extent e m a p)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent) :
    Nonempty (Setup e m a q.state) := by
  obtain ⟨first⟩ := replayFirstFields ha he p q hsize
  obtain ⟨last⟩ := replayLastFields ha he first hsize
  let s26 := last.state
  have l26 := last.localState
  let n := u64At m a.validators
  let f := fixedBytes a.preset
  have hfixed : 152 ≤ f := by
    have h (p : Preset) : 152 ≤ fixedBytes p := by cases p <;> decide
    exact h a.preset
  let shift := addr (f - 152)
  let s27 := put s26 12 shift
  obtain ⟨l27, t27⟩ := subtractImm ha.1 l26 12 11 (by decide) 152 shift
    (by
      rw [last.fixed]
      change addr f - addr 152 = addr (f - 152)
      have eq : addr f = addr (f - 152) + addr 152 := by
        rw [← BitVec.ofNat_add, Nat.sub_add_cancel hfixed]
      rw [eq, BitVec.add_sub_cancel])
    (by decide) (by cases a.preset <;> rfl)
  have cache27 : s27.readReg64 (argReg 1) = addr a.cache :=
    (putOther (s := s26) (k := 12) (g := 1) (by decide) (by decide) (by decide) _).trans
      last.cache
  let s28 := put s27 12 (addr (cursor a 0))
  obtain ⟨l28, t28⟩ := addReg ha.1 l27 12 1 12 (by decide) (addr (cursor a 0))
    (by rw [cache27, putRead (k := 12) (by decide) _]; exact (BitVec.ofNat_add _ _).symm)
    (by decide) (by cases a.preset <;> rfl)
  have unchanged28 (g : Nat) (hg : g < 31) (hne : g ≠ 12) :
      s28.readReg64 (argReg g) = s26.readReg64 (argReg g) := by
    unfold s28 s27
    rw [putOther (k := 12) (g := g) (by decide) hg hne, putOther (k := 12) (g := g) (by decide) hg hne]
  have n28 : s28.readReg64 (argReg 9) = addr n := (unchanged28 9 (by decide) (by decide)).trans last.count
  have hzero : addr n = 0 ↔ n = 0 := by
    constructor
    · intro h
      have hh := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (PubkeyCacheSize.u64At_lt _ _)] at hh
    · intro h; rw [h]; rfl
  let t := if n = 0 then s28.setPC (e.base + addr 132) else s28.advancePC
  have hstep : run (.cbz .W64 false (argReg 9) 20) s28 = t := by
    simp only [execInstWithSvc, State.readReg, n28]
    by_cases hz : n = 0
    · have h : addr n = 0#64 := hzero.2 hz
      have pc28 : s28.pc = e.base + addr (4 * 28) := l28.pc
      simp [h, t, hz]
      change s28.setPC (s28.pc + 20#64) = s28.setPC (e.base + addr 132)
      rw [pc28, BitVec.add_assoc]
      rfl
    · have h : addr n ≠ 0#64 := fun h => hz (hzero.1 h)
      simp [h, t, hz, State.readReg]
  have t29 := takeStep ha.1 l28 (by decide) (ins := .cbz .W64 false (argReg 9) 20)
    (by cases a.preset <;> rfl) rfl rfl hstep (acc := []) rfl rfl
  have hpc : t.pc = e.base + (if n = 0 then 132 else 116) := by
    unfold t
    split
    · rfl
    · exact addPC l28.pc
  have readT (g : Nat) : t.readReg64 (argReg g) = s28.readReg64 (argReg g) := by
    unfold t
    split <;> rfl
  have tmem : t.mem = last.mem := by
    unfold t
    split <;> exact l28.mem
  refine ⟨⟨t, ⟨tmem.symm ▸ l28.loaded, ?_, hpc, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · unfold t
    split <;> exact ⟨l28.frame.running, l28.frame.sp, l28.frame.saved, l28.frame.floating⟩
  · rw [readT]
    exact (unchanged28 10 (by decide) (by decide)).trans last.stride
  · rw [readT]
    exact putRead (k := 12) (by decide) _
  · rw [readT]
    exact n28
  · rw [tmem]; exact last.bytes
  · rw [tmem]; exact last.perm
  · exact (first.steps.append last.steps).append (t27.append (t28.append t29))

end Lantern.Proofs.ARM64.lantern_pubkey_cache_init
