import LanternProofs.X86_64.StoreJustifiedCheckpointState.Program
namespace Lantern.X86_64.StoreJustifiedCheckpointState

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StoreJustifiedCheckpointState Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put)

theorem pcStart {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    e.cpu.rip = e.base := by simpa [h.1.offset] using h.2.pc

theorem loadBytes {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := by
  rw [← h.1.loaded]; exact h.2.loaded

theorem stackAway {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (n : Nat) (hn : n ≤ 88) (q : Val) (hq : ¬stack e q) :
    ∀ j < 8, q ≠ slot e n + addr j := by
  intro j hj h
  exact hq (h ▸ addrSlot e n j ha.1.bound hn hj)

theorem preserveLoaded {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {mem mem' : Mem} (same : ∀ q, code e q → mem'.read q = mem.read q)
    (load : bytesLoaded (imageBytes a.preset) e.base mem) :
    bytesLoaded (imageBytes a.preset) e.base mem' := by
  refine ⟨load.1, fun k => ⟨(load.2 k).1, ?_⟩⟩
  rw [same _ ?_]
  · exact (load.2 k).2
  · unfold code
    rw [ha.1.size]
    have hk := k.isLt
    have hf := load.1
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk

theorem loadSaved {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (n : Nat) (hn : n ≤ 88) {mem : Mem} (v : Val)
    (load : bytesLoaded (imageBytes a.preset) e.base mem) :
    bytesLoaded (imageBytes a.preset) e.base (mem.writeSize .q (slot e n) v) := by
  apply preserveLoaded ha (load := load)
  intro q hq
  exact writeOutside mem _ _ _ (stackAway ha n hn q (fun hs => (ha.2.stackApart q hs).1 hq))

theorem frameStoreOutside {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (p : Val) (h : ¬stack e p) : (frameMemory e).read p = e.cpu.mem.read p := by
  unfold frameMemory savedWords
  simp only [List.foldl_cons, List.foldl_nil]
  rw [writeOutside _ _ _ _ (stackAway ha 48 (by decide) p h),
      writeOutside _ _ _ _ (stackAway ha 40 (by decide) p h),
      writeOutside _ _ _ _ (stackAway ha 32 (by decide) p h),
      writeOutside _ _ _ _ (stackAway ha 24 (by decide) p h),
      writeOutside _ _ _ _ (stackAway ha 16 (by decide) p h),
      writeOutside _ _ _ _ (stackAway ha 8 (by decide) p h)]


theorem heightAt {n : Nat} (hs : s.regs.get .rsp = slot e n) (hn : n ≤ 88) :
    (e.cpu.regs.get .rsp+8-s.regs.get .rsp).toNat ≤ 96 := by
  rw [hs]
  change (sp e + 8 - slot e n).toNat ≤ 96
  rw [stackHeight e n hn]; omega

theorem frameRead (ha : admitted e m a) {q : Val} (h : Readable a q) :
    (frameMemory e).read q = m q :=
  (frameStoreOutside ha q (fun hs => (ha.2.stackApart q hs).2.1 h)).trans (ha.2.memory q)

theorem transfer {d : Memory} (same : ∀ {q}, Readable a q → d q = m q)
    (he : Entry m a) : Entry d a := by
  have word {p : Nat} (g : Grant a false p 8) : u64At d p = u64At m p := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    exact same (g.ok _ (localByte g.fit hj))
  have low := he.bounds.2.2.2.2.2
  refine { he with
    storeSize := (word (he.storeRead (Nat.le_refl _) (by omega) he.storeAlign)).trans he.storeSize
    stateSize := (word (he.stateRead (Nat.le_refl _) (by omega) he.stateAlign)).trans he.stateSize
    entries := (word he.grantEntries).trans he.entries
    count := (word he.grantCount).trans he.count
    validators := (word he.grantValidators).trans he.validators
    length := (word he.grantLength).trans he.length
    slot := (word he.grantSlot).trans he.slot
    checkpoint := fun i hi => (word (he.grantSrc hi)).trans (he.checkpoint i hi)
    flags := fun i hi => (word (he.grantFlags hi)).trans (he.flags i hi)
    balance := fun i hi => (word (he.grantBalance hi)).trans (he.balance i hi)
    slashed := ?_
    activation := fun i hi => (word (he.grantActivation hi)).trans (he.activation i hi)
    exiting := fun i hi => (word (he.grantExiting hi)).trans (he.exiting i hi) }
  intro i hi
  have g := he.grantSlashed hi
  have hh := same (g.ok _ (localByte g.fit (j := 0) (by decide)))
  unfold byteAt
  rw [hh]
  exact he.slashed i hi

theorem entrySaved (ha : admitted e m a) (he : Entry m a) :
    Entry (frameMemory e).read a := transfer (frameRead ha) he

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  pc : s.rip = e.base + addr off
  sp : s.regs.get .rsp = slot e 88
  live : s.ms = none
  memory : s.mem = mem
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df

theorem loaded {mem : Mem} (ha : admitted e m a) (h : At e s i mem)
    (fr : Frame (frameMemory e).read a mem.read) :
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory]
  apply preserveLoaded ha (load := loadBytes ha)
  exact fun q hq => (fr.outside q (fun hw => ha.2.dataApart q hw hq)).trans
    (frameStoreOutside ha q (fun hs => (ha.2.stackApart q hs).1 hq))

theorem untouched (e : Env) (a : Args) : Frame (frameMemory e).read a (frameMemory e).read :=
  ⟨fun _ _ => rfl⟩

theorem accessPush (i : Nat) (r : GPR) (s : Cpu) :
    fnAccessOf (push r i) s = [⟨true, s.regs.get .rsp - 8, 8⟩] := rfl

structure SaveCursor (e : Env) (a : Args) (s : Cpu) (off depth : Nat) (memory : Mem) : Prop where
  pc : s.rip = e.base + addr off
  sp : s.regs.get .rsp = slot e depth
  live : s.ms = none
  regs : ∀ g : GPR, g ≠ .rsp → s.regs.get g = e.cpu.regs.get g
  mem : s.mem = memory
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df
  placed : bytesLoaded (imageBytes a.preset) e.base s.mem

theorem saveOne {e : Env} {m : Memory} {a : Args} {s : Cpu} {off depth : Nat}
    {memory : Mem} (ha : admitted e m a) (h : SaveCursor e a s off depth memory)
    (reg : GPR) (len : Nat) (bound : depth + 8 ≤ 88) (hr : reg ≠ .rsp)
    (inst : instrAt a.preset off = some (push reg len)) (fits : off + len ≤ 336) :
    ∃ t, SaveCursor e a t (off + len) (depth + 8)
      (memory.writeSize .q (slot e (depth + 8)) (e.cpu.regs.get reg)) ∧
      Fragment e m a s t off (push reg len) [⟨true, slot e (depth + 8), 8⟩] := by
  let t := pushState s (slot e (depth + 8)) (e.cpu.regs.get reg) len
  have sub : slot e depth - 8 = slot e (depth + 8) := by
    unfold slot
    unfold addr
    rw [BitVec.ofNat_add]
    bv_omega
  have next : X86.step (push reg len) s = t := by
    rw [pushStep _ _ _ h.live, h.sp, sub, h.regs _ hr]
  have mem : t.mem = s.mem.writeSize .q (slot e (depth + 8)) (e.cpu.regs.get reg) := rfl
  have pc : t.rip = e.base + addr (off + len) := by
    change s.rip + addr len = _
    simp only [h.pc, addr, BitVec.ofNat_add, BitVec.add_assoc]
  have regs (g : GPR) (hg : g ≠ .rsp) :
      t.regs.get g = e.cpu.regs.get g := (putRegOther _ _ _ _ _ hg).trans (h.regs g hg)
  refine ⟨t, ⟨pc, putRegSame _ _ _ _, h.live, regs, ?_, h.fp, h.df, ?_⟩, ?_⟩
  · rw [mem, h.mem]
  · rw [mem]
    exact loadSaved ha _ bound _ h.placed
  · refine prepend ha h.live h.pc h.placed inst fits next.symm rfl rfl rfl ?_ (heightAt h.sp (by omega))
    rw [accessPush, h.sp, sub]

theorem reserve {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (h : SaveCursor e a s 10 48 (frameMemory e)) :
    ∃ t, SaveCursor e a t 14 88 (frameMemory e) ∧ Fragment e m a s t 10 subSp [] := by
  let t := moveSp s false (slot e 48)
  have next : X86.step subSp s = t := by rw [subStep _ h.live, h.sp]
  have pc : t.rip = e.base + addr 14 := by
    change s.rip + addr 4 = _
    rw [h.pc, BitVec.add_assoc]
    rfl
  have sh : t.regs.get .rsp = slot e 88 := by
    change (setSp (s.setFlags _) (slot e 48 - 40) 4).regs.get .rsp = _
    rw [setSp, putRegSame]
    unfold slot
    bv_omega
  have regs (g : GPR) (hg : g ≠ .rsp) :
      t.regs.get g = e.cpu.regs.get g := (putRegOther _ _ _ _ _ hg).trans (h.regs g hg)
  refine ⟨t, ⟨pc, sh, h.live, regs, h.mem, h.fp, h.df, h.placed⟩, ?_⟩
  exact prepend ha h.live h.pc h.placed rfl (by decide) next.symm rfl rfl rfl rfl
    (heightAt h.sp (by decide))

end Lantern.X86_64.StoreJustifiedCheckpointState
