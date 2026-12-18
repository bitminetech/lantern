import LanternProofs.X86_64.ProduceSlashed.Program
namespace Lantern.X86_64.ProduceSlashed

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceSlashed Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put)

theorem addrSlot (e : Env) (n j : Nat) (hb : e.bound = 104) (hn : n ≤ 96) (hj : j < 8) :
    stack e (slot e n + addr j) := by
  unfold stack stackLow slot
  rw [hb]
  change (sp e - addr n + addr j - (sp e + 8 - 104)).toNat < 104
  have hn' : (addr n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hj' : (addr j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  bv_omega

theorem pcStart {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    e.cpu.rip = e.base := by simpa [h.1.offset] using h.2.pc

theorem loadBytes {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    bytesLoaded imageBytes e.base e.cpu.mem := by
  rw [← h.1.loaded]; exact h.2.loaded

theorem stackAway {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (n : Nat) (hn : n ≤ 88) (q : Val) (hq : ¬stack e q) :
    ∀ j < 8, q ≠ slot e n + addr j := by
  intro j hj h
  exact hq (h ▸ addrSlot e n j ha.1.bound (by omega) hj)

theorem preserveLoaded {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {mem mem' : Mem} (same : ∀ q, code e q → mem'.read q = mem.read q)
    (load : bytesLoaded imageBytes e.base mem) :
    bytesLoaded imageBytes e.base mem' := by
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
    (load : bytesLoaded imageBytes e.base mem) :
    bytesLoaded imageBytes e.base (mem.writeSize .q (slot e n) v) := by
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
    (e.cpu.regs.get .rsp+8-s.regs.get .rsp).toNat ≤ 104 := by
  rw [hs]
  change (sp e + 8 - slot e n).toNat ≤ 104
  rw [stackHeight e n hn]; omega

theorem frameRead (ha : admitted e m a) {q : Val} (h : Readable a q) :
    (frameMemory e).read q = m q :=
  (frameStoreOutside ha q (fun hs => (ha.2.stackApart q hs).2.1 h)).trans (ha.2.memory q)

def linkSlot (e : Env) (q : Val) := ∃ j < 8, q = slot e 96 + addr j

theorem linkStack (ha : admitted e m a) {q} (h : linkSlot e q) : stack e q := by
  obtain ⟨j,hj,rfl⟩ := h
  exact addrSlot e 96 j ha.1.bound (by decide) hj

structure Frame (e : Env) (a : Args) (mem : Mem) : Prop where
  outside : ∀ q, ¬Within a.out 8 q → ¬linkSlot e q → mem.read q = (frameMemory e).read q

theorem Frame.input {mem} (ha : admitted e m a) (he : Entry m a) (fr : Frame e a mem) :
    Input a m mem.read := by
  refine ⟨fun q h => ?_⟩
  exact (fr.outside q (he.outside h) (fun l => (ha.2.stackApart q (linkStack ha l)).2.1 h)).trans
    (frameRead ha h)

theorem Frame.word {mem} {p} (ha : admitted e m a) (he : Entry m a) (fr : Frame e a mem)
    (span : Span a p 8) : mem.readSize .q (addr p) = addr (u64At m p) :=
  Lantern.Proofs.X86_64.BalanceChurn.readSize_q_of_agree mem m p span.fits
    (fun _ hj => (fr.input ha he).read _ (span.byte hj))

theorem Frame.original {mem} (ha : admitted e m a) (fr : Frame e a mem) {q}
    (hw : ¬Within a.out 8 q) (hs : ¬stack e q) : mem.read q = e.cpu.mem.read q :=
  (fr.outside q hw (fun l => hs (linkStack ha l))).trans (frameStoreOutside ha q hs)

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  pc : s.rip = e.base + addr off
  sp : s.regs.get .rsp = slot e 88
  live : s.ms = none
  memory : s.mem = mem
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df

theorem loaded {mem : Mem} (ha : admitted e m a) (h : At e s i mem)
    (fr : Frame e a mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory]
  apply preserveLoaded ha (load := loadBytes ha)
  exact fun q hq => fr.original ha (fun hw => ha.2.dataApart q hw hq)
    (fun hs => (ha.2.stackApart q hs).1 hq)

theorem untouched (e : Env) (a : Args) : Frame e a (frameMemory e) :=
  ⟨fun _ _ _ => rfl⟩

theorem accessPush (i : Nat) (r : GPR) (s : Cpu) :
    accessOf (push r i) s = [⟨true, s.regs.get .rsp - 8, 8⟩] := rfl

structure SaveCursor (e : Env) (s : Cpu) (off depth : Nat) (memory : Mem) : Prop where
  pc : s.rip = e.base + addr off
  sp : s.regs.get .rsp = slot e depth
  live : s.ms = none
  regs : ∀ g : GPR, g ≠ .rsp → s.regs.get g = e.cpu.regs.get g
  mem : s.mem = memory
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df
  placed : bytesLoaded imageBytes e.base s.mem

theorem saveOne {e : Env} {m : Memory} {a : Args} {s : Cpu} {off depth : Nat}
    {memory : Mem} (ha : admitted e m a) (h : SaveCursor e s off depth memory)
    (reg : GPR) (len : Nat) (bound : depth + 8 ≤ 88) (hr : reg ≠ .rsp)
    (inst : instrAt off = some (push reg len)) (fits : off + len ≤ 129) :
    ∃ t, SaveCursor e t (off + len) (depth + 8)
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
    (ha : admitted e m a) (h : SaveCursor e s 10 48 (frameMemory e)) :
    ∃ t, SaveCursor e t 14 88 (frameMemory e) ∧ Fragment e m a s t 10 subSp [] := by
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

end Lantern.X86_64.ProduceSlashed
