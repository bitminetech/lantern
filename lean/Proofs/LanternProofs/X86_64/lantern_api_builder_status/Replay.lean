import LanternProofs.X86_64.lantern_api_builder_status.Execution

namespace Lantern.Proofs.X86_64.lantern_api_builder_status

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

private theorem fetch {e : Env} (hm : Match e) {s : Cpu}
    (loaded : bytesLoaded image e.base s.mem) {off : Nat} {i : Instr}
    (pc : s.rip = e.base + addr off) (instruction : instrAt off = some i)
    (fits : off + i.len ≤ image.size) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ loaded pc instruction fits (by
    change off + i.len ≤ 42 at fits
    omega)

private structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ event ∈ observe e.cpu (tr.map Prod.snd), event.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem advance {e : Env} {s t : Cpu} {tr : List (Val × Instr)}
    {acs ac : List DataAccess} {off : Nat} {i : Instr}
    (hm : Match e) (past : Prefix e s tr acs)
    (loaded : bytesLoaded image e.base s.mem) (pc : s.rip = e.base + addr off)
    (instruction : instrAt off = some i) (fits : off + i.len ≤ image.size)
    (live : Live s) (stepped : step i s = t) (access : accessOf i s = ac)
    (sp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    Prefix e t (tr ++ [(e.base + addr off, i)]) (acs ++ ac) := by
  have single : Run e.fetch s [(e.base + addr off, i)] t := by
    rw [← pc, ← stepped]
    exact .step live (fetch hm loaded pc instruction fits) (.nil _)
  have observed : observe e.cpu ((tr ++ [(e.base + addr off, i)]).map Prod.snd) =
      observe e.cpu (tr.map Prod.snd) ++ [(s, i)] := by
    rw [List.map_append, observe_append, run_foldl_eq past.walked]
    rfl
  refine ⟨past.walked.append single, ?_, ?_⟩
  · rw [observed]
    simpa [accessList, List.flatMap_append, access] using past.accesses
  · intro event h
    rw [observed, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact past.stack _ h
    · exact sp

theorem returnSlotStack {e : Env} (h : Match e) {j : Nat} (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change (e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - 8)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

private theorem readN_congr (m m' : Mem) (p : Val) (n : Nat)
    (h : ∀ j < n, m.read (p + addr j) = m'.read (p + addr j)) :
    m.readN p n = m'.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.readN]
    have hp : m.read p = m'.read p := by simpa using h 0 (by omega)
    rw [hp, ih (p + 1)]
    intro j hj
    rw [BitVec.add_assoc, ← show addr 1 = (1 : Val) by rfl, ← BitVec.ofNat_add]
    exact h (1 + j) (by omega)

private theorem storeLoaded {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (h : bytesLoaded image e.base e.cpu.mem) (v : Val) :
    bytesLoaded image e.base (e.cpu.mem.writeSize .q (addr a.out) v) := by
  refine ⟨h.1, fun k => ⟨(h.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged _ _ _ he.outFits]
  · exact (h.2 k).2
  · intro bad
    apply ha.2.dataApart _ bad
    unfold code
    rw [ha.1.text]
    have hi := k.isLt
    simp only [BitVec.add_comm e.base, BitVec.add_sub_cancel]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change k.val < 42 at hi; omega)]
    exact hi

def returnAddress (e : Env) : Val := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)

private theorem storeKeepsReturn {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (v : Val) :
    (e.cpu.mem.writeSize .q (addr a.out) v).readSize .q (e.cpu.regs.get .rsp) = returnAddress e := by
  apply readN_congr
  intro k hk
  apply writeSize_q_unchanged _ _ _ he.outFits
  exact (ha.2.stackApart _ (returnSlotStack ha.1 hk)).2.2

private theorem outputWord (m : Memory) (a : Args) :
    (if addr (u64At m (a.builder + withdrawableOffset)) ≠ 18446744073709551615#64 then 2
       else if u64At m (a.builder + depositOffset) < u64At m a.epoch then 1 else 0) = addr (output m a) := by
  have hw : addr (u64At m (a.builder + withdrawableOffset)) = 18446744073709551615#64 ↔
      u64At m (a.builder + withdrawableOffset) = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (SaturatingSub.u64At_lt m _)]
    rfl
  rw [output_eq_words]
  by_cases ht : u64At m (a.builder + withdrawableOffset) = 2 ^ 64 - 1 <;>
    by_cases hd : u64At m (a.builder + depositOffset) < u64At m a.epoch <;>
    simp [hw, ht, hd]

structure Completed (e : Env) (m : Memory) (a : Args) where
  beforeReturn : Cpu
  final : Cpu
  walked : Run e.fetch e.cpu (path e) final
  rawAccesses : accessList (observe e.cpu ((path e).map Prod.snd)) =
    reads a ++ writes a ++ [returnRead e]
  stackAtStep : ∀ obs ∈ observe e.cpu ((path e).map Prod.snd),
    obs.1.regs.get .rsp = e.cpu.regs.get .rsp
  stackBeforeReturn : beforeReturn.regs.get .rsp = e.cpu.regs.get .rsp
  returnSlot : beforeReturn.mem.readSize .q (beforeReturn.regs.get .rsp) = returnAddress e
  after : final.mem = e.cpu.mem.writeSize .q (addr a.out) (addr (output m a))
  status : final.regs.get .rax = 0
  abi : machine.returned e final

private structure Phase3 (e : Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  previous : Prefix e s [(e.base + addr 0, withdraw), (e.base + addr 4, deposit), (e.base + addr 8, finalized)] (reads a)
  pc : s.rip = e.base + addr 11
  mem : s.mem = e.cpu.mem
  sp : s.regs.get .rsp = e.cpu.regs.get .rsp
  live : Live s
  float : floatingState s = floatingState e.cpu
  saved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g
  df : s.flags.df = false
  builder : s.regs.get .rdi = e.cpu.regs.get .rdi
  epoch : s.regs.get .rsi = e.cpu.regs.get .rsi
  out : s.regs.get .rdx = e.cpu.regs.get .rdx
  rcx : s.regs.get .rcx = addr (u64At m (a.builder + withdrawableOffset))
  r8 : s.regs.get .r8 = addr (u64At m (a.builder + depositOffset))
  r9 : s.regs.get .r9 = addr (u64At m a.epoch)

private structure Phase9 (e : Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  previous : Prefix e s [(e.base + addr 0, withdraw), (e.base + addr 4, deposit), (e.base + addr 8, finalized), (e.base + addr 11, clear), (e.base + addr 16, compareEpoch), (e.base + addr 19, markActive), (e.base + addr 22, loadExited), (e.base + addr 28, compareExit), (e.base + addr 32, chooseStatus)] (reads a)
  pc : s.rip = e.base + addr 36
  mem : s.mem = e.cpu.mem
  sp : s.regs.get .rsp = e.cpu.regs.get .rsp
  live : Live s
  float : floatingState s = floatingState e.cpu
  saved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g
  df : s.flags.df = false
  builder : s.regs.get .rdi = e.cpu.regs.get .rdi
  epoch : s.regs.get .rsi = e.cpu.regs.get .rsi
  out : s.regs.get .rdx = e.cpu.regs.get .rdx
  rax : s.regs.get .rax = addr (output m a)

private theorem loadPhase (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    ∃ s : Cpu, Phase3 e m a s := by
  have hbuilder : e.cpu.regs.get .rdi = addr a.builder := ha.2.argValues 0 (by simp [argsList])
  have hepoch : e.cpu.regs.get .rsi = addr a.epoch := ha.2.argValues 1 (by simp [argsList])
  have hout : e.cpu.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  have ready : bytesLoaded image e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have start : e.cpu.rip = e.base + addr 0 := ha.1.offset ▸ ha.2.pc
  let w := addr (u64At m (a.builder + withdrawableOffset))
  let d := addr (u64At m (a.builder + depositOffset))
  let f := addr (u64At m a.epoch)
  have hf1 : Fits (a.builder + withdrawableOffset) 8 := he.builderFits
  have hf2 : Fits (a.builder + depositOffset) 8 := by
    have h := he.builderFits
    unfold Fits builderBytes NodeBuilders.stride depositOffset at *
    omega
  have hw : e.cpu.mem.readSize .q (addr (a.builder + withdrawableOffset)) = w :=
    readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory hf1
  have hd : e.cpu.mem.readSize .q (addr (a.builder + depositOffset)) = d :=
    readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory hf2
  have hf : e.cpu.mem.readSize .q (addr a.epoch) = f :=
    readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.epochFits
  have wAddr : e.cpu.regs.get .rdi + 88 = addr (a.builder + withdrawableOffset) := by
    rw [hbuilder]; exact (BitVec.ofNat_add a.builder _).symm
  have dAddr : e.cpu.regs.get .rdi + 80 = addr (a.builder + depositOffset) := by
    rw [hbuilder]; exact (BitVec.ofNat_add a.builder _).symm
  let liveWord : Val :=
    if u64At m (a.builder + depositOffset) < u64At m a.epoch then 1 else 0
  let s0 := e.cpu
  have prefix0 : Prefix e s0 [] [] := ⟨.nil _, rfl, by simp [observe]⟩
  have pc0 : s0.rip = e.base + addr 0 := start
  have s0Mem : s0.mem = e.cpu.mem := rfl
  have s0Live : Live s0 := ha.2.live
  have s0Saved : ∀ g ∈ sysvCalleeSaved, s0.regs.get g = e.cpu.regs.get g := fun _ _ => rfl
  have s0Float : floatingState s0 = floatingState e.cpu := rfl
  have s0DF : s0.flags.df = false := ha.2.direction
  have changed := storeLoaded ha he ready (addr (output m a))
  have returnSlot := storeKeepsReturn ha he (addr (output m a))
  have s0Builder : s0.regs.get .rdi = e.cpu.regs.get .rdi := rfl
  have s0Epoch : s0.regs.get .rsi = e.cpu.regs.get .rsi := rfl
  have s0Out : s0.regs.get .rdx = e.cpu.regs.get .rdx := rfl
  have s0SP : s0.regs.get .rsp = e.cpu.regs.get .rsp := rfl

  let s1 := next (put s0 .rcx w) 4
  have step0 : step withdraw s0 = s1 := by
    rw [loadStep _ .rcx .rdi 88 4 s0Live, s0Mem, s0Builder, wAddr, hw]
    rfl
  have access0 : accessOf withdraw s0 = [readAccess (a.builder + withdrawableOffset)] := by
    simp only [accessOf, dataAccesses, withdraw, load, operandAccess, Ea.addr, Ea.offset, BitVec.add_zero, Option.getD_some,
      List.append_nil, List.nil_append, Bool.false_eq_true, ite_false,
      show (0 : Val) = 0#64 by rfl, BitVec.add_zero]
    rw [s0Builder, wAddr]
    rfl
  have loaded0 : bytesLoaded image e.base s0.mem := s0Mem.symm ▸ ready
  have prefix1 := advance ha.1 prefix0 loaded0 pc0
    (show instrAt 0 = some withdraw by rfl) (by decide) s0Live step0 access0 s0SP
  have pc1 : s1.rip = e.base + addr 4 := by
    change s0.rip + 4 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have s1Mem : s1.mem = e.cpu.mem := s0Mem
  have s1Live : Live s1 := s0Live
  have s1Builder : s1.regs.get .rdi = e.cpu.regs.get .rdi := by
    change (s0.regs.set .rcx _).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.rdi), s0Builder]
  have s1Epoch : s1.regs.get .rsi = e.cpu.regs.get .rsi := by
    change (s0.regs.set .rcx _).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.rsi), s0Epoch]
  have s1Out : s1.regs.get .rdx = e.cpu.regs.get .rdx := by
    change (s0.regs.set .rcx _).get .rdx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.rdx), s0Out]
  have s1SP : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (s0.regs.set .rcx _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.rsp), s0SP]
  have s1DF : s1.flags.df = false := s0DF
  have s1Float : floatingState s1 = floatingState e.cpu := s0Float
  have s1Saved : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change (s0.regs.set .rcx _).get _ = _;
       rw [Regs.get_set_ne _ .rcx _ _ (by decide)] <;> exact s0Saved _ (by simp [sysvCalleeSaved]))
  have s1Rcx : s1.regs.get .rcx = w := by rw [show (s1).regs.get .rcx = (s0.regs.set .rcx (w)).get .rcx from rfl, Regs.get_set_same]
  clear_value s1

  let s2 := next (put s1 .r8 d) 4
  have step1 : step deposit s1 = s2 := by
    rw [loadStep _ .r8 .rdi 80 4 s1Live, s1Mem, s1Builder, dAddr, hd]
    rfl
  have access1 : accessOf deposit s1 = [readAccess (a.builder + depositOffset)] := by
    simp only [accessOf, dataAccesses, deposit, load, operandAccess, Ea.addr, Ea.offset, BitVec.add_zero, Option.getD_some,
      List.append_nil, List.nil_append, Bool.false_eq_true, ite_false,
      show (0 : Val) = 0#64 by rfl, BitVec.add_zero]
    rw [s1Builder, dAddr]
    rfl
  have loaded1 : bytesLoaded image e.base s1.mem := s1Mem.symm ▸ ready
  have prefix2 := advance ha.1 prefix1 loaded1 pc1
    (show instrAt 4 = some deposit by rfl) (by decide) s1Live step1 access1 s1SP
  have pc2 : s2.rip = e.base + addr 8 := by
    change s1.rip + 4 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have s2Mem : s2.mem = e.cpu.mem := s1Mem
  have s2Live : Live s2 := s1Live
  have s2Builder : s2.regs.get .rdi = e.cpu.regs.get .rdi := by
    change (s1.regs.set .r8 _).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ GPR.rdi), s1Builder]
  have s2Epoch : s2.regs.get .rsi = e.cpu.regs.get .rsi := by
    change (s1.regs.set .r8 _).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ GPR.rsi), s1Epoch]
  have s2Out : s2.regs.get .rdx = e.cpu.regs.get .rdx := by
    change (s1.regs.set .r8 _).get .rdx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ GPR.rdx), s1Out]
  have s2SP : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (s1.regs.set .r8 _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ GPR.rsp), s1SP]
  have s2DF : s2.flags.df = false := s1DF
  have s2Float : floatingState s2 = floatingState e.cpu := s1Float
  have s2Saved : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change (s1.regs.set .r8 _).get _ = _;
       rw [Regs.get_set_ne _ .r8 _ _ (by decide)] <;> exact s1Saved _ (by simp [sysvCalleeSaved]))
  have s2R8 : s2.regs.get .r8 = d := by rw [show (s2).regs.get .r8 = (s1.regs.set .r8 (d)).get .r8 from rfl, Regs.get_set_same]
  have s2Rcx : s2.regs.get .rcx = w := by
    change (s1.regs.set .r8 _).get .rcx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ GPR.rcx), s1Rcx]
  clear_value s2

  let s3 := next (put s2 .r9 f) 3
  have step2 : step finalized s2 = s3 := by
    rw [loadStep _ .r9 .rsi 0 3 s2Live, s2Mem, s2Epoch, show (0 : Val) = 0#64 by rfl, BitVec.add_zero, hepoch, hf]
    rfl
  have access2 : accessOf finalized s2 = [readAccess a.epoch] := by
    simp only [accessOf, dataAccesses, finalized, load, operandAccess, Ea.addr, Ea.offset, BitVec.add_zero, Option.getD_some,
      List.append_nil, List.nil_append, Bool.false_eq_true, ite_false,
      show (0 : Val) = 0#64 by rfl, BitVec.add_zero]
    rw [s2Epoch, hepoch]
    rfl
  have loaded2 : bytesLoaded image e.base s2.mem := s2Mem.symm ▸ ready
  have prefix3 := advance ha.1 prefix2 loaded2 pc2
    (show instrAt 8 = some finalized by rfl) (by decide) s2Live step2 access2 s2SP
  have pc3 : s3.rip = e.base + addr 11 := by
    change s2.rip + 3 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have s3Mem : s3.mem = e.cpu.mem := s2Mem
  have s3Live : Live s3 := s2Live
  have s3Builder : s3.regs.get .rdi = e.cpu.regs.get .rdi := by
    change (s2.regs.set .r9 _).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r9 ≠ GPR.rdi), s2Builder]
  have s3Epoch : s3.regs.get .rsi = e.cpu.regs.get .rsi := by
    change (s2.regs.set .r9 _).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r9 ≠ GPR.rsi), s2Epoch]
  have s3Out : s3.regs.get .rdx = e.cpu.regs.get .rdx := by
    change (s2.regs.set .r9 _).get .rdx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r9 ≠ GPR.rdx), s2Out]
  have s3SP : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (s2.regs.set .r9 _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r9 ≠ GPR.rsp), s2SP]
  have s3DF : s3.flags.df = false := s2DF
  have s3Float : floatingState s3 = floatingState e.cpu := s2Float
  have s3Saved : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change (s2.regs.set .r9 _).get _ = _;
       rw [Regs.get_set_ne _ .r9 _ _ (by decide)] <;> exact s2Saved _ (by simp [sysvCalleeSaved]))
  have s3R9 : s3.regs.get .r9 = f := by rw [show (s3).regs.get .r9 = (s2.regs.set .r9 (f)).get .r9 from rfl, Regs.get_set_same]
  have s3R8 : s3.regs.get .r8 = d := by
    change (s2.regs.set .r9 _).get .r8 = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r9 ≠ GPR.r8), s2R8]
  have s3Rcx : s3.regs.get .rcx = w := by
    change (s2.regs.set .r9 _).get .rcx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r9 ≠ GPR.rcx), s2Rcx]
  exact ⟨s3, prefix3, pc3, s3Mem, s3SP, s3Live, s3Float, s3Saved, s3DF, s3Builder, s3Epoch, s3Out, s3Rcx, s3R8, s3R9⟩

private theorem classifyPhase (e : Env) (m : Memory) (a : Args) (_he : Entry m a) (ha : admitted e m a) (s3 : Cpu) (h3 : Phase3 e m a s3) :
    ∃ s : Cpu, Phase9 e m a s := by
  have ready : bytesLoaded image e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  let w := addr (u64At m (a.builder + withdrawableOffset))
  let d := addr (u64At m (a.builder + depositOffset))
  let f := addr (u64At m a.epoch)
  let liveWord : Val :=
    if u64At m (a.builder + depositOffset) < u64At m a.epoch then 1 else 0
  have prefix3 := h3.previous
  have pc3 := h3.pc
  have s3Mem := h3.mem
  have s3SP := h3.sp
  have s3Live := h3.live
  have s3Float := h3.float
  have s3Saved := h3.saved
  have s3Builder := h3.builder
  have s3Epoch := h3.epoch
  have s3Out := h3.out
  have s3DF := h3.df
  have s3Rcx := h3.rcx
  have s3R8 := h3.r8
  have s3R9 := h3.r9

  let s4 := next (put s3 .rax 0) 5
  have step3 : step clear s3 = s4 := by
    exact clearStep _ s3Live
  have access3 : accessOf clear s3 = [] := rfl
  have loaded3 : bytesLoaded image e.base s3.mem := s3Mem.symm ▸ ready
  have prefix4 := advance ha.1 prefix3 loaded3 pc3
    (show instrAt 11 = some clear by rfl) (by decide) s3Live step3 access3 s3SP
  have pc4 : s4.rip = e.base + addr 16 := by
    change s3.rip + 5 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have s4Mem : s4.mem = e.cpu.mem := s3Mem
  have s4Live : Live s4 := s3Live
  have s4Builder : s4.regs.get .rdi = e.cpu.regs.get .rdi := by
    change (s3.regs.set .rax _).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdi), s3Builder]
  have s4Epoch : s4.regs.get .rsi = e.cpu.regs.get .rsi := by
    change (s3.regs.set .rax _).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsi), s3Epoch]
  have s4Out : s4.regs.get .rdx = e.cpu.regs.get .rdx := by
    change (s3.regs.set .rax _).get .rdx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdx), s3Out]
  have s4SP : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (s3.regs.set .rax _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp), s3SP]
  have s4DF : s4.flags.df = false := s3DF
  have s4Float : floatingState s4 = floatingState e.cpu := s3Float
  have s4Saved : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change (s3.regs.set .rax _).get _ = _;
       rw [Regs.get_set_ne _ .rax _ _ (by decide)] <;> exact s3Saved _ (by simp [sysvCalleeSaved]))
  have s4Rax : s4.regs.get .rax = 0 := by rw [show (s4).regs.get .rax = (s3.regs.set .rax (0)).get .rax from rfl, Regs.get_set_same]
  have s4R9 : s4.regs.get .r9 = f := by
    change (s3.regs.set .rax _).get .r9 = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.r9), s3R9]
  have s4R8 : s4.regs.get .r8 = d := by
    change (s3.regs.set .rax _).get .r8 = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.r8), s3R8]
  have s4Rcx : s4.regs.get .rcx = w := by
    change (s3.regs.set .rax _).get .rcx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rcx), s3Rcx]
  clear_value s4

  let s5 := next { s4 with flags := Flags.sub .q d f s4.flags } 3
  have step4 : step compareEpoch s4 = s5 := by
    rw [compareEpochStep _ s4Live, s4R8, s4R9]
  have access4 : accessOf compareEpoch s4 = [] := rfl
  have loaded4 : bytesLoaded image e.base s4.mem := s4Mem.symm ▸ ready
  have prefix5 := advance ha.1 prefix4 loaded4 pc4
    (show instrAt 16 = some compareEpoch by rfl) (by decide) s4Live step4 access4 s4SP
  have pc5 : s5.rip = e.base + addr 19 := by
    change s4.rip + 3 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have s5Mem : s5.mem = e.cpu.mem := s4Mem
  have s5Live : Live s5 := s4Live
  have s5Builder : s5.regs.get .rdi = e.cpu.regs.get .rdi := s4Builder
  have s5Epoch : s5.regs.get .rsi = e.cpu.regs.get .rsi := s4Epoch
  have s5Out : s5.regs.get .rdx = e.cpu.regs.get .rdx := s4Out
  have s5SP : s5.regs.get .rsp = e.cpu.regs.get .rsp := s4SP
  have s5DF : s5.flags.df = false := s4DF
  have s5Float : floatingState s5 = floatingState e.cpu := s4Float
  have s5Saved : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact s4Saved _ (by simp [sysvCalleeSaved])
  have s5Rax : s5.regs.get .rax = 0 := s4Rax
  have s5Rcx : s5.regs.get .rcx = w := s4Rcx
  have s5Carry : Cc.b.eval s5.flags =
      decide (u64At m (a.builder + depositOffset) < u64At m a.epoch) := by
    change Cc.b.eval (Flags.sub .q d f s4.flags) = _
    rw [activeFlag]
    change decide (d.toNat < f.toNat) = _
    rw [show d.toNat = u64At m (a.builder + depositOffset) from
          Nat.mod_eq_of_lt (SaturatingSub.u64At_lt m _),
        show f.toNat = u64At m a.epoch from Nat.mod_eq_of_lt (SaturatingSub.u64At_lt m _)]
  clear_value s5

  let s6 := next (put s5 .rax liveWord) 3
  have step5 : step markActive s5 = s6 := by
    rw [markStep _ s5Live s5Rax, s5Carry]
    simp only [decide_eq_true_eq, liveWord]
    rfl
  have access5 : accessOf markActive s5 = [] := rfl
  have loaded5 : bytesLoaded image e.base s5.mem := s5Mem.symm ▸ ready
  have prefix6 := advance ha.1 prefix5 loaded5 pc5
    (show instrAt 19 = some markActive by rfl) (by decide) s5Live step5 access5 s5SP
  have pc6 : s6.rip = e.base + addr 22 := by
    change s5.rip + 3 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have s6Mem : s6.mem = e.cpu.mem := s5Mem
  have s6Live : Live s6 := s5Live
  have s6Builder : s6.regs.get .rdi = e.cpu.regs.get .rdi := by
    change (s5.regs.set .rax _).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdi), s5Builder]
  have s6Epoch : s6.regs.get .rsi = e.cpu.regs.get .rsi := by
    change (s5.regs.set .rax _).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsi), s5Epoch]
  have s6Out : s6.regs.get .rdx = e.cpu.regs.get .rdx := by
    change (s5.regs.set .rax _).get .rdx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdx), s5Out]
  have s6SP : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (s5.regs.set .rax _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp), s5SP]
  have s6DF : s6.flags.df = false := s5DF
  have s6Float : floatingState s6 = floatingState e.cpu := s5Float
  have s6Saved : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change (s5.regs.set .rax _).get _ = _;
       rw [Regs.get_set_ne _ .rax _ _ (by decide)] <;> exact s5Saved _ (by simp [sysvCalleeSaved]))
  have s6Rax : s6.regs.get .rax = liveWord := by rw [show (s6).regs.get .rax = (s5.regs.set .rax (liveWord)).get .rax from rfl, Regs.get_set_same]
  have s6Rcx : s6.regs.get .rcx = w := by
    change (s5.regs.set .rax _).get .rcx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rcx), s5Rcx]
  clear_value s6

  let s7 := next (put s6 .r8 2) 6
  have step6 : step loadExited s6 = s7 := by
    exact exitedStep _ s6Live
  have access6 : accessOf loadExited s6 = [] := rfl
  have loaded6 : bytesLoaded image e.base s6.mem := s6Mem.symm ▸ ready
  have prefix7 := advance ha.1 prefix6 loaded6 pc6
    (show instrAt 22 = some loadExited by rfl) (by decide) s6Live step6 access6 s6SP
  have pc7 : s7.rip = e.base + addr 28 := by
    change s6.rip + 6 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have s7Mem : s7.mem = e.cpu.mem := s6Mem
  have s7Live : Live s7 := s6Live
  have s7Builder : s7.regs.get .rdi = e.cpu.regs.get .rdi := by
    change (s6.regs.set .r8 _).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ GPR.rdi), s6Builder]
  have s7Epoch : s7.regs.get .rsi = e.cpu.regs.get .rsi := by
    change (s6.regs.set .r8 _).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ GPR.rsi), s6Epoch]
  have s7Out : s7.regs.get .rdx = e.cpu.regs.get .rdx := by
    change (s6.regs.set .r8 _).get .rdx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ GPR.rdx), s6Out]
  have s7SP : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (s6.regs.set .r8 _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ GPR.rsp), s6SP]
  have s7DF : s7.flags.df = false := s6DF
  have s7Float : floatingState s7 = floatingState e.cpu := s6Float
  have s7Saved : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change (s6.regs.set .r8 _).get _ = _;
       rw [Regs.get_set_ne _ .r8 _ _ (by decide)] <;> exact s6Saved _ (by simp [sysvCalleeSaved]))
  have s7R8 : s7.regs.get .r8 = 2 := by rw [show (s7).regs.get .r8 = (s6.regs.set .r8 (2)).get .r8 from rfl, Regs.get_set_same]
  have s7Rax : s7.regs.get .rax = liveWord := by
    change (s6.regs.set .r8 _).get .rax = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ GPR.rax), s6Rax]
  have s7Rcx : s7.regs.get .rcx = w := by
    change (s6.regs.set .r8 _).get .rcx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ GPR.rcx), s6Rcx]
  clear_value s7

  let s8 := next { s7 with flags := Flags.sub .q w (-1) s7.flags } 4
  have step7 : step compareExit s7 = s8 := by
    rw [compareExitStep _ s7Live, s7Rcx]
  have access7 : accessOf compareExit s7 = [] := rfl
  have loaded7 : bytesLoaded image e.base s7.mem := s7Mem.symm ▸ ready
  have prefix8 := advance ha.1 prefix7 loaded7 pc7
    (show instrAt 28 = some compareExit by rfl) (by decide) s7Live step7 access7 s7SP
  have pc8 : s8.rip = e.base + addr 32 := by
    change s7.rip + 4 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have s8Mem : s8.mem = e.cpu.mem := s7Mem
  have s8Live : Live s8 := s7Live
  have s8Builder : s8.regs.get .rdi = e.cpu.regs.get .rdi := s7Builder
  have s8Epoch : s8.regs.get .rsi = e.cpu.regs.get .rsi := s7Epoch
  have s8Out : s8.regs.get .rdx = e.cpu.regs.get .rdx := s7Out
  have s8SP : s8.regs.get .rsp = e.cpu.regs.get .rsp := s7SP
  have s8DF : s8.flags.df = false := s7DF
  have s8Float : floatingState s8 = floatingState e.cpu := s7Float
  have s8Saved : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact s7Saved _ (by simp [sysvCalleeSaved])
  have s8R8 : s8.regs.get .r8 = 2 := s7R8
  have s8Rax : s8.regs.get .rax = liveWord := s7Rax
  have s8Exit : Cc.ne.eval s8.flags = decide (w ≠ (-1 : Val)) := exitFlag _ _
  clear_value s8

  let s9 := next (put s8 .rax (addr (output m a))) 4
  have step8 : step chooseStatus s8 = s9 := by
    rw [chooseStep _ s8Live, s8R8, s8Rax, s8Exit]
    have h := outputWord m a
    change (if w ≠ 18446744073709551615#64 then 2 else liveWord) = addr (output m a) at h
    have converted : (if decide (w ≠ (-1 : Val)) then 2 else liveWord) = addr (output m a) := by
      simpa only [decide_eq_true_eq, show (-1 : Val) = 18446744073709551615#64 by decide] using h
    rw [converted]
  have access8 : accessOf chooseStatus s8 = [] := rfl
  have loaded8 : bytesLoaded image e.base s8.mem := s8Mem.symm ▸ ready
  have prefix9 := advance ha.1 prefix8 loaded8 pc8
    (show instrAt 32 = some chooseStatus by rfl) (by decide) s8Live step8 access8 s8SP
  have pc9 : s9.rip = e.base + addr 36 := by
    change s8.rip + 4 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have s9Mem : s9.mem = e.cpu.mem := s8Mem
  have s9Live : Live s9 := s8Live
  have s9Builder : s9.regs.get .rdi = e.cpu.regs.get .rdi := by
    change (s8.regs.set .rax _).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdi), s8Builder]
  have s9Epoch : s9.regs.get .rsi = e.cpu.regs.get .rsi := by
    change (s8.regs.set .rax _).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsi), s8Epoch]
  have s9Out : s9.regs.get .rdx = e.cpu.regs.get .rdx := by
    change (s8.regs.set .rax _).get .rdx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdx), s8Out]
  have s9SP : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (s8.regs.set .rax _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp), s8SP]
  have s9DF : s9.flags.df = false := s8DF
  have s9Float : floatingState s9 = floatingState e.cpu := s8Float
  have s9Saved : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change (s8.regs.set .rax _).get _ = _;
       rw [Regs.get_set_ne _ .rax _ _ (by decide)] <;> exact s8Saved _ (by simp [sysvCalleeSaved]))
  have s9Rax : s9.regs.get .rax = addr (output m a) := by rw [show (s9).regs.get .rax = (s8.regs.set .rax (addr (output m a))).get .rax from rfl, Regs.get_set_same]
  exact ⟨s9, prefix9, pc9, s9Mem, s9SP, s9Live, s9Float, s9Saved, s9DF, s9Builder, s9Epoch, s9Out, s9Rax⟩

theorem execute (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨s3, h3⟩ := loadPhase e m a he ha
  obtain ⟨s9, h9⟩ := classifyPhase e m a he ha s3 h3
  have ready : bytesLoaded image e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have changed := storeLoaded ha he ready (addr (output m a))
  have returnSlot := storeKeepsReturn ha he (addr (output m a))
  have hout : e.cpu.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  have prefix9 := h9.previous
  have pc9 := h9.pc
  have s9Mem := h9.mem
  have s9SP := h9.sp
  have s9Live := h9.live
  have s9Float := h9.float
  have s9Saved := h9.saved
  have s9Builder := h9.builder
  have s9Epoch := h9.epoch
  have s9Out := h9.out
  have s9DF := h9.df
  have s9Rax := h9.rax

  let s10 := next { s9 with mem := e.cpu.mem.writeSize .q (addr a.out) (addr (output m a)) } 3
  have step9 : step publish s9 = s10 := by
    rw [publishStep _ s9Live, s9Mem, s9Out, hout, s9Rax]
  have access9 : accessOf publish s9 = writes a := by
    simp only [accessOf, dataAccesses, publish, load, operandAccess, Ea.addr, Ea.offset, BitVec.add_zero, Option.getD_some,
      List.append_nil, List.nil_append, Bool.false_eq_true, ite_false,
      show (0 : Val) = 0#64 by rfl, BitVec.add_zero]
    rw [s9Out, hout]
    rfl
  have loaded9 : bytesLoaded image e.base s9.mem := s9Mem.symm ▸ ready
  have prefix10 := advance ha.1 prefix9 loaded9 pc9
    (show instrAt 36 = some publish by rfl) (by decide) s9Live step9 access9 s9SP
  have pc10 : s10.rip = e.base + addr 39 := by
    change s9.rip + 3 = _
    rw [pc9, BitVec.add_assoc]
    rfl
  have s10Mem : s10.mem = e.cpu.mem.writeSize .q (addr a.out) (addr (output m a)) := rfl
  have s10Live : Live s10 := s9Live
  have s10Builder : s10.regs.get .rdi = e.cpu.regs.get .rdi := s9Builder
  have s10Epoch : s10.regs.get .rsi = e.cpu.regs.get .rsi := s9Epoch
  have s10Out : s10.regs.get .rdx = e.cpu.regs.get .rdx := s9Out
  have s10SP : s10.regs.get .rsp = e.cpu.regs.get .rsp := s9SP
  have s10DF : s10.flags.df = false := s9DF
  have s10Float : floatingState s10 = floatingState e.cpu := s9Float
  have s10Saved : ∀ g ∈ sysvCalleeSaved, s10.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact s9Saved _ (by simp [sysvCalleeSaved])
  clear_value s10

  let s11 := ok s10
  have step10 : step success s10 = s11 := by
    exact successStep _ s10Live
  have access10 : accessOf success s10 = [] := rfl
  have loaded10 : bytesLoaded image e.base s10.mem := s10Mem.symm ▸ changed
  have prefix11 := advance ha.1 prefix10 loaded10 pc10
    (show instrAt 39 = some success by rfl) (by decide) s10Live step10 access10 s10SP
  have pc11 : s11.rip = e.base + addr 41 := by
    change s10.rip + 2 = _
    rw [pc10, BitVec.add_assoc]
    rfl
  have s11Mem : s11.mem = e.cpu.mem.writeSize .q (addr a.out) (addr (output m a)) := s10Mem
  have s11Live : Live s11 := s10Live
  have s11Builder : s11.regs.get .rdi = e.cpu.regs.get .rdi := by
    change (s10.regs.set .rax _).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdi), s10Builder]
  have s11Epoch : s11.regs.get .rsi = e.cpu.regs.get .rsi := by
    change (s10.regs.set .rax _).get .rsi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsi), s10Epoch]
  have s11Out : s11.regs.get .rdx = e.cpu.regs.get .rdx := by
    change (s10.regs.set .rax _).get .rdx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdx), s10Out]
  have s11SP : s11.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (s10.regs.set .rax _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp), s10SP]
  have s11DF : s11.flags.df = false := s10DF
  have s11Float : floatingState s11 = floatingState e.cpu := s10Float
  have s11Saved : ∀ g ∈ sysvCalleeSaved, s11.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change (s10.regs.set .rax _).get _ = _;
       rw [Regs.get_set_ne _ .rax _ _ (by decide)] <;> exact s10Saved _ (by simp [sysvCalleeSaved]))
  have s11Rax : s11.regs.get .rax = 0 := by change (s10.regs.set .rax 0).get .rax = 0; rw [Regs.get_set_same]
  clear_value s11

  let s12 := returned s11 (returnAddress e)
  have slot : s11.mem.readSize .q (s11.regs.get .rsp) = returnAddress e := by
    rw [s11Mem, s11SP]
    exact returnSlot
  have step11 : step returnInst s11 = s12 := returnStep _ s11Live _ slot ha.2.returnCanonical
  have access11 : accessOf returnInst s11 = [returnRead e] := by
    change [DataAccess.mk false (s11.regs.get .rsp) 8] = _
    rw [s11SP]
    rfl
  have loaded11 : bytesLoaded image e.base s11.mem := s11Mem.symm ▸ changed
  have prefix12 := advance ha.1 prefix11 loaded11 pc11
    (show instrAt 41 = some returnInst by rfl) (by decide) s11Live step11 access11 s11SP
  have done : Prefix e s12 (path e) (reads a ++ writes a ++ [returnRead e]) := prefix12
  refine ⟨⟨s11, s12, done.walked, done.accesses, done.stack, s11SP, slot, s11Mem, s11Rax, ?_⟩⟩
  refine ⟨⟨rfl, ?_, ?_, s11DF⟩, s11Float⟩
  · change (s11.regs.set .rsp (s11.regs.get .rsp + 8)).get .rsp = _
    rw [Regs.get_set_same, s11SP]
  · intro g hg
    have ne : g ≠ .rsp := by
      rintro rfl
      exact (by simp [sysvCalleeSaved] : GPR.rsp ∉ sysvCalleeSaved) hg
    change (s11.regs.set .rsp (s11.regs.get .rsp + 8)).get g = _
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm ne), s11Saved g hg]

end Lantern.Proofs.X86_64.lantern_api_builder_status
