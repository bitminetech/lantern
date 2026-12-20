import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Launch

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


set_option maxHeartbeats 9000000
attribute [local irreducible] count seed answer total stride

structure Path (e : Setup) (s t : Cpu) (l : Log) : Prop where
  run : Run (fetch e) s l t
  close : ∀ tail, closes 0 tail = true → closes 0 (l++tail) = true

theorem Path.join {l k : Log} (x : Path e s t l) (y : Path e t b k) : Path e s b (l++k) :=
  ⟨x.run.append y.run,fun tail h => by rw [List.append_assoc];exact x.close _ (y.close _ h)⟩

theorem Segment.path {l : Log} {xs : List DataAccess} (seg : Segment e s t l xs) :
    Path e s t l := by
  refine ⟨seg.run,?_⟩
  have flat := seg.flat
  clear seg
  induction l with
  | nil => exact fun _ h => h
  | cons h tl ih =>
    rcases h with ⟨pc,op⟩
    intro tail h
    obtain ⟨nc,nr⟩ := flat _ List.mem_cons_self
    simp only [List.cons_append,closes,nr,nc,Bool.false_eq_true,↓reduceIte]
    exact ih (fun x hx => flat _ (List.mem_cons_of_mem _ hx)) _ h

theorem above (ha : Admitted e m a) (same : ∀ p, frame e ≤ p.toNat → t.mem.read p = s.mem.read p)
    (lo : frame e ≤ p) (hi : p+n ≤ frame e+336) : SameBytes s.mem.read t.mem.read p n := by
  intro j hj
  have ft := frameFit ha
  have nat : (addr (p+j)).toNat = p+j := Nat.mod_eq_of_lt (by unfold Fits at ft;omega)
  exact same _ (by rw [nat];omega)

theorem queryAbove (ha : Admitted e m a) (same : ∀ p, frame e ≤ p.toNat → t.mem.read p = s.mem.read p)
    (query : Query m s.mem.read a (area e+96)) : Query m t.mem.read a (area e+96) := by
  have keep : SameBytes s.mem.read t.mem.read (area e) 240 :=
    above ha same (by unfold area;omega) (by unfold area;omega)
  obtain ⟨digest,seedEq,bytes⟩ := query.digest
  refine ⟨(sameWord keep (by omega) (by omega)).trans query.valid,
    (sameWord keep (by omega) (by omega)).trans query.epoch,
    (sameWord keep (by omega) (by omega)).trans query.ways,
    ⟨digest,seedEq,?_⟩,fun j hj => (sameWord keep (by omega) (by omega)).trans (query.roots j hj),
    (sameWord keep (by omega) (by omega)).trans query.step⟩
  apply transportDigest bytes
  intro j hj
  exact sameWord keep (by omega) (by omega)


structure Preserved (e : Setup) (s f : Cpu) : Prop where
  sp : f.regs.get .rsp = addr (frame e)
  keep : ∀ g ∈ sysvCalleeSaved, f.regs.get g = s.regs.get g

abbrev seedPC (e : Setup) := seedSite e.pr
def seedLog (e : Setup) (tr : Log) := entry e (seedPC e) (relCall (deltas e.layout e.pr).seed) :: tr

structure SeedVisit (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (s : Cpu) (t : Cpu) (f : Cpu) (tr : Log) : Prop where
  before : Before (stack e.env) m t.mem.read
  receipt : SeedReceipt e a t f tr
  link : t.mem.readSize .q (t.regs.get .rsp) = origin e + addr (seedPC e+5)
  input : u32At t.mem.read (area e+32) = 1
  move : Run (fetch e) s [entry e (seedPC e) (relCall (deltas e.layout e.pr).seed)] t
  sp : s.regs.get .rsp = addr (frame e)
  depth : shallow e s

theorem runSeed (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (seedPC e) s) (sp : s.regs.get .rsp = addr (frame e))
    (before : Before (stack e.env) m s.mem.read)
    (a0 : s.regs.get .rdi = addr (a.state))
    (a1 : s.regs.get .rsi = addr (a.epoch))
    (a2 : s.regs.get .rdx = addr (area e+32))
    (a3 : s.regs.get .rcx = addr (area e))
    (domain : u32At s.mem.read (area e+32) = 1) :
    ∃ (t : Cpu) (f : Cpu) (tr : Log),
      Path e s f (seedLog e tr) ∧ Ready e (seedPC e+5) f ∧
      Before (stack e.env) m f.mem.read ∧ Saved e s f ∧ Preserved e s f ∧
      SeedVisit e m a s t f tr ∧
      (((f.regs.get .rax).toNat = 0 ∧ Digest m f.mem.read a (area e)) ∨
        ((f.regs.get .rax).toNat = Status.INVALID_OVERFLOW ∧ seed m a = .error (.arith .overflow))) := by
  have ld : Loaded e e.cpu.mem := ha.entry.loaded
  have canon : canonical e.layout.seed = true := by
    have can := bytesLoaded_canonical_at ld.seed.1 0 (by rw [lantern_get_seed.linkedBytes_size];decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at can
    exact can
  have hi : seedPC e+5 < length e.pr := by unfold seedPC;cases e.pr <;> decide
  obtain ⟨t,c,pc,back,orig,same,regs,call⟩ := launch ha h hi before sp
    (deltas e.layout e.pr).seed e.layout.seed (by cases e.pr <;> rfl) (seedTarget _ _ ha.targets) canon
  have inputs : Registers (seedEnv e.layout e.pr t e.authority).toEnv (GetSeed.argsList (seedArgs a (area e))) := by
    intro j hj
    change j < 4 at hj
    have values : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases values with rfl|rfl|rfl|rfl
    · exact (regs .rdi (by decide)).trans a0
    · exact (regs .rsi (by decide)).trans a1
    · exact (regs .rdx (by decide)).trans a2
    · exact (regs .rcx (by decide)).trans a3
  obtain ⟨f,tr,w,cl,ready,final,saved,ret,recorded,res⟩ := invokeSeed ha he orig c pc back hi inputs
    (by exact (sameRead (above (p := area e+32) (n := 4) ha same (by unfold area;omega)
      (by unfold area;omega))).trans domain)
  refine ⟨t,f,tr,?_,ready,final,?_,?_,⟨orig,recorded,back,(by exact (sameRead (above (p := area e+32) (n := 4) ha same (by unfold area;omega) (by unfold area;omega))).trans domain),call,sp,h.depth⟩,res⟩
  · refine ⟨call.append w,fun tail closed => ?_⟩
    rw [seedLog,List.cons_append]
    exact closesAppend cl closed
  · intro j hj
    have fit := frameFit ha
    have eq : (addr (frame e+280+j)).toNat = frame e+280+j :=
      Nat.mod_eq_of_lt (by unfold Fits at fit;omega)
    exact (saved j hj).trans (same _ (by rw [eq];omega))
  · refine ⟨?_,?_⟩
    · have lim := limits ha
      have eq : f.regs.get .rsp = t.regs.get .rsp + 8 := ret.2.1
      rw [eq,c.sp];exact (BitVec.ofNat_add ..).symm.trans (congrArg addr (Nat.sub_add_cancel (by unfold frame;omega)))
    · intro g hg
      exact (ret.2.2.1 _ hg).trans (regs _ (by intro h';subst g;contradiction))

abbrev keyPC (e : Setup) := keySite e.pr
def keyLog (e : Setup) (tr : Log) := entry e (keyPC e) (relCall (deltas e.layout e.pr).key) :: tr

structure KeyVisit (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (s : Cpu) (t : Cpu) (f : Cpu) (tr : Log) : Prop where
  before : Before (stack e.env) m t.mem.read
  receipt : KeyReceipt e m a t f tr
  link : t.mem.readSize .q (t.regs.get .rsp) = origin e + addr (keyPC e+5)
  input : Digest m t.mem.read a (area e)
  move : Run (fetch e) s [entry e (keyPC e) (relCall (deltas e.layout e.pr).key)] t
  sp : s.regs.get .rsp = addr (frame e)
  depth : shallow e s

theorem runKey (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (keyPC e) s) (sp : s.regs.get .rsp = addr (frame e))
    (before : Before (stack e.env) m s.mem.read)
    (a0 : s.regs.get .rdi = addr (a.state))
    (a1 : s.regs.get .rsi = addr (a.epoch))
    (a2 : s.regs.get .rdx = addr (area e))
    (d : Digest m s.mem.read a (area e)) :
    ∃ (t : Cpu) (f : Cpu) (tr : Log),
      Path e s f (keyLog e tr) ∧ Ready e (keyPC e+5) f ∧
      Before (stack e.env) m f.mem.read ∧ Saved e s f ∧ Preserved e s f ∧
      KeyVisit e m a s t f tr ∧
      ((f.regs.get .rax).toNat = 0 ∧ Key m f.mem.read a (area e)) := by
  have ld : Loaded e e.cpu.mem := ha.entry.loaded
  have canon : canonical e.layout.key = true := by
    have can := bytesLoaded_canonical_at ld.key 0 (by cases e.pr <;> decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at can
    exact can
  have hi : keyPC e+5 < length e.pr := by unfold keyPC;cases e.pr <;> decide
  obtain ⟨t,c,pc,back,orig,same,regs,call⟩ := launch ha h hi before sp
    (deltas e.layout e.pr).key e.layout.key (by cases e.pr <;> rfl) (keyTarget _ _ ha.targets) canon
  have inputs : Registers (keyEnv e.layout e.pr t e.authority) (CommitteeKey.argsList (keyArgs m a (area e))) := by
    intro j hj
    change j < 3 at hj
    have values : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases values with rfl|rfl|rfl
    · exact (regs .rdi (by decide)).trans a0
    · exact (regs .rsi (by decide)).trans a1
    · exact (regs .rdx (by decide)).trans a2
  obtain ⟨f,tr,w,cl,ready,final,saved,ret,recorded,res⟩ := invokeKey ha he orig c pc back hi inputs
    (d.keep (above ha same (by unfold area;omega) (by unfold area;omega)))
  refine ⟨t,f,tr,?_,ready,final,?_,?_,⟨orig,recorded,back,(d.keep (above ha same (by unfold area;omega) (by unfold area;omega))),call,sp,h.depth⟩,res⟩
  · refine ⟨call.append w,fun tail closed => ?_⟩
    rw [keyLog,List.cons_append]
    exact closesAppend cl closed
  · intro j hj
    have fit := frameFit ha
    have eq : (addr (frame e+280+j)).toNat = frame e+280+j :=
      Nat.mod_eq_of_lt (by unfold Fits at fit;omega)
    exact (saved j hj).trans (same _ (by rw [eq];omega))
  · refine ⟨?_,?_⟩
    · have lim := limits ha
      have eq : f.regs.get .rsp = t.regs.get .rsp + 8 := ret.2.1
      rw [eq,c.sp];exact (BitVec.ofNat_add ..).symm.trans (congrArg addr (Nat.sub_add_cancel (by unfold frame;omega)))
    · intro g hg
      exact (ret.2.2.1 _ hg).trans (regs _ (by intro h';subst g;contradiction))

abbrev findPC (e : Setup) := findSite e.pr
def findLog (e : Setup) (tr : Log) := entry e (findPC e) (relCall (deltas e.layout e.pr).find) :: tr

structure FindVisit (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (s : Cpu) (t : Cpu) (f : Cpu) (tr : Log) : Prop where
  before : Before (stack e.env) m t.mem.read
  receipt : FindReceipt e a t f tr
  link : t.mem.readSize .q (t.regs.get .rsp) = origin e + addr (findPC e+5)
  input : Query m t.mem.read a (area e+96)
  move : Run (fetch e) s [entry e (findPC e) (relCall (deltas e.layout e.pr).find)] t
  sp : s.regs.get .rsp = addr (frame e)
  depth : shallow e s

theorem runFind (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (findPC e) s) (sp : s.regs.get .rsp = addr (frame e))
    (before : Before (stack e.env) m s.mem.read)
    (a0 : s.regs.get .rdi = addr (a.cache+24))
    (a1 : s.regs.get .rsi = addr (area e+96))
    (a2 : s.regs.get .rdx = addr (area e+224))
    (present : a.cache ≠ 0) (query : Query m s.mem.read a (area e+96))
    (pointer : u64At s.mem.read (area e+232) = a.cache+24) :
    ∃ (t : Cpu) (f : Cpu) (tr : Log),
      Path e s f (findLog e tr) ∧ Ready e (findPC e+5) f ∧
      Before (stack e.env) m f.mem.read ∧ Saved e s f ∧ Preserved e s f ∧
      FindVisit e m a s t f tr ∧
      ((f.regs.get .rax).toNat = 0 ∧ Selection m f.mem.read a (area e) (CommitteeFind.ref t.mem.read (probe a (area e+96)))) := by
  have ld : Loaded e e.cpu.mem := ha.entry.loaded
  have canon : canonical e.layout.find = true := by
    have can := bytesLoaded_canonical_at ld.find 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at can
    exact can
  have hi : findPC e+5 < length e.pr := by unfold findPC;cases e.pr <;> decide
  obtain ⟨t,c,pc,back,orig,same,regs,call⟩ := launch ha h hi before sp
    (deltas e.layout e.pr).find e.layout.find (by cases e.pr <;> rfl) (findTarget _ _ ha.targets) canon
  have inputs : Registers (findEnv e.layout t e.authority) (CommitteeFind.argsList (probe a (area e+96))) := by
    intro j hj
    change j < 3 at hj
    have values : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases values with rfl|rfl|rfl
    · exact (regs .rdi (by decide)).trans a0
    · exact (regs .rsi (by decide)).trans a1
    · exact (regs .rdx (by decide)).trans a2
  obtain ⟨f,tr,w,cl,ready,final,saved,ret,recorded,res⟩ := invokeFind ha he orig c pc back hi inputs
    present (queryAbove ha same query)
      ((sameRead (above (p := area e+232) (n := 8) ha same (by unfold area;omega) (by unfold area;omega))).trans pointer)
  refine ⟨t,f,tr,?_,ready,final,?_,?_,⟨orig,recorded,back,(queryAbove ha same query),call,sp,h.depth⟩,res⟩
  · refine ⟨call.append w,fun tail closed => ?_⟩
    rw [findLog,List.cons_append]
    exact closesAppend cl closed
  · intro j hj
    have fit := frameFit ha
    have eq : (addr (frame e+280+j)).toNat = frame e+280+j :=
      Nat.mod_eq_of_lt (by unfold Fits at fit;omega)
    exact (saved j hj).trans (same _ (by rw [eq];omega))
  · refine ⟨?_,?_⟩
    · have lim := limits ha
      have eq : f.regs.get .rsp = t.regs.get .rsp + 8 := ret.2.1
      rw [eq,c.sp];exact (BitVec.ofNat_add ..).symm.trans (congrArg addr (Nat.sub_add_cancel (by unfold frame;omega)))
    · intro g hg
      exact (ret.2.2.1 _ hg).trans (regs _ (by intro h';subst g;contradiction))

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
