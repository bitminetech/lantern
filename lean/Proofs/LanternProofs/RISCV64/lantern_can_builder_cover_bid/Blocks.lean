import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Sites
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Pending

/-! The scalar caller blocks, composed through deterministic Sail execution. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Within Memory Fits addr)

def alignRAM (a : Addr) : Prop := RAMWindow a 8 ∧ a.toNat % 8 = 0

def dataReady (s : CPU) : instruction → Prop
  | .Make_instruction_L (.LOAD (imm, .Regidx base, _, false, 8)) =>
    alignRAM (s.reg base + imm.signExtend 64)
  | .Make_instruction_S (.STORE (imm, _, .Regidx base, 8)) =>
    alignRAM (s.reg base + imm.signExtend 64)
  | .Make_instruction_C (.C_LDSP (imm, .Regidx _)) =>
    alignRAM (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64)
  | _ => True

private theorem siteStraight (p : Preset) (site : Site) (s : CPU) :
    let i := (site.encoding p).ins
    CalleeTrace.isCall i = false ∧ CalleeTrace.isRet i = false ∧ CalleeTrace.targetAt s i = none := by
  cases p <;> cases site <;> try (cases ‹Bool›)
  all_goals exact ⟨rfl, rfl, rfl⟩

private theorem evenAt {l : Placement} {p : Preset} {off : Nat} (hp : l.Valid p)
    (hev : off % 2 = 0) (hsz : off < fetchBytes p) :
    (l.caller + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hn := hp.1.2
  have hb := hp.2.2.1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show l.caller.toNat + off < 2 ^ 64 by omega)]
  omega

private theorem siteRetires (p : Preset) (x : Site) (m : SailMachine) (s : CPU)
    (hb : ScalarBoard m) (ha : StateAgrees ramWindowPred m s)
    (he : s.pc.toNat % 2 = 0) (hd : dataReady s (x.encoding p).ins) :
    let i := x.encoding p
    Retires i.width i.ins m s := by
  cases x with
  | saveState => exact retireMove m s hb ha _ _
  | saveIndex => exact retireMove m s hb ha _ _
  | saveBid => exact retireMove m s hb ha _ _
  | saveOut => exact retireMove m s hb ha _ _
  | clearOut => exact retireStore m s hb ha _ _ _ hd.1 hd.2
  | argState => exact retireMove m s hb ha _ _
  | argIndex => exact retireMove m s hb ha _ _
  | argTemp => exact retireMove m s hb ha _ _
  | lookupState _ => exact retireMove m s hb ha _ _
  | lookupIndex _ => exact retireLoad m s hb ha _ _ _ hd.1 hd.2
  | countUpper _ =>
    cases p with
    | mainnet => exact retireLui m s hb ha _ _
    | minimal => exact retireClui m s hb ha
  | countLower _ => cases p <;> exact retireAddi m s hb ha _ _ _
  | countAddr _ => exact retireCadd m s hb ha _ _
  | countLoad _ => exact retireLoad m s hb ha _ _ _ hd.1 hd.2
  | partUpper _ =>
    cases p with
    | mainnet => exact retireLui m s hb ha _ _
    | minimal => exact retireClui m s hb ha
  | partLower _ => cases p <;> exact retireAddi m s hb ha _ _ _
  | partAddr _ => exact retireCadd m s hb ha _ _
  | partLoad _ => exact retireLoad m s hb ha _ _ _ hd.1 hd.2
  | tableAddr _ => exact retireCadd m s hb ha _ _
  | stride _ => exact retireAddi m s hb ha _ _ _
  | indexOffset _ => exact retireMul m s hb ha _ _ _
  | builderAddr _ => exact retireCadd m s hb ha _ _
  | callStatus => cases p <;> exact retireCbnez m s hb ha _ (by decide) he
  | builderBalance => exact retireLoad m s hb ha _ _ _ hd.1 hd.2
  | pendingBalance => exact retireLoadSlot m s hb ha _ _ hd.1 hd.2
  | minimumUpper => exact retireLui m s hb ha _ _
  | minimumLower => exact retireAddi m s hb ha _ _ _
  | addPending => exact retireCadd m s hb ha _ _
  | sumOverflow => exact retireBltu m s hb ha _ _ _ (by decide) he
  | tooLow => exact retireBltu m s hb ha _ _ _ (by decide) he
  | remaining => exact retireSub m s hb ha _ _ _
  | bidLoad => exact retireLoad m s hb ha _ _ _ hd.1 hd.2
  | compareBid => exact retireSltu m s hb ha _ _ _
  | coverBool => exact retireXori m s hb ha _ _ _
  | writeOut => exact retireStore m s hb ha _ _ _ hd.1 hd.2
  | statusOk => exact retireLi m s hb ha _ _
  | statusOverflow => exact retireLi m s hb ha _ _
  | statusInvalidIndex => exact retireLi m s hb ha _ _
  | indexRange b => cases p <;> cases b <;> exact retireBgeu m s hb ha _ _ _ (by decide) he

theorem stepSite {l : Placement} {p : Preset} (x : Site) (m : SailMachine) (s : CPU)
    (hp : l.Valid p) (hb : ScalarBoard m) (ha : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem) (hpc : s.pc = l.caller + BitVec.ofNat 64 (x.offset p))
    (hd : dataReady s (x.encoding p).ins) :
    let i := (x.encoding p).ins
    ∃ mf, stepScalar.run m = .ok (some i) mf ∧
      ScalarBoard mf ∧ StateAgrees ramWindowPred mf (CalleeTrace.cpuStep s i) ∧ SystemRegistersAgree m mf := by
  have h := siteVerified p x
  have hn : 0 < (x.encoding p).width := by cases x.encoding p <;> simp [Encoding.width]
  have hf := h.fits
  have he : s.pc.toNat % 2 = 0 := by rw [hpc]; exact evenAt hp h.even (by unfold fetchBytes; omega)

  exact stepEncoding hp hb ha hload hpc h (siteRetires p x m s hb ha he hd)

def afterBlock (p : Preset) : CPU → List Site → CPU
  | s, [] => s
  | s, x :: xs => afterBlock p (CalleeTrace.cpuStep s (x.encoding p).ins) xs

def blockTrace (p : Preset) : CPU → List Site → List Event
  | _, [] => []
  | s, x :: xs => CalleeTrace.mkEvent s (x.encoding p).ins ::
      blockTrace p (CalleeTrace.cpuStep s (x.encoding p).ins) xs

def blockReady (l : Placement) (p : Preset) : CPU → List Site → Prop
  | _, [] => True
  | s, x :: xs => s.pc = l.caller + BitVec.ofNat 64 (x.offset p) ∧ CallerCodePlaced l p s.mem ∧
      dataReady s (x.encoding p).ins ∧ blockReady l p (CalleeTrace.cpuStep s (x.encoding p).ins) xs

def sitePCs (l : Placement) (p : Preset) (sites : List Site) : List Addr :=
  sites.map (fun site => l.caller + BitVec.ofNat 64 (site.offset p))

theorem blockTrace_pcs {l : Placement} {p : Preset} (sites : List Site) (s : CPU)
    (ready : blockReady l p s sites) :
    (blockTrace p s sites).map Event.pc = sitePCs l p sites := by
  induction sites generalizing s with
  | nil => rfl
  | cons site rest ih =>
    change s.pc :: (blockTrace p (CalleeTrace.cpuStep s (site.encoding p).ins) rest).map Event.pc = _
    rw [ready.1, ih _ ready.2.2.2]
    rfl

theorem runBlock {l : Placement} {p : Preset} (xs : List Site) (m : SailMachine) (s : CPU)
    (hp : l.Valid p) (hb : ScalarBoard m) (ha : StateAgrees ramWindowPred m s)
    (hready : blockReady l p s xs) :
    let f := afterBlock p s xs
    let evs := blockTrace p s xs
    ∃ mf, ScalarBoard mf ∧ StateAgrees ramWindowPred mf f ∧ SystemRegistersAgree m mf ∧
      ∀ mg g tail, CalleeTrace.SailDWalk ramWindowPred 0 mf f mg g tail →
        CalleeTrace.SailDWalk ramWindowPred 0 m s mg g (evs ++ tail) := by
  induction xs generalizing m s with
  | nil => exact ⟨m, hb, ha, .refl m, fun _ _ _ hw => hw⟩
  | cons x xs ih =>
    obtain ⟨hpc, hload, hd, hrest⟩ := hready
    obtain ⟨m', hs, hb', ha', hsSys⟩ := stepSite x m s hp hb ha hload hpc hd
    obtain ⟨mf, hbf, haf, htSys, hw⟩ := ih m' _ hb' ha' hrest
    have hi := siteStraight p x s
    exact ⟨mf, hbf, haf, hsSys.trans htSys, fun mg g tail ht => .step hi.1 hi.2.1 hs rfl ha' (hw mg g tail ht)⟩

theorem blockTrace_length (p : Preset) (s : CPU) (xs : List Site) :
    (blockTrace p s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih => simp only [blockTrace, List.length_cons, ih]

theorem blockTrace_targets (p : Preset) (s : CPU) (xs : List Site) :
    (blockTrace p s xs).filterMap Event.target = [] := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [blockTrace, List.filterMap_cons, CalleeTrace.mkEvent, (siteStraight p x s).2.2, ih]

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
