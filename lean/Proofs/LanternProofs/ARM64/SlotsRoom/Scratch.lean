import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Frame

namespace Lantern.ARM64.SlotsRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockScratch (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, Cursor m a h [] → a.need < cap → (backend e m a).scratchAt h s →
    ∃ t, (if a.need ≤ a.available then (backend e m a).epochAt h t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (scratchCheck a h .arm64) := by
  intro s h cur small hs
  let s188 := s
  obtain ⟨h188,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s192,h192,p188,v188,k188,m188⟩ := readAt ha he h188 (by decide) 7 5 24 (by decide) rfl
    (cur.endWord he (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 24) (8*lists a.fork) (cur.trailer.scale)
  obtain ⟨s196,h196,p192,v192,k192,m192⟩ := register ha h192 (by decide) (show (ops e a)[48]! = .dataProc3 .W64 .MADD (r 8) (r 8) (r 7) .xzr from rfl) rfl rfl
    8 (by decide) (addr (a.projected*(8*lists a.fork))) (by rw [product,((k188 8 (by decide) (by decide)).trans arg5),v188,addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  obtain ⟨s200,h200,p196,v196,k196,m196⟩ := readAt ha he h196 (by decide) 7 5 32 (by decide) rfl
    (cur.endWord he (by decide) (by decide)) (by rw [((k192 5 (by decide) (by decide)).trans ((k188 5 (by decide) (by decide)).trans arg2))];exact addrPlus _ 32) (base a.preset a.fork) (cur.trailer.fixed)
  have eq : a.projected * (8*lists a.fork)+base a.preset a.fork = a.need := by
    rw [← scratchEq,Args.projected,Nat.add_comm a.validators]
  obtain ⟨s204,h204,p200,v200,k200,m200⟩ := register ha h200 (by decide) (show (ops e a)[50]! = regOp .ADD (r 8) (r 8) (r 7) from rfl) rfl rfl
    8 (by decide) (addr (a.need)) (by rw [addRegStep,((k196 8 (by decide) (by decide)).trans v192),v196,addrPlus,eq] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  let s208 := flags s204 (addr (a.available)) (addr (a.need))
  have h208 : Ready e m a 52 s208 := h204.flags _ _
  have p204 := one (t:=s208) ha h204 (by decide) (show (ops e a)[51]! = regOp .SUBS .xzr (r 9) (r 8) from rfl) rfl rfl
    (by rw [cmpStep,((k200 9 (by decide) (by decide)).trans ((k196 9 (by decide) (by decide)).trans ((k192 9 (by decide) (by decide)).trans ((k188 9 (by decide) (by decide)).trans arg3)))),v200] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  by_cases ok : a.need ≤ a.available
  · simp only [ite_eq_left ok]
    let s212 := s208.advancePC
    have h212 : Ready e m a 53 s212 := h208.inc
    have p208 := one (t:=s212) ha h208 (by decide) (show (ops e a)[52]! = .bCond .CC (84) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s208.pstate = false from (condCC (addr (a.available)) (addr (a.need))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (he.availableLt),addrNat (small)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
    have k208 : ∀ d, get s212 d = get s208 d := fun d => getPc s208 d _
    have m208 : s212.mem = s208.mem := memPC s208 _
    exact ⟨s212,⟨h212,
        ((k208 0).trans ((k200 0 (by decide) (by decide)).trans ((k196 0 (by decide) (by decide)).trans ((k192 0 (by decide) (by decide)).trans ((k188 0 (by decide) (by decide)).trans arg0))))),
        ((k208 5).trans ((k200 5 (by decide) (by decide)).trans ((k196 5 (by decide) (by decide)).trans ((k192 5 (by decide) (by decide)).trans ((k188 5 (by decide) (by decide)).trans arg2))))),
        ((k208 6).trans ((k200 6 (by decide) (by decide)).trans ((k196 6 (by decide) (by decide)).trans ((k192 6 (by decide) (by decide)).trans ((k188 6 (by decide) (by decide)).trans arg4))))),
        ((k208 4).trans ((k200 4 (by decide) (by decide)).trans ((k196 4 (by decide) (by decide)).trans ((k192 4 (by decide) (by decide)).trans ((k188 4 (by decide) (by decide)).trans arg1))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m208.trans (m200.trans (m196.trans (m192.trans m188))))).trans mem⟩,
      (p188.join (p192.join (p196.join (p200.join (p204.join p208)))))⟩
  · simp only [ite_eq_right ok]
    let s292 := s208.setPC (s208.pc+(84))
    have h292 : Ready e m a 73 s292 := h208.hop (84) (j:=73) rfl
    have p208 := one (t:=s292) ha h208 (by decide) (show (ops e a)[52]! = .bCond .CC (84) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s208.pstate = true from (condCC (addr (a.available)) (addr (a.need))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (he.availableLt),addrNat (small)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
    have k208 : ∀ d, get s292 d = get s208 d := fun d => getPc s208 d _
    have m208 : s292.mem = s208.mem := memPC s208 _
    exact ⟨s292,⟨h292,
        (congrArg (fun b : Arm64.Memory => b.read8) (m208.trans (m200.trans (m196.trans (m192.trans m188))))).trans mem⟩,
      (p188.join (p192.join (p196.join (p200.join (p204.join p208)))))⟩

end Lantern.ARM64.SlotsRoom
