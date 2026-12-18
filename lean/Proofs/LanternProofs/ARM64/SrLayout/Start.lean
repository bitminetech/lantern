import LanternProofs.ARM64.SrLayout.Facts

namespace Lantern.ARM64.SrLayout

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SrLayout
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Row} {rs : List Row}

def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend State where
  mem := fun s => s.mem.read8
  segment := Prefix e
  chain := fun x y => x.join y
  start s :=
    Ready e m a 0 s ∧
    get s 0 = addr a.validators ∧
    get s 1 = addr a.table ∧
    get s 2 = addr a.size ∧
    get s 3 = addr a.trees ∧
    s.mem.read8 = m
  row h pos s :=
    Ready e m a 5 s ∧
    get s 0 = addr a.count ∧
    get s 1 = addr (a.table+h) ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.dest h) ∧
    get s 4 = addr pos ∧
    get s 5 = addr (a.table+header a.rows) ∧
    get s 6 = addr a.trees - 24
  level h pos z n x y s :=
    Ready e m a 21 s ∧
    get s 0 = addr a.count ∧
    get s 1 = addr (a.table+h) ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.dest h) ∧
    get s 4 = addr pos ∧
    get s 5 = addr (a.table+header a.rows) ∧
    get s 6 = addr a.trees - 24 ∧
    get s 7 = addr (z.cap a.count) ∧
    get s 8 = addr z.width ∧
    get s 9 = addr n ∧
    get s 10 = addr x ∧
    get s 11 = addr y
  total h pos z s :=
    Ready e m a 30 s ∧
    get s 0 = addr a.count ∧
    get s 1 = addr (a.table+h) ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.dest h) ∧
    get s 4 = addr pos ∧
    get s 5 = addr (a.table+header a.rows) ∧
    get s 6 = addr a.trees - 24 ∧
    get s 7 = addr (z.cap a.count) ∧
    get s 8 = addr z.width ∧
    get s 10 = addr (levels (z.cap a.count)).1 ∧
    get s 11 = addr (levels (z.cap a.count)).2
  mode h pos z s :=
    Ready e m a 40 s ∧
    get s 0 = addr a.count ∧
    get s 1 = addr (a.table+h) ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.dest h) ∧
    get s 4 = addr (z.next a.count pos) ∧
    get s 5 = addr (a.table+header a.rows) ∧
    get s 6 = addr a.trees - 24 ∧
    get s 7 = addr (z.cap a.count) ∧
    get s 8 = addr z.width ∧
    get s 9 = addr pos ∧
    get s 10 = addr (z.dirty a.count pos) ∧
    get s 11 = addr (levels (z.cap a.count)).2 ∧
    get s 12 = addr (z.copies a.count pos)
  bits h pos z i n s :=
    Ready e m a 49 s ∧
    get s 0 = addr a.count ∧
    get s 1 = addr (a.table+h) ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.dest (h+48)) ∧
    get s 4 = addr (z.next a.count pos) ∧
    get s 5 = addr (a.table+header a.rows) ∧
    get s 6 = addr a.trees - 24 ∧
    get s 11 = addr n ∧
    get s 12 = addr (a.base+z.dirty a.count pos+8*i)
  turnAt h pos s :=
    Ready e m a 54 s ∧
    get s 0 = addr a.count ∧
    get s 1 = addr (a.table+h) ∧
    get s 2 = addr a.size ∧
    get s 3 = addr (a.dest (h+48)) ∧
    get s 4 = addr pos ∧
    get s 5 = addr (a.table+header a.rows) ∧
    get s 6 = addr a.trees - 24
  reportAt s :=
    Ready e m a 57 s ∧
    get s 2 = addr a.size ∧
    get s 4 = addr a.need
  done s :=
    Ready e m a 58 s

theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ t, (backend e m a).row 24 (header a.rows) t ∧
    (∀ q, Writable a q → (backend e m a).mem t q = m q) ∧ (backend e m a).segment s t (opening a .arm64) := by
  intro s hs
  let s0 := s
  obtain ⟨h0,r0,r1,r2,r3,mem⟩ := hs
  obtain ⟨s4,h4,w0,v0,k0,m0⟩ := readAt ha he h0 (by decide) 0 0 0 (by decide) rfl
    (he.countWord) (by rw [r0,addrPlus]; exact congrArg addr (Nat.add_zero _)) a.count he.countEq
  obtain ⟨s8,h8,w4,v4,k4,m4⟩ := readAt ha he h4 (by decide) 4 1 0 (by decide) rfl
    (he.fixedWord) (by rw [((k0 1 (by decide) (by decide)).trans r1),addrPlus]; exact congrArg addr (Nat.add_zero _)) (header a.rows) he.tableEq
  obtain ⟨s12,h12,w8,v8,k8,m8⟩ := register ha h8 (by decide) (show instrs[2]! = sumReg 5 1 4 from rfl) rfl rfl
    5 (by decide) (addr (a.table+header a.rows)) (by change e.prog.evalInst (regOp .ADD (r 5) (r 1) (r 4)) _ = _; rw [addRegStep,((k4 1 (by decide) (by decide)).trans ((k0 1 (by decide) (by decide)).trans r1)),v4,addrPlus])
    .none (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  obtain ⟨s16,h16,w12,v12,k12,m12⟩ := register ha h12 (by decide) (show instrs[3]! = immOp .ADD 1 1 24 from rfl) rfl rfl
    1 (by decide) (addr (a.table+24)) (by rw [addImm,((k8 1 (by decide) (by decide)).trans ((k4 1 (by decide) (by decide)).trans ((k0 1 (by decide) (by decide)).trans r1)))]; exact congrArg (fun x => (put s12 1 x).advancePC) (addrPlus a.table 24))
    .none (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  obtain ⟨s20,h20,w16,v16,k16,m16⟩ := register ha h16 (by decide) (show instrs[4]! = immOp .SUB 6 3 24 from rfl) rfl rfl
    6 (by decide) (addr a.trees - 24) (by rw [subImm,((k12 3 (by decide) (by decide)).trans ((k8 3 (by decide) (by decide)).trans ((k4 3 (by decide) (by decide)).trans ((k0 3 (by decide) (by decide)).trans r3))))]; rfl)
    .none (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  exact ⟨s20,⟨h20,
    ((k16 0 (by decide) (by decide)).trans ((k12 0 (by decide) (by decide)).trans ((k8 0 (by decide) (by decide)).trans ((k4 0 (by decide) (by decide)).trans v0)))),
    ((k16 1 (by decide) (by decide)).trans v12),
    ((k16 2 (by decide) (by decide)).trans ((k12 2 (by decide) (by decide)).trans ((k8 2 (by decide) (by decide)).trans ((k4 2 (by decide) (by decide)).trans ((k0 2 (by decide) (by decide)).trans r2))))),
    (((k16 3 (by decide) (by decide)).trans ((k12 3 (by decide) (by decide)).trans ((k8 3 (by decide) (by decide)).trans ((k4 3 (by decide) (by decide)).trans ((k0 3 (by decide) (by decide)).trans r3)))))).trans (congrArg addr he.dest0),
    ((k16 4 (by decide) (by decide)).trans ((k12 4 (by decide) (by decide)).trans ((k8 4 (by decide) (by decide)).trans v4))),
    ((k16 5 (by decide) (by decide)).trans ((k12 5 (by decide) (by decide)).trans v8)),
    v16⟩,
    fun q _ => by change s20.mem.read8 q = _; rw [m16,m12,m8,m4,m0,show s0.mem.read8 = m from mem],
    ((w0).join ((w4).join ((w8).join ((w12).join w16))))⟩

end Lantern.ARM64.SrLayout
