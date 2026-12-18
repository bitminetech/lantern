import LanternProofs.RISCV64.SrLayout.Store

noncomputable section
namespace Lantern.Proofs.RISCV64.SrLayout

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SrLayout
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend Final where
  mem := fun s => s.cpu.mem
  segment := Prefix e
  chain := fun x y => x.join y
  start s :=
    Live e m a 0 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.validators ∧
    s.cpu.reg 11 = addr a.table ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr a.trees ∧
    s.cpu.mem = m
  row h pos s :=
    Live e m a 20 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.count ∧
    s.cpu.reg 11 = addr (a.table+h) ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.dest h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 6 = addr (a.table+header a.rows) ∧
    s.cpu.reg 7 = addr a.trees - 24
  level h pos z n x y s :=
    Live e m a 92 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.count ∧
    s.cpu.reg 11 = addr (a.table+h) ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.dest h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 6 = addr (a.table+header a.rows) ∧
    s.cpu.reg 7 = addr a.trees - 24 ∧
    s.cpu.reg 28 = addr (z.cap a.count) ∧
    s.cpu.reg 29 = addr z.width ∧
    s.cpu.reg 30 = addr n ∧
    s.cpu.reg 31 = addr x ∧
    s.cpu.reg 14 = addr y
  total h pos z s :=
    Live e m a 128 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.count ∧
    s.cpu.reg 11 = addr (a.table+h) ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.dest h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 6 = addr (a.table+header a.rows) ∧
    s.cpu.reg 7 = addr a.trees - 24 ∧
    s.cpu.reg 28 = addr (z.cap a.count) ∧
    s.cpu.reg 29 = addr z.width ∧
    s.cpu.reg 31 = addr (levels (z.cap a.count)).1 ∧
    s.cpu.reg 14 = addr (levels (z.cap a.count)).2
  mode h pos z s :=
    Live e m a 168 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.count ∧
    s.cpu.reg 11 = addr (a.table+h) ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.dest h) ∧
    s.cpu.reg 5 = addr (z.next a.count pos) ∧
    s.cpu.reg 6 = addr (a.table+header a.rows) ∧
    s.cpu.reg 7 = addr a.trees - 24 ∧
    s.cpu.reg 28 = addr (z.cap a.count) ∧
    s.cpu.reg 29 = addr z.width ∧
    s.cpu.reg 30 = addr pos ∧
    s.cpu.reg 31 = addr (z.dirty a.count pos) ∧
    s.cpu.reg 14 = addr (levels (z.cap a.count)).2 ∧
    s.cpu.reg 15 = addr (z.copies a.count pos)
  bits h pos z i n s :=
    Live e m a 204 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.count ∧
    s.cpu.reg 11 = addr (a.table+h) ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.dest (h+48)) ∧
    s.cpu.reg 5 = addr (z.next a.count pos) ∧
    s.cpu.reg 6 = addr (a.table+header a.rows) ∧
    s.cpu.reg 7 = addr a.trees - 24 ∧
    s.cpu.reg 14 = addr n ∧
    s.cpu.reg 15 = addr (a.base+z.dirty a.count pos+8 * i)
  turnAt h pos s :=
    Live e m a 224 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.count ∧
    s.cpu.reg 11 = addr (a.table+h) ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.dest (h+48)) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 6 = addr (a.table+header a.rows) ∧
    s.cpu.reg 7 = addr a.trees - 24
  reportAt s :=
    Live e m a 232 s.sail s.cpu ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 5 = addr a.need
  done s :=
    Live e m a 236 s.sail s.cpu

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Row} {rs : List Row}

theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ t, (backend e m a).row 24 (header a.rows) t ∧
    (∀ q, Writable a q → (backend e m a).mem t q = m q) ∧ (backend e m a).segment s t (opening a .riscv64) := by
  intro s hs
  let s0 := s.cpu
  let u0 := s.sail
  obtain ⟨h0,r0,r1,r2,r3,mem⟩ := hs
  obtain ⟨u4,s4,h4,w0,v0,k0,m0⟩ := loadInput ha he h0
    (by decide) (by decide) 10 10 0 (by decide) (by decide) (decode0 _ h0.ready.board)
    (he.countWord) (by rw [r0];exact BitVec.add_zero _) a.count he.countEq
  obtain ⟨u8,s8,h8,w4,v4,k4,m4⟩ := loadInput ha he h4
    (by decide) (by decide) 5 11 0 (by decide) (by decide) (decode4 _ h4.ready.board)
    (he.fixedWord) (by rw [((k0 11 (by decide)).trans r1)];exact BitVec.add_zero _) (header a.rows) he.tableEq
  obtain ⟨u12,s12,h12,w8,v8,k8,m8⟩ := writeReg h8 (by decide) (by decide)
    (alu 6 11 5 .ADD) (by decide) (decode8 _ h8.ready.board)
    (lantern_store_size.retireAdd _ _ h8.ready.agree h8.ready.board 6 11 5) rfl 6 (by decide) (addr (a.table+header a.rows)) (by
        change cpuPut (cpuAdvance s8 4) 6 (s8.reg 11 + s8.reg 5) = _
        rw [((k4 11 (by decide)).trans ((k0 11 (by decide)).trans r1)),v4,addrPlus] <;> rfl) rfl
  obtain ⟨u16,s16,h16,w12,v12,k12,m12⟩ := writeReg h12 (by decide) (by decide)
    (addi 11 11 24) (by decide) (decode12 _ h12.ready.board)
    (lantern_store_size.retireAddi _ _ h12.ready.agree h12.ready.board 11 11 (24)) rfl 11 (by decide) (addr (a.table+24)) (by
        change cpuPut (cpuAdvance s12 4) 11 (s12.reg 11 + addr 24) = _
        rw [((k8 11 (by decide)).trans ((k4 11 (by decide)).trans ((k0 11 (by decide)).trans r1))),addrPlus] <;> rfl) rfl
  obtain ⟨u20,s20,h20,w16,v16,k16,m16⟩ := writeReg h16 (by decide) (by decide)
    (addi 7 13 (-24)) (by decide) (decode16 _ h16.ready.board)
    (lantern_store_size.retireAddi _ _ h16.ready.agree h16.ready.board 7 13 (-24)) rfl 7 (by decide) (addr a.trees - 24) (by
        change cpuPut (cpuAdvance s16 4) 7 (s16.reg 13 + (-24 : Addr)) = _
        rw [((k12 13 (by decide)).trans ((k8 13 (by decide)).trans ((k4 13 (by decide)).trans ((k0 13 (by decide)).trans r3)))),show (-24 : Addr) = -24 from rfl,← BitVec.sub_eq_add_neg] <;> rfl) rfl
  exact ⟨⟨u20,s20⟩,⟨h20,
    ((k16 10 (by decide)).trans ((k12 10 (by decide)).trans ((k8 10 (by decide)).trans ((k4 10 (by decide)).trans v0)))),
    ((k16 11 (by decide)).trans v12),
    ((k16 12 (by decide)).trans ((k12 12 (by decide)).trans ((k8 12 (by decide)).trans ((k4 12 (by decide)).trans ((k0 12 (by decide)).trans r2))))),
    (((k16 13 (by decide)).trans ((k12 13 (by decide)).trans ((k8 13 (by decide)).trans ((k4 13 (by decide)).trans ((k0 13 (by decide)).trans r3)))))).trans (congrArg addr he.dest0),
    ((k16 5 (by decide)).trans ((k12 5 (by decide)).trans ((k8 5 (by decide)).trans v4))),
    ((k16 6 (by decide)).trans ((k12 6 (by decide)).trans v8)),
    v16⟩,
    fun q _ => congrFun ((((m16).trans ((m12).trans ((m8).trans ((m4).trans m0))))).trans mem) q,
    ((w0).join ((w4).join ((w8).join ((w12).join w16))))⟩

end Lantern.Proofs.RISCV64.SrLayout
