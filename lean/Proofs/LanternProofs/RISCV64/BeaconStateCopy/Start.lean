import LanternProofs.RISCV64.BeaconStateCopy.Store

noncomputable section
namespace Lantern.Proofs.RISCV64.BeaconStateCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend Final where
  mem := fun s => s.cpu.mem
  segment := Prefix e
  chain := fun x y => x.join y
  start s :=
    Live e m a 0 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.mem = m
  row b h pos s :=
    Live e m a 44 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.mem = b
  field b h pos z s :=
    Live e m a (if z.row.stride = 0 then 80 else 68) s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 6 = addr (a.state+z.row.field) ∧
    s.cpu.reg 28 = addr z.count ∧
    s.cpu.reg 29 = addr z.row.stride ∧
    s.cpu.mem = b
  scan b h pos z i n s :=
    Live e m a 92 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 6 = addr (a.state+z.offset+ i) ∧
    s.cpu.reg 28 = addr n ∧
    s.cpu.reg 7 = addr i ∧
    s.cpu.mem = b
  amount b h pos z s :=
    Live e m a 116 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 7 = addr z.used ∧
    s.cpu.mem = b
  ready b h pos z s :=
    Live e m a 288 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 7 = addr z.used ∧
    s.cpu.mem = b
  check b h pos z s :=
    Live e m a 308 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 7 = addr z.used ∧
    s.cpu.reg 28 = addr z.extra ∧
    s.cpu.mem = b
  plus b h pos z s :=
    Live e m a 324 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 7 = addr (z.used+z.request) ∧
    s.cpu.mem = b
  round b h pos z s :=
    Live e m a 344 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 6 = addr (z.allotted+7) ∧
    s.cpu.mem = b
  turnAt b h pos s :=
    Live e m a 360 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.mem = b
  failed b s :=
    Live e m a 392 s.sail s.cpu ∧
    s.cpu.mem = b
  done n s :=
    Live e m a (if n = 0 then 380 else if n = 1 then 388 else 396) s.sail s.cpu ∧
    s.cpu.reg 10 = addr n

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

def firstRow (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h pos : Nat) (s : Final) :=
    Live e m a 16 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.mem = m

theorem openTable (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ t, firstRow e m a 8 a.fixed t ∧ (backend e m a).segment s t (beginAt a .riscv64) := by
  intro s hs
  let s0 := s.cpu
  let u0 := s.sail
  obtain ⟨h0,r0,r1,r2,mem⟩ := hs
  let d := reloc e.base a
  obtain ⟨u4,s4,h4,w0,v0,k0,m0⟩ := writeReg h0 (by decide) (by decide)
    (tablePC d.hi) (wide0 _) (decode0 _ _ h0.ready.board)
    (retireUpper _ _ h0.ready.agree h0.ready.board _) rfl 13 (by decide)
    (s0.pc + (d.hi.append (0#12)).signExtend 64) rfl rfl
  obtain ⟨u8,s8,h8,w4,v4,k4,m4⟩ := writeReg h4 (by decide) (by decide)
    (addi 13 13 d.lo) (wide4 _) (decode4 _ _ h4.ready.board)
    (lantern_store_size.retireAddi _ _ h4.ready.agree h4.ready.board 13 13 d.lo) rfl 13 (by decide)
    (addr a.table) (by
      change cpuPut (cpuAdvance s4 4) 13 (s4.reg 13 + d.lo.signExtend 64) = _
      rw [v0,show s0.pc = e.base from h0.ready.pc.trans (BitVec.add_zero _),ha.1.reach]) rfl
  obtain ⟨u12,s12,h12,w8,v8,k8,m8⟩ := loadInput ha he h8
    (by decide) (by decide) 5 13 0 (by decide) (tailWide (by decide) (by decide)) (decode8 _ _ h8.ready.board)
    (he.layout.fixedWord) (by rw [v4];exact BitVec.add_zero _) a.fixed he.layout.fixedEq
  obtain ⟨u16,s16,h16,w12,v12,k12,m12⟩ := writeReg h12 (by decide) (by decide)
    (addi 13 13 8) (tailWide (by decide) (by decide)) (decode12 _ _ h12.ready.board)
    (lantern_store_size.retireAddi _ _ h12.ready.agree h12.ready.board 13 13 (8)) rfl 13 (by decide) (addr (a.table+8)) (by
        change cpuPut (cpuAdvance s12 4) 13 (s12.reg 13 + addr 8) = _
        rw [((k8 13 (by decide)).trans v4),addrPlus] <;> rfl) rfl
  exact ⟨⟨u16,s16⟩,⟨h16,
    ((k12 10 (by decide)).trans ((k8 10 (by decide)).trans ((k4 10 (by decide)).trans ((k0 10 (by decide)).trans r0)))),
    ((k12 11 (by decide)).trans ((k8 11 (by decide)).trans ((k4 11 (by decide)).trans ((k0 11 (by decide)).trans r1)))),
    ((k12 12 (by decide)).trans ((k8 12 (by decide)).trans ((k4 12 (by decide)).trans ((k0 12 (by decide)).trans r2)))),
    v12,
    ((k12 5 (by decide)).trans v8),
    (((m12).trans ((m8).trans ((m4).trans m0)))).trans mem⟩,
    ((w0).join ((w4).join ((w8).join w12)))⟩

theorem blockLoad (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → (backend e m a).row b h pos s →
    ∃ t, (backend e m a).field b h pos z t ∧ (backend e m a).segment s t (Lantern.Proofs.BeaconStateCopy.fetch a h .riscv64 ++ fields a h z .riscv64) := by
  intro b s h pos z rs _stable cur hs
  let s16 := s.cpu
  let u16 := s.sail
  obtain ⟨h16,r0,r1,r2,r3,r4,mem⟩ := hs
  obtain ⟨u20,s20,h20,w16,v16,k16,m16⟩ := loadInput ha he h16
    (by decide) (by decide) 6 13 0 (by decide) (tailWide (by decide) (by decide)) (decode44 _ _ h16.ready.board)
    (cur.firstWord he.layout) (by rw [r3];exact BitVec.add_zero _) z.row.field cur.loaded.field
  have ne := notZero (Nat.pos_of_ne_zero cur.valid.nonzero) (cur.loaded.field ▸ SaturatingSub.u64At_lt m (a.table+h))
  obtain ⟨u24,s24,h24,w20,k20,m20⟩ := jumpStep h20 (by decide) (by decide)
    (br 6 0 (320) .BEQ) (tailWide (by decide) (by decide)) (decode48 _ _ h20.ready.board)
    (ProduceInSlashing.retireBeq _ _ h20.ready.agree h20.ready.board 6 0 (320) (by decide) (h20.ready.even (by decide) (by decide))) 52 rfl (by
      change (if decide (s20.reg 6 = s20.reg 0) then ({s20 with pc := s20.pc + (320 : Addr)} : CPU) else cpuAdvance s20 4) = _
      simp only [v16,show s20.reg 0 = (0 : Addr) from rfl,decide_eq_false ne,ite_true,ite_false,Bool.false_eq_true]
      have nxt : s20.pc + 4#64 = e.base + addr 52 := advanceAt h20.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨u28,s28,h28,w24,v24,k24,m24⟩ := writeReg h24 (by decide) (by decide)
    (alu 6 10 6 .ADD) (tailWide (by decide) (by decide)) (decode52 _ _ h24.ready.board)
    (lantern_store_size.retireAdd _ _ h24.ready.agree h24.ready.board 6 10 6) rfl 6 (by decide) (addr (a.state+z.row.field)) (by
        change cpuPut (cpuAdvance s24 4) 6 (s24.reg 10 + s24.reg 6) = _
        rw [((k20 10).trans ((k16 10 (by decide)).trans r0)),((k20 6).trans v16),addrPlus] <;> rfl) rfl
  obtain ⟨u32,s32,h32,w28,v28,k28,m28⟩ := loadInput ha he h28
    (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode56 _ _ h28.ready.board)
    (cur.countWord he.layout) (by rw [v24];exact (addrPlus _ 8)) z.count cur.valid.countEq
  obtain ⟨u36,s36,h36,w32,v32,k32,m32⟩ := loadInput ha he h32
    (by decide) (by decide) 29 13 8 (by decide) (tailWide (by decide) (by decide)) (decode60 _ _ h32.ready.board)
    (cur.tableWord (i:=8) he.layout (by decide) (by decide)) (by rw [((k28 13 (by decide)).trans ((k24 13 (by decide)).trans ((k20 13).trans ((k16 13 (by decide)).trans r3))))];exact (addrPlus _ 8)) z.row.stride cur.loaded.stride
  by_cases hz : z.row.stride = 0
  · have h0 : addr z.row.stride = 0 := by rw [hz];rfl
    have dest36 : s36.pc + (16 : Addr) = e.base + addr 80 := by rw [h36.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u52,s52,h52,w36,k36,m36⟩ := jumpStep h36 (by decide) (by decide)
      (br 29 0 (16) .BEQ) (tailWide (by decide) (by decide)) (decode64 _ _ h36.ready.board)
      (ProduceInSlashing.retireBeq _ _ h36.ready.agree h36.ready.board 29 0 (16) (by decide) (h36.ready.even (by decide) (by decide))) 80 rfl (by
        change (if decide (s36.reg 29 = s36.reg 0) then ({s36 with pc := s36.pc + (16 : Addr)} : CPU) else cpuAdvance s36 4) = _
        simp only [v32,show s36.reg 0 = (0 : Addr) from rfl,decide_eq_true h0,ite_true,ite_false,Bool.false_eq_true]
        rw [dest36]) rfl
    have hh : Live e m a (if z.row.stride = 0 then 80 else 68) u52 s52 := by rw [ite_eq_left hz];exact h52
    exact ⟨⟨u52,s52⟩,⟨hh,
      ((k36 10).trans ((k32 10 (by decide)).trans ((k28 10 (by decide)).trans ((k24 10 (by decide)).trans ((k20 10).trans ((k16 10 (by decide)).trans r0)))))),
      ((k36 11).trans ((k32 11 (by decide)).trans ((k28 11 (by decide)).trans ((k24 11 (by decide)).trans ((k20 11).trans ((k16 11 (by decide)).trans r1)))))),
      ((k36 12).trans ((k32 12 (by decide)).trans ((k28 12 (by decide)).trans ((k24 12 (by decide)).trans ((k20 12).trans ((k16 12 (by decide)).trans r2)))))),
      ((k36 13).trans ((k32 13 (by decide)).trans ((k28 13 (by decide)).trans ((k24 13 (by decide)).trans ((k20 13).trans ((k16 13 (by decide)).trans r3)))))),
      ((k36 5).trans ((k32 5 (by decide)).trans ((k28 5 (by decide)).trans ((k24 5 (by decide)).trans ((k20 5).trans ((k16 5 (by decide)).trans r4)))))),
      ((k36 6).trans ((k32 6 (by decide)).trans ((k28 6 (by decide)).trans v24))),
      ((k36 28).trans ((k32 28 (by decide)).trans v28)),
      ((k36 29).trans v32),
      (((m36).trans ((m32).trans ((m28).trans ((m24).trans ((m20).trans m16)))))).trans mem⟩,
      ((w16).join ((w20).join ((w24).join ((w28).join ((w32).join w36)))))⟩
  · have hn := notZero (Nat.pos_of_ne_zero hz) (cur.loaded.stride ▸ SaturatingSub.u64At_lt m (a.table+h+8))
    obtain ⟨u40,s40,h40,w36,k36,m36⟩ := jumpStep h36 (by decide) (by decide)
      (br 29 0 (16) .BEQ) (tailWide (by decide) (by decide)) (decode64 _ _ h36.ready.board)
      (ProduceInSlashing.retireBeq _ _ h36.ready.agree h36.ready.board 29 0 (16) (by decide) (h36.ready.even (by decide) (by decide))) 68 rfl (by
        change (if decide (s36.reg 29 = s36.reg 0) then ({s36 with pc := s36.pc + (16 : Addr)} : CPU) else cpuAdvance s36 4) = _
        simp only [v32,show s36.reg 0 = (0 : Addr) from rfl,decide_eq_false hn,ite_true,ite_false,Bool.false_eq_true]
        have nxt : s36.pc + 4#64 = e.base + addr 68 := advanceAt h36.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    have hh : Live e m a (if z.row.stride = 0 then 80 else 68) u40 s40 := by rw [ite_eq_right hz];exact h40
    exact ⟨⟨u40,s40⟩,⟨hh,
      ((k36 10).trans ((k32 10 (by decide)).trans ((k28 10 (by decide)).trans ((k24 10 (by decide)).trans ((k20 10).trans ((k16 10 (by decide)).trans r0)))))),
      ((k36 11).trans ((k32 11 (by decide)).trans ((k28 11 (by decide)).trans ((k24 11 (by decide)).trans ((k20 11).trans ((k16 11 (by decide)).trans r1)))))),
      ((k36 12).trans ((k32 12 (by decide)).trans ((k28 12 (by decide)).trans ((k24 12 (by decide)).trans ((k20 12).trans ((k16 12 (by decide)).trans r2)))))),
      ((k36 13).trans ((k32 13 (by decide)).trans ((k28 13 (by decide)).trans ((k24 13 (by decide)).trans ((k20 13).trans ((k16 13 (by decide)).trans r3)))))),
      ((k36 5).trans ((k32 5 (by decide)).trans ((k28 5 (by decide)).trans ((k24 5 (by decide)).trans ((k20 5).trans ((k16 5 (by decide)).trans r4)))))),
      ((k36 6).trans ((k32 6 (by decide)).trans ((k28 6 (by decide)).trans v24))),
      ((k36 28).trans ((k32 28 (by decide)).trans v28)),
      ((k36 29).trans v32),
      (((m36).trans ((m32).trans ((m28).trans ((m24).trans ((m20).trans m16)))))).trans mem⟩,
      ((w16).join ((w20).join ((w24).join ((w28).join ((w32).join w36)))))⟩

theorem blockSimple (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.row.stride ≠ 0 → (backend e m a).field b h pos z s →
    ∃ t, (backend e m a).amount b h pos z t ∧ (backend e m a).segment s t (flat .riscv64) := by
  intro b s h pos z rs _stable cur nz hs
  let s40 := s.cpu
  let u40 := s.sail
  obtain ⟨h40,r0,r1,r2,r3,r4,r5,r6,r7,mem⟩ := hs
  rw [ite_eq_right nz] at h40
  obtain ⟨u44,s44,h44,w40,v40,k40,m40⟩ := writeReg h40 (by decide) (by decide)
    (times) (tailWide (by decide) (by decide)) (decode68 _ _ h40.ready.board)
    (retireTimes h40.ready) rfl 16 (by decide) (addr z.used) (by
        change cpuPut (cpuAdvance s40 4) 16 (mult_to_bits_half (l := 64) .Signed .Signed (s40.reg 28) (s40.reg 29) .Low) = _
        rw [r6,r7,lowMul,addrMul,Part.used,ite_eq_right nz] <;> rfl) rfl
  obtain ⟨u48,s48,h48,w44,v44,k44,m44⟩ := writeReg h44 (by decide) (by decide)
    (addi 7 16 0) (tailWide (by decide) (by decide)) (decode72 _ _ h44.ready.board)
    (lantern_store_size.retireAddi _ _ h44.ready.agree h44.ready.board 7 16 (0)) rfl 7 (by decide) (addr z.used) (by
        change cpuPut (cpuAdvance s44 4) 7 (s44.reg 16 + addr 0) = _
        rw [v40,show addr 0 = 0#64 from rfl,BitVec.add_zero] <;> rfl) rfl
  have dest48 : s48.pc + (40 : Addr) = e.base + addr 116 := by rw [h48.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u88,s88,h88,w48,k48,m48⟩ := jumpStep h48 (by decide) (by decide)
    (jump (40)) (tailWide (by decide) (by decide)) (decode76 _ _ h48.ready.board)
    (ProduceInSlashing.retireJump _ _ h48.ready.agree h48.ready.board (40) (by decide) (h48.ready.even (by decide) (by decide))) 116 rfl (by
      change ({s48 with pc := s48.pc + (40 : Addr)} : CPU) = _; rw [dest48]) rfl
  exact ⟨⟨u88,s88⟩,⟨h88,
    ((k48 10).trans ((k44 10 (by decide)).trans ((k40 10 (by decide)).trans r0))),
    ((k48 11).trans ((k44 11 (by decide)).trans ((k40 11 (by decide)).trans r1))),
    ((k48 12).trans ((k44 12 (by decide)).trans ((k40 12 (by decide)).trans r2))),
    ((k48 13).trans ((k44 13 (by decide)).trans ((k40 13 (by decide)).trans r3))),
    ((k48 5).trans ((k44 5 (by decide)).trans ((k40 5 (by decide)).trans r4))),
    ((k48 7).trans v44),
    (((m48).trans ((m44).trans m40))).trans mem⟩,
    ((w40).join ((w44).join w48))⟩

theorem blockBeginscan (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.row.stride = 0 → (backend e m a).field b h pos z s →
    ∃ t, (backend e m a).scan b h pos z 0 z.sizes.length t ∧ (backend e m a).segment s t (nested a z .riscv64) := by
  intro b s h pos z rs _stable cur zero hs
  let s52 := s.cpu
  let u52 := s.sail
  obtain ⟨h52,r0,r1,r2,r3,r4,r5,r6,r7,mem⟩ := hs
  rw [ite_eq_left zero] at h52
  obtain ⟨u56,s56,h56,w52,v52,k52,m52⟩ := loadInput ha he h52
    (by decide) (by decide) 6 6 0 (by decide) (tailWide (by decide) (by decide)) (decode80 _ _ h52.ready.board)
    (cur.offsetWord he.layout) (by rw [r5];exact BitVec.add_zero _) z.offset cur.valid.offsetEq
  obtain ⟨u60,s60,h60,w56,v56,k56,m56⟩ := writeReg h56 (by decide) (by decide)
    (alu 6 10 6 .ADD) (tailWide (by decide) (by decide)) (decode84 _ _ h56.ready.board)
    (lantern_store_size.retireAdd _ _ h56.ready.agree h56.ready.board 6 10 6) rfl 6 (by decide) (addr (a.state+z.offset)) (by
        change cpuPut (cpuAdvance s56 4) 6 (s56.reg 10 + s56.reg 6) = _
        rw [((k52 10 (by decide)).trans r0),v52,addrPlus] <;> rfl) rfl
  obtain ⟨u64,s64,h64,w60,v60,k60,m60⟩ := writeReg h60 (by decide) (by decide)
    (addi 7 0 0) (tailWide (by decide) (by decide)) (decode88 _ _ h60.ready.board)
    (lantern_store_size.retireAddi _ _ h60.ready.agree h60.ready.board 7 0 (0)) rfl 7 (by decide) (addr 0) (rfl) rfl
  exact ⟨⟨u64,s64⟩,⟨h64,
    ((k60 10 (by decide)).trans ((k56 10 (by decide)).trans ((k52 10 (by decide)).trans r0))),
    ((k60 11 (by decide)).trans ((k56 11 (by decide)).trans ((k52 11 (by decide)).trans r1))),
    ((k60 12 (by decide)).trans ((k56 12 (by decide)).trans ((k52 12 (by decide)).trans r2))),
    ((k60 13 (by decide)).trans ((k56 13 (by decide)).trans ((k52 13 (by decide)).trans r3))),
    ((k60 5 (by decide)).trans ((k56 5 (by decide)).trans ((k52 5 (by decide)).trans r4))),
    ((k60 6 (by decide)).trans v56),
    (((k60 28 (by decide)).trans ((k56 28 (by decide)).trans ((k52 28 (by decide)).trans r6)))).trans (by rw [(cur.valid.nested zero).1]),
    v60,
    (((m60).trans ((m56).trans m52))).trans mem⟩,
    ((w52).join ((w56).join w60))⟩

theorem blockMore (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs i n ns}, Stable m a b → Cursor m a.plan h (z::rs) → Scan m a.plan z i (n::ns) →
    (backend e m a).scan b h pos z i (ns.length+1) s → ∃ t, (backend e m a).scan b h pos z (i+n) ns.length t ∧
      (backend e m a).segment s t (scanTest .riscv64 ++ scanStep a z i .riscv64) := by
  intro b s h pos z rs i n ns _stable cur scan hs
  let s64 := s.cpu
  let u64 := s.sail
  obtain ⟨h64,r0,r1,r2,r3,r4,r5,r6,r8,mem⟩ := hs
  have ne := notZero (Nat.succ_pos ns.length) (Nat.lt_of_le_of_lt scan.length cur.valid.countLt)
  obtain ⟨u68,s68,h68,w64,k64,m64⟩ := jumpStep h64 (by decide) (by decide)
    (br 28 0 (24) .BEQ) (tailWide (by decide) (by decide)) (decode92 _ _ h64.ready.board)
    (ProduceInSlashing.retireBeq _ _ h64.ready.agree h64.ready.board 28 0 (24) (by decide) (h64.ready.even (by decide) (by decide))) 96 rfl (by
      change (if decide (s64.reg 28 = s64.reg 0) then ({s64 with pc := s64.pc + (24 : Addr)} : CPU) else cpuAdvance s64 4) = _
      simp only [show s64.reg 28 = _ from r6,show s64.reg 0 = (0 : Addr) from rfl,decide_eq_false ne,ite_true,ite_false,Bool.false_eq_true]
      have nxt : s64.pc + 4#64 = e.base + addr 96 := advanceAt h64.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨u72,s72,h72,w68,v68,k68,m68⟩ := loadInput ha he h68
    (by decide) (by decide) 29 6 0 (by decide) (tailWide (by decide) (by decide)) (decode96 _ _ h68.ready.board)
    (scan.word he.layout cur.valid) (by rw [((k64 6).trans r5)];exact BitVec.add_zero _) n scan.read
  obtain ⟨u76,s76,h76,w72,v72,k72,m72⟩ := writeReg h72 (by decide) (by decide)
    (alu 7 7 29 .ADD) (tailWide (by decide) (by decide)) (decode100 _ _ h72.ready.board)
    (lantern_store_size.retireAdd _ _ h72.ready.agree h72.ready.board 7 7 29) rfl 7 (by decide) (addr (i+n)) (by
        change cpuPut (cpuAdvance s72 4) 7 (s72.reg 7 + s72.reg 29) = _
        rw [((k68 7 (by decide)).trans ((k64 7).trans r8)),v68,addrPlus] <;> rfl) rfl
  obtain ⟨u80,s80,h80,w76,v76,k76,m76⟩ := writeReg h76 (by decide) (by decide)
    (alu 6 6 29 .ADD) (tailWide (by decide) (by decide)) (decode104 _ _ h76.ready.board)
    (lantern_store_size.retireAdd _ _ h76.ready.agree h76.ready.board 6 6 29) rfl 6 (by decide) (addr (a.state+z.offset+(i+n))) (by
        change cpuPut (cpuAdvance s76 4) 6 (s76.reg 6 + s76.reg 29) = _
        rw [((k72 6 (by decide)).trans ((k68 6 (by decide)).trans ((k64 6).trans r5))),((k72 29 (by decide)).trans v68),addrPlus,Nat.add_assoc (a.state+z.offset)] <;> rfl) rfl
  obtain ⟨u84,s84,h84,w80,v80,k80,m80⟩ := writeReg h80 (by decide) (by decide)
    (addi 28 28 (-1)) (tailWide (by decide) (by decide)) (decode108 _ _ h80.ready.board)
    (lantern_store_size.retireAddi _ _ h80.ready.agree h80.ready.board 28 28 (-1)) rfl 28 (by decide) (addr ns.length) (by
        change cpuPut (cpuAdvance s80 4) 28 (s80.reg 28 + (-1 : Addr)) = _
        rw [((k76 28 (by decide)).trans ((k72 28 (by decide)).trans ((k68 28 (by decide)).trans ((k64 28).trans r6)))),show (-1 : Addr) = -addr 1 from rfl,← BitVec.sub_eq_add_neg,addrMinus (by omega),Nat.add_sub_cancel] <;> rfl) rfl
  have dest84 : s84.pc + (-20 : Addr) = e.base + addr 92 := by rw [h84.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u64,s64,h64,w84,k84,m84⟩ := jumpStep h84 (by decide) (by decide)
    (jump (-20)) (tailWide (by decide) (by decide)) (decode112 _ _ h84.ready.board)
    (ProduceInSlashing.retireJump _ _ h84.ready.agree h84.ready.board (-20) (by decide) (h84.ready.even (by decide) (by decide))) 92 rfl (by
      change ({s84 with pc := s84.pc + (-20 : Addr)} : CPU) = _; rw [dest84]) rfl
  exact ⟨⟨u64,s64⟩,⟨h64,
    ((k84 10).trans ((k80 10 (by decide)).trans ((k76 10 (by decide)).trans ((k72 10 (by decide)).trans ((k68 10 (by decide)).trans ((k64 10).trans r0)))))),
    ((k84 11).trans ((k80 11 (by decide)).trans ((k76 11 (by decide)).trans ((k72 11 (by decide)).trans ((k68 11 (by decide)).trans ((k64 11).trans r1)))))),
    ((k84 12).trans ((k80 12 (by decide)).trans ((k76 12 (by decide)).trans ((k72 12 (by decide)).trans ((k68 12 (by decide)).trans ((k64 12).trans r2)))))),
    ((k84 13).trans ((k80 13 (by decide)).trans ((k76 13 (by decide)).trans ((k72 13 (by decide)).trans ((k68 13 (by decide)).trans ((k64 13).trans r3)))))),
    ((k84 5).trans ((k80 5 (by decide)).trans ((k76 5 (by decide)).trans ((k72 5 (by decide)).trans ((k68 5 (by decide)).trans ((k64 5).trans r4)))))),
    ((k84 6).trans ((k80 6 (by decide)).trans v76)),
    ((k84 28).trans v80),
    ((k84 7).trans ((k80 7 (by decide)).trans ((k76 7 (by decide)).trans v72))),
    (((m84).trans ((m80).trans ((m76).trans ((m72).trans ((m68).trans m64)))))).trans mem⟩,
    ((w64).join ((w68).join ((w72).join ((w76).join ((w80).join w84)))))⟩

theorem blockLast (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s h pos} {z : Part} {i}, Stable m a b → i = z.used → (backend e m a).scan b h pos z i 0 s →
    ∃ t, (backend e m a).amount b h pos z t ∧ (backend e m a).segment s t (scanTest .riscv64) := by
  intro b s h pos z i _stable hi hs
  let s64 := s.cpu
  let u64 := s.sail
  obtain ⟨h64,r0,r1,r2,r3,r4,r5,r6,r8,mem⟩ := hs
  have dest64 : s64.pc + (24 : Addr) = e.base + addr 116 := by rw [h64.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u88,s88,h88,w64,k64,m64⟩ := jumpStep h64 (by decide) (by decide)
    (br 28 0 (24) .BEQ) (tailWide (by decide) (by decide)) (decode92 _ _ h64.ready.board)
    (ProduceInSlashing.retireBeq _ _ h64.ready.agree h64.ready.board 28 0 (24) (by decide) (h64.ready.even (by decide) (by decide))) 116 rfl (by
      change (if decide (s64.reg 28 = s64.reg 0) then ({s64 with pc := s64.pc + (24 : Addr)} : CPU) else cpuAdvance s64 4) = _
      simp only [show s64.reg 28 = _ from r6,show s64.reg 0 = (0 : Addr) from rfl,decide_eq_true (show addr 0 = 0 from rfl),ite_true,ite_false,Bool.false_eq_true]
      rw [dest64]) rfl
  exact ⟨⟨u88,s88⟩,⟨h88,
    ((k64 10).trans r0),
    ((k64 11).trans r1),
    ((k64 12).trans r2),
    ((k64 13).trans r3),
    ((k64 5).trans r4),
    (((k64 7).trans r8)).trans (congrArg addr hi),
    (m64).trans mem⟩,
    w64⟩

end Lantern.Proofs.RISCV64.BeaconStateCopy
