import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Body

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 6000000

structure Cursor (e : Env) (p : Preset) (original : Cpu) (off : Nat) where
  state : Cpu
  pc : state.rip = e.base + addr off
  live : Live state
  mem : state.mem = original.mem
  rsp : state.regs.get .rsp = original.regs.get .rsp
  direction : state.flags.df = original.flags.df
  floating : floatingState state = floatingState original
  loaded : bytesLoaded (linkedBytes p) e.base state.mem

def Cursor.start {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {s : Cpu} (h : FrameReady e s) : Cursor e a.preset s 14 :=
  ⟨s, h.pc, h.live, rfl, rfl, rfl, rfl, loadedOfOutside ha h.outside⟩

structure Retired {e : Env} {p : Preset} {original : Cpu} {off : Nat}
    (source : Cursor e p original off) (i : Instr) (dest : Nat) where
  next : Cursor e p original dest
  state : next.state = step i source.state
  run : Run e.fetch source.state [(e.base + addr off, i)] next.state

theorem Retired.traced {e : Env} {p : Preset} {s : Cpu} {off dest : Nat} {i : Instr}
    {c : Cursor e p s off} (r : Retired c i dest) (h : FrameReady e s) {a : List DataAccess}
    (haccess : accessOf i c.state = a) :
    Traced e c.state [(e.base+addr off,i)] r.next.state [(112,a)] :=
  Traced.single r.run (fullDepth (c.rsp.trans h.rsp)) haccess

private def retire {e : Env} {p : Preset} {original : Cpu} {off dest : Nat} {i : Instr}
    (hm : Match e p) (c : Cursor e p original off)
    (hin : instrAt p off = some i) (hsize : off + i.len ≤ 136)
    {t : Cpu} (hs : step i c.state = t)
    (hpc : t.rip = e.base + addr dest) (hlive : Live t)
    (hmem : t.mem = c.state.mem) (hrsp : t.regs.get .rsp = c.state.regs.get .rsp)
    (hdf : t.flags.df = c.state.flags.df) (hfp : floatingState t = floatingState c.state) :
    Retired c i dest := by
  let next : Cursor e p original dest :=
    ⟨t, hpc, hlive, hmem.trans c.mem, hrsp.trans c.rsp, hdf.trans c.direction,
      hfp.trans c.floating, hmem.symm ▸ c.loaded⟩
  have hfetch := fetch hm c.loaded c.pc hin hsize
  have hrun : Run e.fetch c.state [(c.state.rip, i)] (step i c.state) :=
    .step c.live hfetch (.nil _)
  refine ⟨next, hs.symm, ?_⟩
  change Run e.fetch c.state [(e.base + addr off, i)] t
  rw [← c.pc, ← hs]
  exact hrun

theorem advancePC {e : Env} {p : Preset} {t : Cpu} {off : Nat} (c : Cursor e p t off)
    (n : Nat) : c.state.rip + addr n = e.base + addr (off + n) := by
  rw [c.pc, BitVec.add_assoc, addrPlus]

private theorem changedReg {s : Cpu} (r : GPR) (v : Val) :
    (put s r v).regs.get r = v := regs_set_same _ _ _

private theorem otherReg {s : Cpu} (r q : GPR) (v : Val) (h : r ≠ q) :
    (put s r v).regs.get q = s.regs.get q := regs_set_ne _ _ _ h _

theorem retireWriteReg {e : Env} {p : Preset} {t : Cpu} {off n : Nat} {i : Instr}
    (hm : Match e p) (c : Cursor e p t off) (hin : instrAt p off = some i)
    (hsize : off + i.len ≤ 136) (d : GPR) (v : Val) (hd : d ≠ .rsp)
    (hs : step i c.state = next (put c.state d v) n) :
    ∃ r : Retired c i (off+n), r.next.state = next (put c.state d v) n := by
  let r := retire hm c hin hsize hs (advancePC c n) c.live rfl
    (otherReg d .rsp v hd) rfl rfl
  exact ⟨r, rfl⟩

theorem retireCarry {e : Env} {p : Preset} {t : Cpu} {off d : Nat}
    (hm : Match e p) (c : Cursor e p t off) (hin : instrAt p off = some (carryJump d))
    (ht : off + 2 + d = 116) (take : Bool) (htake : c.state.flags.cf = take) :
    ∃ r : Retired c (carryJump d) (if take then 116 else off + 2),
      r.next.state = { c.state with rip := e.base + addr (if take then 116 else off + 2) } := by
  have hc := bytesLoaded_canonical_at c.loaded 116 (by rw [imageSize]; decide)
  have hs := takeCarry e c.pc c.live hc ht
  rw [htake] at hs
  let r := retire hm c hin (by change off + 2 ≤ 136; omega) hs rfl c.live rfl rfl rfl rfl
  exact ⟨r, rfl⟩

theorem retireSum {e : Env} {p : Preset} {t : Cpu} {off n : Nat} {i : Instr}
    (hm : Match e p) (c : Cursor e p t off) (hin : instrAt p off = some i)
    (hsize : off + i.len ≤ 136) (d : GPR) (v : Val) (hd : d ≠ .rsp)
    (hs : step i c.state = afterSum c.state d v n) :
    ∃ r : Retired c i (off+n), r.next.state = afterSum c.state d v n := by
  let r := retire hm c hin hsize hs (advancePC c n) c.live rfl
    (otherReg d .rsp (c.state.regs.get d + v) hd) rfl rfl
  exact ⟨r, rfl⟩

def productState (s : Cpu) : Cpu :=
  let x := s.regs.get .rax
  let y := s.regs.get .rcx
  let product := Value.mulPair .q x y
  next { put (put s .rax product.1) .rdx product.2 with
    flags := Flags.mulFlags (Value.mulOverflow .q x y)
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 3

theorem retireMultiply {e : Env} {p : Preset} {t : Cpu} {off : Nat}
    (hm : Match e p) (c : Cursor e p t off) (hin : instrAt p off = some multiply)
    (hsize : off + multiply.len ≤ 136) :
    ∃ r : Retired c multiply (off+3), r.next.state = productState c.state := by
  have hs : step multiply c.state = productState c.state := nextStepMul c.state c.live
  let r := retire hm c hin hsize hs (advancePC c 3) c.live rfl
    (by unfold productState; change ((c.state.regs.set .rax _).set .rdx _).get .rsp = _
        rw [regs_set_ne _ .rdx _ (by decide), regs_set_ne _ .rax _ (by decide)]) rfl rfl
  exact ⟨r, rfl⟩

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size
