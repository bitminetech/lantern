import LanternProofs.E1HexStores
import LanternProofs.ARM64.lantern_e1_hex.Round

namespace Lantern.Proofs.ARM64.lantern_e1_hex

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Hex
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def sizeEvent (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, [⟨false, addr p, 8⟩], none⟩

private theorem wordValue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (p : Nat) :
    e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

theorem readWordStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Fin 24} {s : State} (pos : At e s i.val)
    (same : s.mem = e.state.mem) (ptr : get s 0 = addr a.size) {reg off : Nat} (code : (instrs)[i.val]! = load reg (addr off))
    (perm : e.state.mem.canRead (addr (a.size + off)) 8 = true) :
    Fragment e s ((put s reg (addr (u64At m (a.size + off)))).advancePC)
      [sizeEvent e i.val (a.size + off)] := by
  have location : get s 0 + addr off = addr (a.size + off) := by
    rw [ptr]
    exact (BitVec.ofNat_add ..).symm
  have permission : s.mem.canRead (get s 0 + addr off) 8 = true := by
    rwa [same, location]
  apply fragmentStep (i := i) ha.1 pos.frame.code
    (pos.frame.running.trans ha.2.running) pos.pc (by rw [code]; rfl) (by rw [code]; rfl)
  · unfold eval
    rw [code, loadStep _ _ _ _ permission, location, same, wordValue _ _ _ ha]
  · rw [code]
    have observation : (event (load reg (addr off)) s).accesses =
        [⟨false, get s 0 + addr off, 8⟩] := by
      simp [event, dataAccesses, evalAddrMode, argReg, MemWidth.bytes]
      rfl
    exact Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.frame.stack, observation.trans (by rw [location]), rfl⟩

def initialEvents (e : Env) (a : Args) :=
  [sizeEvent e 0 a.size,quietEvent e 1,quietEvent e 2,quietEvent e 3]

theorem setup (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t (if a.count = 0 then 22 else 4) ∧
      get t 13 = addr a.view ∧ get t 14 = addr a.count ∧ get t 12 = addr a.out ∧
      Framed m a t.mem.read8 ∧
      Fragment e e.state t (initialEvents e a) := by
  have hz : addr a.count = 0 ↔ a.count = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (countLt he)];rfl
  let s0 := e.state
  have p0 : At e s0 0 := ⟨⟨ha.2.loaded,fun _ => id,fun _ => id,rfl,rfl,rfl,fun _ _ => rfl⟩, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  have ptr : get s0 0 = addr a.size := ha.2.argRegs 0 (by simp [argsList])
  let s1 := (put s0 14 (addr (u64At m a.size))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 14) (by decide) _).next
  have w0 : Fragment e s0 s1 [sizeEvent e 0 (a.size+0)] :=
    readWordStep (reg := 14) (off := 0) (i := ⟨0,by decide⟩) ha p0 rfl (ptr) rfl
      (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readCount he hj)))
  let s2 := (put s1 13 (get s1 1)).advancePC
  have p2 : At e s2 2 := (p1.write (d := 13) (by decide) _).next
  have w1 := quietStep (i := ⟨1,by decide⟩) ha p1.frame p1.pc rfl rfl
    (show eval e.prog 1 s1 = s2 from by
      change e.prog.evalInst (immOp .ADD 13 1 0) s1 = _
      rw [addImmStep,show (0:BitVec 12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero]) ⟨rfl,rfl⟩
  let s3 := (put s2 12 (get s2 2)).advancePC
  have p3 : At e s3 3 := (p2.write (d := 12) (by decide) _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval e.prog 2 s2 = s3 from by
      change e.prog.evalInst (immOp .ADD 12 2 0) s2 = _
      rw [addImmStep,show (0:BitVec 12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero]) ⟨rfl,rfl⟩
  have ev : eval e.prog 3 s3 = if a.count = 0 then s3.setPC (s3.pc+76) else s3.advancePC := by
    change e.prog.evalInst (.cbz .W64 false (r 14) 76) s3 = _
    have step (q : State) : e.prog.evalInst (.cbz .W64 false (r 14) 76) q =
        if get q 14 = 0 then q.setPC (q.pc+76) else q.advancePC := by
      by_cases h : get q 14 = 0 <;>
        simp [Program.evalInst,execInstWithSvc,State.readReg,h,show q.readReg64 (r 14) = get q 14 from rfl]
    rw [step,show get s3 14 = addr (u64At m a.size) from rfl,he.sizeEq]
    simp only [hz]
  by_cases h : a.count = 0
  · rw [ite_eq_left h] at ev ⊢
    have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl ev ⟨rfl,rfl⟩
    have all := fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3
    exact ⟨_,p3.movePc (j := 22) 76 (by decide),ha.2.argRegs 1 (by simp [argsList]),congrArg addr he.sizeEq,
      ha.2.argRegs 2 (by simp [argsList]),fun q _ => ha.2.memory q,all⟩
  · rw [ite_eq_right h] at ev ⊢
    have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl ev ⟨rfl,rfl⟩
    have all := fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3
    exact ⟨_,p3.next,ha.2.argRegs 1 (by simp [argsList]),congrArg addr he.sizeEq,
      ha.2.argRegs 2 (by simp [argsList]),fun q _ => ha.2.memory q,all⟩

end Lantern.Proofs.ARM64.lantern_e1_hex
