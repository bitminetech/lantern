import LanternProofs.X86_64.ProduceSlashed.Scalar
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

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

variable {p : Nat} {z : Record} {rs : List Record} {mem : Mem}

def nested (e : Env) (s : Cpu) : Env :=
  { e with cpu := s, base := target e, textSize := ProduceInSlashing.imageBytes.size,
           entryOffset := 0, bound := 8, valid := True,
           fetch := fetchAt ProduceInSlashing.imageBytes ProduceInSlashing.instrAt (target e),
           loaded := bytesLoaded ProduceInSlashing.imageBytes (target e) }

def view (e : Env) := nested e {e.cpu with regs := e.cpu.regs.set .rsp (slot e 96)}

theorem viewSp : (view e).cpu.regs.get .rsp = slot e 96 := Regs.get_set_same e.cpu.regs .rsp (slot e 96)

theorem fetchChild (ha : admitted e m a) (u t : Cpu) (op : Instr)
    (hit : (nested e u).fetch t = some op) : e.fetch t = some op := by
  have inside : innerCode e t.rip := by
    change fetchAt _ _ _ _ = _ at hit
    unfold fetchAt at hit
    dsimp only at hit
    split at hit
    next i hi =>
      split at hit
      next fit =>
        have pos : 0 < i.len := by
          have all : ∀ x ∈ ProduceInSlashing.program, 0 < x.2.1.len := by decide
          unfold ProduceInSlashing.instrAt at hi
          cases eq : ProduceInSlashing.program.find? (·.1 == (t.rip-target e).toNat) with
          | none => rw [eq] at hi;contradiction
          | some v =>
            rw [eq,Option.map_some] at hi
            rw [← Option.some.inj hi]
            exact all v (List.mem_of_find?_eq_some eq)
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) fit.1
      next => contradiction
    next => contradiction
  have absent : ¬ (t.rip - e.base).toNat < imageBytes.size := by
    change (t.rip - (e.base+144#64)).toNat < 95 at inside
    rw [bodySize];bv_omega
  rw [ha.1.fetch,linkedFetch,ite_eq_right absent]
  exact hit

theorem Frame.call (h : Frame e a mem) (v : Val) :
    Frame e a (mem.writeSize .q (slot e 96) v) :=
  ⟨fun q hw hs => (writeOutside _ _ _ _ (fun j hj eq => hs ⟨j,hj,eq⟩)).trans (h.outside q hw hs)⟩

theorem Frame.store (h : Frame e a mem) (he : Entry m a) (v : Val) :
    Frame e a (mem.writeSize .q (addr a.out) v) :=
  ⟨fun q hw hs => (writeSize_q_unchanged _ _ _ he.outFit q hw).trans (h.outside q hw hs)⟩

theorem innerLoaded (ha : admitted e m a) (h : Frame e a mem) :
    bytesLoaded ProduceInSlashing.imageBytes (target e) mem := by
  apply bytesLoaded_of_agree ha.1.sub
  intro k
  have inside : innerCode e (target e + addr k.val) := by
    have small : k.val < 95 := k.isLt
    unfold innerCode
    rw [BitVec.add_comm, BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact k.isLt
  exact h.original ha (ha.1.apart _ inside).2 (ha.1.apart _ inside).1

theorem slotNat (ha : admitted e m a) : (slot e 96).toNat + 96 = (sp e).toNat := by
  have := ha.2.stackFits.1
  rw [ha.1.bound] at this
  change ((e.cpu.regs.get .rsp)-96#64).toNat + 96 = (e.cpu.regs.get .rsp).toNat
  bv_omega

theorem childValid (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (hk : z.kind = 6) (fr : Frame e a s.mem)
    (live : s.ms = none) (pc : s.rip = target e) (df : s.flags.df = false)
    (rsp : s.regs.get .rsp = slot e 96) (ra : s.mem.readSize .q (slot e 96) = e.base+addr 72)
    (idx : s.regs.get .rdi = addr a.index) (ptr : s.regs.get .rsi = addr p)
    (out : s.regs.get .rdx = addr a.out) :
    ProduceInSlashing.admitted (nested e s) s.mem.read (child a p z) := by
  let d := child a p z
  have ent := (cur.invoke he (fr.input ha he) hk).1
  have slotEq := slotNat ha
  have align := ha.2.aligned
  have room := ha.2.stackFits.2
  change (sp e).toNat % 16 = 8 at align
  change (sp e).toNat + 8 ≤ 2^64 at room
  have sub (q : Val) (hq : stack (nested e s) q) : stack e q := by
    change (q - (s.regs.get .rsp + 8#64 - 8#64)).toNat < 8 at hq
    rw [rsp] at hq
    unfold stack stackLow
    rw [ha.1.bound]
    unfold slot sp at hq
    bv_omega
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,True.intro,innerLoaded ha fr,live,?_,fun _ => rfl,
    by change 3 ≤ 6;decide,?_,?_,df,?_,?_,?_,?_,?_,ha.1.perm,?_,?_,?_⟩
  · change s.rip = target e + 0#64;rw [pc,BitVec.add_zero]
  · intro n hn
    change n ∈ Lantern.Reference.ProduceInSlashing.argsList d at hn
    simp only [Lantern.Reference.ProduceInSlashing.argsList,List.mem_cons,List.not_mem_nil,or_false] at hn
    have fit : Fits d.record (Lantern.Reference.ProduceInSlashing.extent d) := ent.recordFit
    have pos : 0 < Lantern.Reference.ProduceInSlashing.extent d := by
      unfold Lantern.Reference.ProduceInSlashing.extent;omega
    have i : Fits d.index 8 := ent.indexFit
    have o : Fits d.out 8 := ent.outFits
    unfold Fits at *
    omega
  · intro j hj
    change j < 3 at hj
    match j with
    | 0 => exact idx
    | 1 => exact ptr
    | 2 => exact out
  · change (s.regs.get .rsp).toNat % 16 = 8
    rw [rsp];omega
  · change 8 ≤ (s.regs.get .rsp).toNat+8 ∧ (s.regs.get .rsp).toNat+8 ≤ 2^64
    rw [rsp];omega
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [rsp,ra];exact ((loadBytes ha).2 ⟨72,by decide⟩).1
  · intro q hq
    have st := sub q hq
    exact ⟨fun h => (ha.1.apart _ h).1 st,fun h => (ha.2.stackApart q st).2.1 (cur.covers he hk h),
      (ha.2.stackApart q st).2.2⟩
  · exact fun q hw h => (ha.1.apart q h).2 hw
  · exact fun q h => ha.2.stackPerm q (sub q h)
  · exact fun q h => ha.2.readPerm q (cur.covers he hk h)
  · exact ha.2.writePerm

end Lantern.X86_64.ProduceSlashed
