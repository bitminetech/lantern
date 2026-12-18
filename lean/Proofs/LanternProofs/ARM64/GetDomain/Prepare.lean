import LanternProofs.ARM64.GetDomain.Steps

namespace Lantern.ARM64.GetDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (platform field addImm byteIn)
open Lantern.Reference.ForkDataRoot (Wrote)

def ticks (a : Args) : List Tick :=
  [(0,rd a.epoch 8),(1,rd (a.state+64) 8),(2,[]),(3,[]),(4,[]),
   (5,[]),(6,[]),(7,[]),(8,[]),(9,[])]

structure Transfer (e : Env) (m : Reference.Memory) (a : Args) (t : State) : Prop where
  path : Segment e e.state t (ticks a)
  pc : t.pc = ComputeDomain.startPC e
  running : t.status = .Running
  sp : t.sp = e.state.sp
  fp : platform t = platform e.state
  saved : ∀ j, 3 ≤ j → j ≤ 30 → (j < 9 ∨ 12 < j) → get t j = get e.state j
  mem : t.mem = e.state.mem
  kind : get t 0 = addr a.kind
  version : get t 1 = addr (selected m a)
  genesis : get t 2 = addr (a.state+16)

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, Transfer e m a t := by
  have pc : e.state.pc = atPC e 0 := by
    rw [ha.2.pc,ha.1.offset,atPC,startPC,Nat.mul_zero,show addr 0 = 0#64 from rfl,BitVec.add_zero]
  have h0 : Ready e 0 e.state :=
    ⟨pc,ha.2.running,rfl,rfl,fun _ _ _ _ => rfl,rfl⟩
  have x : get e.state 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have y : get e.state 1 = addr a.kind := ha.2.argRegs 1 (by simp [argsList])
  have z : get e.state 2 = addr a.epoch := ha.2.argRegs 2 (by simp [argsList])
  have mem : e.state.mem.read8 = m := funext ha.2.memory
  obtain ⟨s1,h1,w0,v0,k0,_⟩ := readAt ha h0 (by decide) 9 2 0 (by decide) rfl
    he.epochFit (fun _ h => .inr (.inl h))
    (by rw [z,show addr 0 = 0#64 from rfl,BitVec.add_zero]) (u64At m a.epoch) (by rw [mem])
  obtain ⟨s2,h2,w1,v1,k1,_⟩ := readAt ha h1 (by decide) 10 0 64 (by decide) rfl
    he.forkFit (fun _ h => he.forkReadable h)
    (by rw [k0 0 (by decide) (by decide),x,← BitVec.ofNat_add])
    (u64At m (a.state+64)) (by rw [h1.mem,mem])
  obtain ⟨s3,h3,w2,v2,k2,_⟩ := register ha h2 (by decide)
    (op := immOp .ADD 11 0 56) rfl rfl rfl 11 (by decide) _
    (addImm e.prog s2 11 0 56) [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  obtain ⟨s4,h4,w3,v3,k3,_⟩ := register ha h3 (by decide)
    (op := immOp .ADD 12 0 60) rfl rfl rfl 12 (by decide) _
    (addImm e.prog s3 12 0 60) [] (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)

  let s5 := flags s4
  have h5 : Ready e 5 s5 :=
    ⟨forward (s := s4.setPState _) h4.pc,h4.running,h4.sp,h4.fp,h4.saved,h4.mem⟩
  have w4 := one ha h4 (by decide) (op := regOp .SUBS .xzr (r 9) (r 10)) rfl rfl rfl
    (cmpStep e.prog s4 9 10) [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have k4 (j : Nat) : get s5 j = get s4 j := rfl
  obtain ⟨s6,h6,w5,v5,k5,_⟩ := register ha h5 (by decide)
    (op := choose) rfl rfl rfl 11 (by decide) _
    (selectStep e.prog s4) [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  obtain ⟨s7,h7,w6,v6,k6,_⟩ := register ha h6 (by decide)
    (op := immOp .ADD 2 0 16) rfl rfl rfl 2 (by decide) _
    (addImm e.prog s6 2 0 16) [] (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  obtain ⟨s8,h8,w7,v7,k7,_⟩ := register ha h7 (by decide)
    (op := mv 0 1) rfl rfl rfl 0 (by decide) _
    (ComputeDomain.move e.prog s7 0 1) [] (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  obtain ⟨s9,h9,w8,v8,k8,_⟩ := register ha h8 (by decide)
    (op := mv 1 11) rfl rfl rfl 1 (by decide) _
    (ComputeDomain.move e.prog s8 1 11) [] (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)

  have br : e.prog.evalInst (.b (-132)) s9 = s9.setPC (s9.pc + (-132#64)) := rfl
  have w9 := one ha h9 (by decide) (op := .b (-132)) rfl rfl rfl br []
    (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  have pc' : s9.pc + (-132#64) = ComputeDomain.startPC e := by
    rw [h9.pc,atPC,startPC,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  rw [pc'] at w9
  refine ⟨s9.setPC (ComputeDomain.startPC e),?_,rfl,h9.running,h9.sp,h9.fp,h9.saved,h9.mem,?_,?_,?_⟩
  · exact w0.join (w1.join (w2.join (w3.join (w4.join (w5.join (w6.join (w7.join (w8.join w9))))))))
  · change get s9 0 = _
    rw [k8 0 (by decide) (by decide),v7,k6 1 (by decide) (by decide),k5 1 (by decide) (by decide),k4 1,k3 1 (by decide) (by decide),k2 1 (by decide) (by decide),k1 1 (by decide) (by decide),k0 1 (by decide) (by decide),y]
  · change get s9 1 = _
    rw [v8,k7 11 (by decide) (by decide),k6 11 (by decide) (by decide),v5,k3 9 (by decide) (by decide),k2 9 (by decide) (by decide),k1 9 (by decide) (by decide),v0,
      k3 10 (by decide) (by decide),k2 10 (by decide) (by decide),v1,k3 11 (by decide) (by decide),v2,v3,
      k2 0 (by decide) (by decide),k1 0 (by decide) (by decide),k0 0 (by decide) (by decide),x,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _),
      Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _),selected]
    split <;> rw [addr,addr,BitVec.ofNat_add] <;> rfl
  · change get s9 2 = _
    rw [k8 2 (by decide) (by decide),k7 2 (by decide) (by decide),v6,k5 0 (by decide) (by decide),k4 0,k3 0 (by decide) (by decide),k2 0 (by decide) (by decide),k1 0 (by decide) (by decide),k0 0 (by decide) (by decide),x,addr,addr,BitVec.ofNat_add]
    rfl

end Lantern.ARM64.GetDomain
