import LanternProofs.ARM64.ForkDataRoot.Guard

namespace Lantern.ARM64.ForkDataRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

def prepTicks (a : Args) : List Tick :=
  testTicks a ++ [(3,rd a.version 4),(4,wr (a.work+32)),(5,wr (a.work+40)),
    (6,wr (a.work+48)),(7,wr (a.work+56)),(8,rd (a.genesis+0) 8),(9,wr (a.work+64)),
    (10,rd (a.genesis+8) 8),(11,wr (a.work+72)),(12,rd (a.genesis+16) 8),(13,wr (a.work+80)),
    (14,rd (a.genesis+24) 8),(15,wr (a.work+88)),(16,[]),(17,wr (a.work+96)),(18,[]),(19,[]),
    (20,[])]
def fullTicks (a : Args) := prepTicks a ++ [(21,[])]

structure Transfer (e : Env) (m : Reference.Memory) (a : Args) (t : State) : Prop where
  path : Segment e e.state t (fullTicks a)
  payload : Staged m t.mem.read8 a
  pc : t.pc = e.base
  running : t.status = .Running
  sp : t.sp = e.state.sp
  fp : platform t = platform e.state
  saved : ∀ j, 3 ≤ j → j ≤ 30 → j ≠ 9 → get t j = get e.state j
  stable : Stable e t.mem
  first : get t 0 = addr (a.work+32)
  count : get t 1 = addr (a.work+96)
  header : get t 2 = addr (a.work+8)

private theorem Inputs.next (h : Inputs a s)
    (same : ∀ j, j < 31 → j ≠ 9 → get t j = get s j) : Inputs a t :=
  ⟨(same 0 (by decide) (by decide)).trans h.version,
   (same 1 (by decide) (by decide)).trans h.genesis,
   (same 2 (by decide) (by decide)).trans h.work⟩

private theorem Inputs.loc (h : Inputs a s) (d : Nat) : get s 2 + addr d = addr (a.work+d) := by
  rw [h.work,← BitVec.ofNat_add]

private theorem finish (ha : admitted e m a) (h : Ready e 21 s)
    (path : Segment e e.state s (prepTicks a)) (st : Staged m s.mem.read8 a)
    (x : get s 0 = addr (a.work+32)) (y : get s 1 = addr (a.work+96))
    (z : get s 2 = addr (a.work+8)) : ∃ t, Transfer e m a t := by
  have br : e.prog.evalInst (.b (-164)) s = s.setPC (s.pc + (-164#64)) := rfl
  have step := one ha h (by decide) (op := .b (-164)) rfl rfl rfl br []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have pc : s.pc + (-164#64) = e.base := by
    rw [h.pc,atPC,startPC,BitVec.add_assoc,BitVec.add_assoc]
    exact BitVec.add_zero _
  have path' := path.join step
  rw [pc] at path'
  exact ⟨s.setPC e.base,path',st,rfl,h.running,h.sp,h.fp,h.saved,h.stable,x,y,z⟩

set_option maxHeartbeats 4800000 in
theorem prepare (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity) :
    ∃ t, Transfer e m a t := by
  obtain ⟨s3,h3,w,inp3,m3⟩ := guardStep he ha
  rw [ite_eq_left space] at h3
  obtain ⟨s4,h4,w3,v4,k4,m4⟩ := readShort ha he h3 inp3.version m3
  have inp4 := inp3.next k4
  have prep4 : Prefix m a 0 s4.mem.read8 := by rw [m4,m3];exact start m a
  obtain ⟨s5,h5,w4,k5,store32⟩ := writeAt ha h4 (by decide) 9 2 32 rfl he space
    (p := a.work+32) (by unfold Mutable;omega) (inp4.loc _) (u32At m a.version) (Nat.lt_trans (show u32At m a.version < 2^32 from ComputeForkVersion.readLE_lt _ _ 4) (by decide)) v4
  have inp5 := inp4.next (fun l _ _ => k5 l)
  have prep5 : Prefix m a 8 s5.mem.read8 :=
    prep4.next he space (by decide) (by omega) store32 (first m a)
  obtain ⟨s6,h6,w5,k6,store40⟩ := writeAt ha h5 (by decide) 31 2 40 rfl he space
    (p := a.work+40) (by unfold Mutable;omega) (inp5.loc _) 0 (by decide) rfl
  have inp6 := inp5.next (fun l _ _ => k6 l)
  have prep6 : Prefix m a 16 s6.mem.read8 :=
    prep5.next he space (by decide) (by omega) store40 (zeros (by decide) (by decide))
  obtain ⟨s7,h7,w6,k7,store48⟩ := writeAt ha h6 (by decide) 31 2 48 rfl he space
    (p := a.work+48) (by unfold Mutable;omega) (inp6.loc _) 0 (by decide) rfl
  have inp7 := inp6.next (fun l _ _ => k7 l)
  have prep7 : Prefix m a 24 s7.mem.read8 :=
    prep6.next he space (by decide) (by omega) store48 (zeros (by decide) (by decide))
  obtain ⟨s8,h8,w7,k8,store56⟩ := writeAt ha h7 (by decide) 31 2 56 rfl he space
    (p := a.work+56) (by unfold Mutable;omega) (inp7.loc _) 0 (by decide) rfl
  have inp8 := inp7.next (fun l _ _ => k8 l)
  have prep8 : Prefix m a 32 s8.mem.read8 :=
    prep7.next he space (by decide) (by omega) store56 (zeros (by decide) (by decide))
  have g9 : Inside a (a.genesis+0) 8 := Or.inr (Or.inl (by omega))
  obtain ⟨s9,h9,w8,v9,k9,m9⟩ := readAt ha he h8 (by decide) 1 0 rfl g9
    (by rw [inp8.genesis,← BitVec.ofNat_add]) (u64At m (a.genesis+0))
    (prep8.input he space (by decide) g9)
  have inp9 := inp8.next k9
  have prep9 : Prefix m a 32 s9.mem.read8 := m9.symm ▸ prep8
  obtain ⟨s10,h10,w9,k10,store64⟩ := writeAt ha h9 (by decide) 9 2 64 rfl he space
    (p := a.work+64) (by unfold Mutable;omega) (inp9.loc _) (u64At m (a.genesis+0)) (ComputeForkVersion.u64At_lt _ _) v9
  have inp10 := inp9.next (fun l _ _ => k10 l)
  have prep10 : Prefix m a 40 s10.mem.read8 :=
    prep9.next he space (by decide) (by omega) store64 (genesisWord (by decide) rfl)
  have g11 : Inside a (a.genesis+8) 8 := Or.inr (Or.inl (by omega))
  obtain ⟨s11,h11,w10,v11,k11,m11⟩ := readAt ha he h10 (by decide) 1 8 rfl g11
    (by rw [inp10.genesis,← BitVec.ofNat_add]) (u64At m (a.genesis+8))
    (prep10.input he space (by decide) g11)
  have inp11 := inp10.next k11
  have prep11 : Prefix m a 40 s11.mem.read8 := m11.symm ▸ prep10
  obtain ⟨s12,h12,w11,k12,store72⟩ := writeAt ha h11 (by decide) 9 2 72 rfl he space
    (p := a.work+72) (by unfold Mutable;omega) (inp11.loc _) (u64At m (a.genesis+8)) (ComputeForkVersion.u64At_lt _ _) v11
  have inp12 := inp11.next (fun l _ _ => k12 l)
  have prep12 : Prefix m a 48 s12.mem.read8 :=
    prep11.next he space (by decide) (by omega) store72 (genesisWord (by decide) rfl)
  have g13 : Inside a (a.genesis+16) 8 := Or.inr (Or.inl (by omega))
  obtain ⟨s13,h13,w12,v13,k13,m13⟩ := readAt ha he h12 (by decide) 1 16 rfl g13
    (by rw [inp12.genesis,← BitVec.ofNat_add]) (u64At m (a.genesis+16))
    (prep12.input he space (by decide) g13)
  have inp13 := inp12.next k13
  have prep13 : Prefix m a 48 s13.mem.read8 := m13.symm ▸ prep12
  obtain ⟨s14,h14,w13,k14,store80⟩ := writeAt ha h13 (by decide) 9 2 80 rfl he space
    (p := a.work+80) (by unfold Mutable;omega) (inp13.loc _) (u64At m (a.genesis+16)) (ComputeForkVersion.u64At_lt _ _) v13
  have inp14 := inp13.next (fun l _ _ => k14 l)
  have prep14 : Prefix m a 56 s14.mem.read8 :=
    prep13.next he space (by decide) (by omega) store80 (genesisWord (by decide) rfl)
  have g15 : Inside a (a.genesis+24) 8 := Or.inr (Or.inl (by omega))
  obtain ⟨s15,h15,w14,v15,k15,m15⟩ := readAt ha he h14 (by decide) 1 24 rfl g15
    (by rw [inp14.genesis,← BitVec.ofNat_add]) (u64At m (a.genesis+24))
    (prep14.input he space (by decide) g15)
  have inp15 := inp14.next k15
  have prep15 : Prefix m a 56 s15.mem.read8 := m15.symm ▸ prep14
  obtain ⟨s16,h16,w15,k16,store88⟩ := writeAt ha h15 (by decide) 9 2 88 rfl he space
    (p := a.work+88) (by unfold Mutable;omega) (inp15.loc _) (u64At m (a.genesis+24)) (ComputeForkVersion.u64At_lt _ _) v15
  have inp16 := inp15.next (fun l _ _ => k16 l)
  have prep16 : Prefix m a 64 s16.mem.read8 :=
    prep15.next he space (by decide) (by omega) store88 (genesisWord (by decide) rfl)

  obtain ⟨s17,h17,w16,v17,k17,m17⟩ := register ha h16 (by decide)
    (op := movZ 9 64) rfl rfl rfl 9 (by decide) _ (movZStep ..) []
    (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have inp17 := inp16.next k17
  have prep17 : Prefix m a 64 s17.mem.read8 := m17.symm ▸ prep16
  obtain ⟨s18,h18,w17,k18,store96⟩ := writeAt ha h17 (by decide) 9 2 96 rfl he space
    (p := a.work+96) (by unfold Mutable;omega) (inp17.loc _) 64 (by decide) v17
  have inp18 := inp17.next (fun l _ _ => k18 l)
  have staged := prep17.finish he space store96
  obtain ⟨s19,h19,w18,v19,k19,m19⟩ := register ha h18 (by decide)
    (op := immOp .ADD 0 2 32) rfl rfl rfl 0 (by decide) _ (addImm ..) []
    (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩)
  obtain ⟨s20,h20,w19,v20,k20,m20⟩ := register ha h19 (by decide)
    (op := immOp .ADD 1 2 96) rfl rfl rfl 1 (by decide) _ (addImm ..) []
    (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  obtain ⟨s21,h21,w20,v21,k21,m21⟩ := register ha h20 (by decide)
    (op := immOp .ADD 2 2 8) rfl rfl rfl 2 (by decide) _ (addImm ..) []
    (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have work19 := k19 2 (by decide) (by decide)
  have work20 := k20 2 (by decide) (by decide)
  apply finish ha h21
  · exact w.join (w3.join (w4.join (w5.join (w6.join (w7.join (w8.join (w9.join (w10.join (w11.join (w12.join (w13.join (w14.join (w15.join (w16.join (w17.join (w18.join (w19.join (w20))))))))))))))))))
  · rw [m21,m20,m19]
    exact staged
  · rw [k21 0 (by decide) (by decide),k20 0 (by decide) (by decide),v19]
    exact inp18.loc 32
  · rw [k21 1 (by decide) (by decide),v20,work19]
    exact inp18.loc 96
  · rw [v21,work20,work19]
    exact inp18.loc 8

end Lantern.ARM64.ForkDataRoot
