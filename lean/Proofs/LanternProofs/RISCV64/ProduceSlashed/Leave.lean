import LanternProofs.RISCV64.ProduceSlashed.Loop

noncomputable section
namespace Lantern.Proofs.RISCV64.ProduceSlashed

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Record} {rs : List Record}

theorem reload (ha : admitted e m a) (n : Nat) (h : Live e a (176+4*n) u s) (hn : n < 11)
    (wide : isRVC (half (176+4*n)) = false)
    (dec : Dec32 u (176+4*n) (readAt (saveReg n) 2 (BitVec.ofNat 12 (8*n)))) :
    ∃ v t, Live e a (176+4*n+4) v t ∧ Segment e u s v t [pairEvent e (176+4*n) false n] ∧
      t.reg (saveReg n) = e.cpu.reg (saveReg n) ∧
      (∀ k, k ≠ saveReg n → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  let off := BitVec.ofNat 12 (8*n)
  have disp : off.signExtend 64 = addr (8*n) :=
    (show ∀ j : Fin 11, (BitVec.ofNat 12 (8*j.val)).signExtend 64 = addr (8*j.val) by decide) ⟨n,hn⟩
  have loc : s.reg 2 + off.signExtend 64 = slot e (8*n) := by rw [h.held.sp,disp,slotAddress]
  have geom := slotGeom (n := 8*n) ha (by omega) (by omega)
  have free : Free (saveReg n) := (show ∀ j : Fin 11, Free (saveReg j.val) by decide) ⟨n,hn⟩
  exact loadWord h (by omega) (by omega) (saveReg n) 2 off free wide dec (p := bottom e+8*n)
    loc geom.1 geom.2.1 geom.2.2 _ (h.memory.saved n hn)

def restoreEvents (e : Env) :=
  [pairEvent e 176 false 0,
   pairEvent e 180 false 1,
   pairEvent e 184 false 2,
   pairEvent e 188 false 3,
   pairEvent e 192 false 4,
   pairEvent e 196 false 5,
   pairEvent e 200 false 6,
   pairEvent e 204 false 7,
   pairEvent e 208 false 8,
   pairEvent e 212 false 9,
   pairEvent e 216 false 10,
   quiet e 220,row e 224 (e.cpu.reg 2) []]

theorem leave (ha : admitted e m a) (h176 : Live e a 176 u s) :
    ∃ f : Final, Walk e.canRead false u s f.sail f.cpu (restoreEvents e) ∧ Returned e f ∧
      SystemRegistersAgree u f.sail ∧ f.cpu.reg 10 = s.reg 10 ∧ f.cpu.mem = s.mem := by
  obtain ⟨u180,s180,h180,w176,v180,k180,m180⟩ := reload ha 0 h176 (by decide)
    (by decide) (decode176 _ h176.ready.board)
  obtain ⟨u184,s184,h184,w180,v184,k184,m184⟩ := reload ha 1 h180 (by decide)
    (by decide) (decode180 _ h180.ready.board)
  obtain ⟨u188,s188,h188,w184,v188,k188,m188⟩ := reload ha 2 h184 (by decide)
    (by decide) (decode184 _ h184.ready.board)
  obtain ⟨u192,s192,h192,w188,v192,k192,m192⟩ := reload ha 3 h188 (by decide)
    (by decide) (decode188 _ h188.ready.board)
  obtain ⟨u196,s196,h196,w192,v196,k196,m196⟩ := reload ha 4 h192 (by decide)
    (by decide) (decode192 _ h192.ready.board)
  obtain ⟨u200,s200,h200,w196,v200,k200,m200⟩ := reload ha 5 h196 (by decide)
    (by decide) (decode196 _ h196.ready.board)
  obtain ⟨u204,s204,h204,w200,v204,k204,m204⟩ := reload ha 6 h200 (by decide)
    (by decide) (decode200 _ h200.ready.board)
  obtain ⟨u208,s208,h208,w204,v208,k208,m208⟩ := reload ha 7 h204 (by decide)
    (by decide) (decode204 _ h204.ready.board)
  obtain ⟨u212,s212,h212,w208,v212,k212,m212⟩ := reload ha 8 h208 (by decide)
    (by decide) (decode208 _ h208.ready.board)
  obtain ⟨u216,s216,h216,w212,v216,k216,m216⟩ := reload ha 9 h212 (by decide)
    (by decide) (decode212 _ h212.ready.board)
  obtain ⟨u220,s220,h220,w216,v220,k220,m220⟩ := reload ha 10 h216 (by decide)
    (by decide) (decode216 _ h216.ready.board)
  have stackBack : s220.reg 2 + 96 = e.cpu.reg 2 := by
    rw [h220.held.sp,lowEq ha];bv_omega
  let s224 := cpuPut (cpuAdvance s220 4) 2 (e.cpu.reg 2)
  obtain ⟨u224,h224,w220⟩ := putStep h220.ready (by decide) (by decide)
    (addi 2 2 96) (by decide) (decode220 _ h220.ready.board)
    (lantern_store_size.retireAddi _ _ h220.ready.agree h220.ready.board 2 2 96)
    rfl rfl 2 (e.cpu.reg 2) (by
      change cpuPut (cpuAdvance s220 4) 2 (s220.reg 2 + 96) = _
      rw [stackBack]) rfl
  rw [h220.held.sp] at w220
  have sp : s224.reg 2 = e.cpu.reg 2 := putSelf _ _ _ _ (by decide)
  have k224 (d : Reg) (hd : d ≠ 2) : s224.reg d = s220.reg d := putOther _ _ _ _ _ hd
  have reg1 : s224.reg 1 = e.cpu.reg 1 := by
    rw [k224 1 (by decide),
        k220 1 (by decide),
        k216 1 (by decide),
        k212 1 (by decide),
        k208 1 (by decide),
        k204 1 (by decide),
        k200 1 (by decide),
        k196 1 (by decide),
        k192 1 (by decide),
        k188 1 (by decide),
        k184 1 (by decide)]
    exact v180
  have reg9 : s224.reg 9 = e.cpu.reg 9 := by
    rw [k224 9 (by decide),
        k220 9 (by decide),
        k216 9 (by decide),
        k212 9 (by decide),
        k208 9 (by decide),
        k204 9 (by decide),
        k200 9 (by decide),
        k196 9 (by decide),
        k192 9 (by decide),
        k188 9 (by decide)]
    exact v184
  have reg18 : s224.reg 18 = e.cpu.reg 18 := by
    rw [k224 18 (by decide),
        k220 18 (by decide),
        k216 18 (by decide),
        k212 18 (by decide),
        k208 18 (by decide),
        k204 18 (by decide),
        k200 18 (by decide),
        k196 18 (by decide),
        k192 18 (by decide)]
    exact v188
  have reg19 : s224.reg 19 = e.cpu.reg 19 := by
    rw [k224 19 (by decide),
        k220 19 (by decide),
        k216 19 (by decide),
        k212 19 (by decide),
        k208 19 (by decide),
        k204 19 (by decide),
        k200 19 (by decide),
        k196 19 (by decide)]
    exact v192
  have reg20 : s224.reg 20 = e.cpu.reg 20 := by
    rw [k224 20 (by decide),
        k220 20 (by decide),
        k216 20 (by decide),
        k212 20 (by decide),
        k208 20 (by decide),
        k204 20 (by decide),
        k200 20 (by decide)]
    exact v196
  have reg21 : s224.reg 21 = e.cpu.reg 21 := by
    rw [k224 21 (by decide),
        k220 21 (by decide),
        k216 21 (by decide),
        k212 21 (by decide),
        k208 21 (by decide),
        k204 21 (by decide)]
    exact v200
  have reg22 : s224.reg 22 = e.cpu.reg 22 := by
    rw [k224 22 (by decide),
        k220 22 (by decide),
        k216 22 (by decide),
        k212 22 (by decide),
        k208 22 (by decide)]
    exact v204
  have reg23 : s224.reg 23 = e.cpu.reg 23 := by
    rw [k224 23 (by decide),
        k220 23 (by decide),
        k216 23 (by decide),
        k212 23 (by decide)]
    exact v208
  have reg24 : s224.reg 24 = e.cpu.reg 24 := by
    rw [k224 24 (by decide),
        k220 24 (by decide),
        k216 24 (by decide)]
    exact v212
  have reg25 : s224.reg 25 = e.cpu.reg 25 := by
    rw [k224 25 (by decide),
        k220 25 (by decide)]
    exact v216
  have reg26 : s224.reg 26 = e.cpu.reg 26 := by
    rw [k224 26 (by decide)]
    exact v220
  have reg10 : s224.reg 10 = s.reg 10 := by
    rw [k224 10 (by decide),
        k220 10 (by decide),
        k216 10 (by decide),
        k212 10 (by decide),
        k208 10 (by decide),
        k204 10 (by decide),
        k200 10 (by decide),
        k196 10 (by decide),
        k192 10 (by decide),
        k188 10 (by decide),
        k184 10 (by decide),
        k180 10 (by decide)]
  have even : (s224.reg 1).toNat % 2 = 0 := by rw [reg1];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireEnd u224 s224 h224.agree h224.board even
  have step := step32 h224.agree h224.board h224.code 224 (by decide) (by decide) h224.pc
    return32 (by decide) (decode224 _ h224.board) rt
  let f : Final := ⟨v,cpuStep s224 return32⟩
  have tail : Walk e.canRead false u224 s224 f.sail f.cpu [row e 224 (e.cpu.reg 2) []] := by
    have ev : stepEvent false s224 return32 = row e 224 (e.cpu.reg 2) [] :=
      Event.mk.injEq .. |>.mpr ⟨h224.pc,sp,rfl,rfl⟩
    rw [← ev]
    exact .last rfl step rfl ag
  have seg := (((((((((((w176.join w180).join w184).join w188).join w192).join w196).join w200).join w204).join w208).join w212).join w216).join w220)
  refine ⟨f,seg.1 tail,⟨?_,?_⟩,seg.2.trans sys,reg10,?_⟩
  · change s224.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_store_size.evenMask _ even,reg1]
  · intro r hr
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sp
    · exact (k224 3 (by decide)).trans h220.held.gp
    · exact (k224 4 (by decide)).trans h220.held.tp
    · exact (k224 8 (by decide)).trans h220.held.fp
    · exact reg9
    · exact reg18
    · exact reg19
    · exact reg20
    · exact reg21
    · exact reg22
    · exact reg23
    · exact reg24
    · exact reg25
    · exact reg26
    · exact (k224 27 (by decide)).trans h220.held.last
  · change (cpuPut (cpuAdvance s220 4) 2 (e.cpu.reg 2)).mem = _
    rw [cpuPut_mem]
    change s220.mem = _
    rw [m220,m216,m212,m208,m204,m200,m196,m192,m188,m184,m180]

end Lantern.Proofs.RISCV64.ProduceSlashed
