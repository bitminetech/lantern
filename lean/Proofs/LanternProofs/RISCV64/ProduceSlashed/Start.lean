import LanternProofs.RISCV64.ProduceSlashed.Invoke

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

def initEvents (e : Env) (a : Args) :=
  prologue e ++ [quiet e 48,quiet e 52,rd e 56 a.length,quiet e 60]

theorem start (ha : admitted e m a) (he : Entry m a) :
    ∃ u s, Live e a 64 u s ∧ Core s a a.records a.draft ∧ Segment e e.sail e.cpu u s (initEvents e a) := by
  obtain ⟨_,s48,h48,orig,w0⟩ := enter ha
  have orig10 : s48.reg 10 = addr a.index :=
    (orig 10 (by decide)).trans (ha.2.1.argRegs 0 (by change 0 < 4;decide))
  have orig11 : s48.reg 11 = addr a.records :=
    (orig 11 (by decide)).trans (ha.2.1.argRegs 1 (by change 1 < 4;decide))
  have orig12 : s48.reg 12 = addr a.length :=
    (orig 12 (by decide)).trans (ha.2.1.argRegs 2 (by change 2 < 4;decide))
  have orig13 : s48.reg 13 = addr a.out :=
    (orig 13 (by decide)).trans (ha.2.1.argRegs 3 (by change 3 < 4;decide))
  obtain ⟨u52,s52,h52,w48,v52,k52,_⟩ := writeReg h48 (by decide) (by decide)
    (addi 9 10 0) (by decide) (decode48 _ h48.ready.board)
    (lantern_store_size.retireAddi _ _ h48.ready.agree h48.ready.board 9 10 0)
    rfl rfl 9 (by decide) (addr a.index) (by
      change cpuPut (cpuAdvance s48 4) 9 (s48.reg 10 + 0#64) = _
      rw [BitVec.add_zero,orig10]) rfl
  obtain ⟨u56,s56,h56,w52,v56,k56,_⟩ := writeReg h52 (by decide) (by decide)
    (addi 18 11 0) (by decide) (decode52 _ h52.ready.board)
    (lantern_store_size.retireAddi _ _ h52.ready.agree h52.ready.board 18 11 0)
    rfl rfl 18 (by decide) (addr a.records) (by
      change cpuPut (cpuAdvance s52 4) 18 (s52.reg 11 + 0#64) = _
      rw [BitVec.add_zero,k52 11 (by decide),orig11]) rfl
  obtain ⟨u60,s60,h60,w56,v60,k60,_⟩ := loadInput ha he h56
    (by decide) (by decide) 19 12 0 (by decide) (by decide) (decode56 _ h56.ready.board)
    (he.length) (by rw [k56 12 (by decide),k52 12 (by decide),orig12];exact BitVec.add_zero _) (used a.draft) (he.lengthEq)
  obtain ⟨u64,s64,h64,w60,v64,k64,_⟩ := writeReg h60 (by decide) (by decide)
    (addi 20 13 0) (by decide) (decode60 _ h60.ready.board)
    (lantern_store_size.retireAddi _ _ h60.ready.agree h60.ready.board 20 13 0)
    rfl rfl 20 (by decide) (addr a.out) (by
      change cpuPut (cpuAdvance s60 4) 20 (s60.reg 13 + 0#64) = _
      rw [BitVec.add_zero,k60 13 (by decide),k56 13 (by decide),k52 13 (by decide),orig13]) rfl
  exact ⟨_,_,h64,⟨(by rw [k64 9 (by decide),k60 9 (by decide),k56 9 (by decide),v52]),
    (by rw [k64 18 (by decide),k60 18 (by decide),v56]),
    (by rw [k64 19 (by decide),v60]),
    (by rw [v64])⟩,w0.join (((w48.join w52).join w56).join w60)⟩

def advanceEvents (e : Env) (p : Nat) :=
  [rd e 132 (p+8),quiet e 136,quiet e 140,quiet e 144,quiet e 148,quiet e 152]

theorem advance (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (h132 : Live e a 132 u s) (c : Core s a p (z::rs)) :
    ∃ v t, Live e a 64 v t ∧ Core t a (p+stride z) rs ∧ Segment e u s v t (advanceEvents e p) := by
  let s132 := s
  obtain ⟨u136,s136,h136,w132,v136,k136,_⟩ := loadInput ha he h132
    (by decide) (by decide) 5 18 8 (by decide) (by decide) (decode132 _ h132.ready.board)
    (cur.size he) (by rw [c.ptr];exact (BitVec.ofNat_add p 8).symm) (z.size) (cur.head.size)
  obtain ⟨u140,s140,h140,w136,v140,k140,_⟩ := writeReg h136 (by decide) (by decide)
    (addi 5 5 23) (by decide) (decode136 _ h136.ready.board)
    (lantern_store_size.retireAddi _ _ h136.ready.agree h136.ready.board 5 5 23)
    rfl rfl 5 (by decide) (addr z.size + 23) (by
      change cpuPut (cpuAdvance s136 4) 5 (s136.reg 5 + 23) = _
      rw [v136]) rfl
  obtain ⟨u144,s144,h144,w140,v144,k144,_⟩ := writeReg h140 (by decide) (by decide)
    (immediate 5 5 4088 .ANDI) (by decide) (decode140 _ h140.ready.board)
    (lantern_seen_size.retireAndi _ _ h140.ready.agree h140.ready.board 5 5 4088)
    rfl rfl 5 (by decide) (addr (stride z)) (by
      change cpuPut (cpuAdvance s140 4) 5 (s140.reg 5 &&& (-8#64)) = _
      rw [v140,stepSize]) rfl
  obtain ⟨u148,s148,h148,w144,v148,k148,_⟩ := writeReg h144 (by decide) (by decide)
    (alu 19 19 5 .SUB) (by decide) (decode144 _ h144.ready.board)
    (lantern_process_effective_balance_updates.retireSub _ _ h144.ready.agree h144.ready.board 19 19 5)
    rfl rfl 19 (by decide) (addr (used rs)) (by
      change cpuPut (cpuAdvance s144 4) 19 (s144.reg 19 - s144.reg 5) = _
      rw [k144 19 (by decide),k140 19 (by decide),k136 19 (by decide),c.rem,v144,remaining]) rfl
  obtain ⟨u152,s152,h152,w148,v152,k152,_⟩ := writeReg h148 (by decide) (by decide)
    (alu 18 18 5 .ADD) (by decide) (decode148 _ h148.ready.board)
    (lantern_store_size.retireAdd _ _ h148.ready.agree h148.ready.board 18 18 5)
    rfl rfl 18 (by decide) (addr (p+stride z)) (by
      change cpuPut (cpuAdvance s148 4) 18 (s148.reg 18 + s148.reg 5) = _
      rw [k148 18 (by decide),k144 18 (by decide),k140 18 (by decide),k136 18 (by decide),c.ptr,k148 5 (by decide),v144,← BitVec.ofNat_add]) rfl
  have dest152 : s152.pc + (-88 : Addr) = e.base + addr 64 := by rw [h152.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u64,s64,h64,w152,k64,_⟩ := jumpStep h152 (by decide) (by decide)
    (jump (-88)) (by decide) (decode152 _ h152.ready.board)
    (ProduceInSlashing.retireJump _ _ h152.ready.agree h152.ready.board (-88) (by decide) (h152.ready.even (by decide) (by decide)))
    64 rfl rfl (by
      change ({s152 with pc := s152.pc + (-88 : Addr)} : CPU) = _
      rw [dest152]) rfl
  exact ⟨_,_,h64,⟨(by rw [k64 9,k152 9 (by decide),k148 9 (by decide),k144 9 (by decide),k140 9 (by decide),k136 9 (by decide),c.idx]),
    (by rw [k64 18,v152]),
    (by rw [k64 19,k152 19 (by decide),v148]),
    (by rw [k64 20,k152 20 (by decide),k148 20 (by decide),k144 20 (by decide),k140 20 (by decide),k136 20 (by decide),c.out])⟩,(((((w132.join w136).join w140).join w144).join w148).join w152)⟩

end Lantern.Proofs.RISCV64.ProduceSlashed
