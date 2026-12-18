import LanternProofs.RISCV64.StateCacheInit.Check
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheInit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def writes (e : Env) (a : Args) := [rd e 42 a.validators,rwEvent e 46 true (a.cache+8),
  rwEvent e 50 true (a.cache+16),quiet e 54,quiet e 58,quiet e 62,quiet e 66,quiet e 68]

theorem fill (ha : admitted e m a) (he : Entry m a) (h42 : Live e a 42 u s)
    (ok : a.need ≤ a.room) (idx : s.reg 10 = addr a.validators) (ptr : s.reg 11 = addr a.cache)
    (cache : ∀ q, Writable a q → s.mem q = m q) :
    ∃ v t, Live e a 72 v t ∧ Segment e u s v t (writes e a) ∧ Prepared m a t.mem ∧
      t.reg 1 = e.base + addr 68 ∧ t.reg 10 = addr a.validators ∧ t.reg 11 = addr a.table ∧
      t.reg 12 = slot e 16 ∧ t.reg 13 = addr (a.cache+24) := by
  have fit : Fits a.validators 8 := he.input.countFit
  have same : Lantern.Reference.SrLayout.Preserves m s.mem a.validators 8 := by
    intro q w
    have r : StateCacheSize.Readable a.seed q := Or.inl w
    exact (h42.memory.outside q (fun g => (ha.2.1.stackApart _ g).2.1 (.inl r))
      (he.inputApart r)).trans (ha.2.1.memory q)
  have can := bytePermissions (canRead:=e.canRead) (a:=addr a.validators) (n:=8)
    (fun _ hj => ha.2.1.readPerm _ (.inl (he.input.countWord.byte hj)))
  obtain ⟨u46,s46,h46,w42,cnt,k42,m42⟩ := loadWord h42 (by decide) (by decide) 10 0
    (width42 _) (decode42 _ _ h42.ready.board) (by rw [idx];exact BitVec.add_zero _)
    ha.2.2.2.1 (addrAligned fit he.input.countAligned) can (addr a.count)
    (readWord fit ((same.word fit).trans he.input.countEq))
  have al : a.cache%8 = 0 := he.input.sizeAligned
  obtain ⟨u50,s50,h50,w46,k46,m46⟩ := storeWord (p:=a.cache+8) ha he ok h46 (by decide) (by decide)
    5 8 (width46 _) (decode46 _ _ h46.ready.board)
    (by rw [k42 _ (by decide),ptr];exact Lantern.Reference.SrLayout.addrPlus _ 8)
    (by omega) (by omega) (by omega) a.count cnt
  obtain ⟨u54,s54,h54,w50,k50,m50⟩ := storeWord (p:=a.cache+16) ha he ok h50 (by decide) (by decide)
    0 16 (width50 _) (decode50 _ _ h50.ready.board)
    (by rw [k46,k42 _ (by decide),ptr];exact Lantern.Reference.SrLayout.addrPlus _ 16)
    (by omega) (by omega) (by omega) 0 (by exact (Option.some.inj (h50.ready.agree.regs.gprs 0).symm))
  let d := reloc e.base a
  obtain ⟨u58,s58,h58,w54,m54,v54,k54⟩ := advance h54 (d:=13) (by decide)
    (putStep h54.ready (by decide) (by decide) (wideAdd 24 11 13) (width54 _) (decode54 _ _ h54.ready.board)
      (lantern_store_size.retireAddi _ _ h54.ready.agree h54.ready.board 13 11 24) rfl rfl 13 (s54.reg 11+addr 24) rfl rfl)
  obtain ⟨u62,s62,h62,w58,m58,v58,k58⟩ := advance h58 (d:=11) (by decide)
    (putStep h58.ready (by decide) (by decide) (tablePC d.hi2) (wide58 _) (decode58 _ _ h58.ready.board)
      (retireUpper _ _ h58.ready.agree h58.ready.board _) rfl rfl 11 (s58.pc + (d.hi2.append (0#12)).signExtend 64) rfl rfl)
  obtain ⟨u66,s66,h66,w62,m62,v62,k62⟩ := advance h62 (d:=11) (by decide)
    (putStep h62.ready (by decide) (by decide) (wideAdd d.lo2 11 11) (wide62 _) (decode62 _ _ h62.ready.board)
      (retireLower _ _ h62.ready.agree h62.ready.board _) rfl rfl 11 (s62.reg 11 + d.lo2.signExtend 64) rfl rfl)
  obtain ⟨u68,s68,h68,w66,m66,v66,k66⟩ := advance h66 (d:=12) (by decide)
    (putShort h66.ready (by decide) (by decide) (point) (width66 _) (decode66 _ _ h66.ready.board)
      (retirePoint _ _ h66.ready.agree h66.ready.board) rfl rfl 12 (s66.reg 2 + 16) rfl rfl)
  obtain ⟨u72,s72,h72,w68,m68,v68,k68⟩ := advance h68 (d:=1) (by decide)
    (putStep h68.ready (by decide) (by decide) (auipcInst 0) (width68 _) (decode68 _ _ h68.ready.board)
      (lantern_zero_deltas.retireAuipc _ _ h68.ready.agree h68.ready.board _) rfl rfl 1 (s68.pc+0#64) rfl rfl)
  refine ⟨_,_,h72,(((((((w42.join w46).join w50).join w54).join w58).join w62).join w66).join w68),?_,?_,?_,?_,?_,?_⟩
  · rw [m68,m66,m62,m58,m54,m50,m46,m42]
    have := needBounds a
    have lim := he.roomFit
    unfold Fits at lim
    have fa : Fits (a.cache+8) 8 := by unfold Fits;omega
    have fb : Fits (a.cache+16) 8 := by unfold Fits;omega
    have count : a.count ≤ 2^40 := he.input.countBound
    constructor
    · have keep : Lantern.Reference.SrLayout.Preserves
          (store64Mem s.mem (addr (a.cache+8)) (addr a.count))
          (store64Mem (store64Mem s.mem (addr (a.cache+8)) (addr a.count)) (addr (a.cache+16)) (addr 0))
          (a.cache+8) 8 :=
        fun _ g => store64Mem_outside _ _ _ fb _ (by unfold Within at *;omega)
      rw [keep.word fa,u64At_store64Mem _ _ _ fa,Lantern.Reference.SrLayout.addrNat (by omega)]
    · exact u64At_store64Mem _ _ _ fb
    · intro q g w
      rw [store64Mem_outside _ _ _ fb _ (by unfold Within at *;omega),
        store64Mem_outside _ _ _ fa _ (by unfold Within at *;omega),cache q g]
  · rw [v68,BitVec.add_zero];exact h68.ready.pc
  · rw [k68 _ (by decide),k66 _ (by decide),k62 _ (by decide),k58 _ (by decide),
      k54 _ (by decide),k50,k46,k42 _ (by decide),idx]
  · rw [k68 _ (by decide),k66 _ (by decide),v62,v58,h58.ready.pc]
    exact ha.1.reach2
  · rw [k68 _ (by decide),v66,h66.sp];exact slotAddress e 16
  · rw [k68 _ (by decide),k66 _ (by decide),k62 _ (by decide),k58 _ (by decide),
      v54,k50,k46,k42 _ (by decide),ptr]
    exact Lantern.Reference.SrLayout.addrPlus _ 24

end Lantern.Proofs.RISCV64.StateCacheInit
