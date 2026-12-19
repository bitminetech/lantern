import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Extra

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def beginqueueLog (e : Env) (a : Args) (_idx : Nat) : List Event := [
    quiet e 160,
    quiet e 164,
    quiet e 168,
    quiet e 172,
    rwEvent e 176 false (header a) 8,
    quiet e 180,
    rwEvent e 184 false (header a+8) 8]


theorem runBeginQueue (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginQueue idx))
    (orig : s.mem = m)
    (h : Ready e a.preset 160 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.config))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx)) :
    ∃ v t, Ready e a.preset 188 v t ∧
      Segment e u s v t (beginqueueLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.state+a.start+40*0) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (a.count-0) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (0) := by
  let s160 := s
  have h160 : Ready e a.preset 160 u s160 := h
  have k160 : Held e s160 := keep
  have b160 : s160.mem = s.mem := rfl
  have hi : idx < a.size := hp
  obtain ⟨u164,s164,h164,p160,z160⟩ := writeReg h160 (by decide) (by decide) (addi 17 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode160 a.preset _ h160.board) (lantern_store_size.retireAddi _ _ h160.agree h160.board 17 0 0) rfl 17 (by decide)
    (s160.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  have x160 : s164.reg 17 = addr (0) := by rw [z160.value,show s160.reg 0 = 0 from rfl];rfl
  have m160 := z160.mem
  have k164 := k160.put z160 (by unfold Guard;decide)
  have b164 : s164.mem = s.mem := by rw [m160]
  obtain ⟨u168,s168,h168,p164,z164⟩ := writeReg h164 (by decide) (by decide) (high 28 (if a.preset = .mainnet then 669 else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode164 a.preset _ h164.board) (lantern_validator_room.retireGpr h164.agree h164.board 4 _ 28 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 669 else 3) 28)) rfl 28 (by decide)
    ((((if a.preset = .mainnet then 669 else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  have x164 : s168.reg 28 = addr ((((if a.preset = .mainnet then 669 else 3) : BitVec 20).toNat * 4096)) := by rw [z164.value];generalize a.preset = pr;cases pr <;> rfl
  have m164 := z164.mem
  have k168 := k164.put z164 (by unfold Guard;decide)
  have b168 : s168.mem = s.mem := by rw [m164];exact b164
  obtain ⟨u172,s172,h172,p168,z168⟩ := writeReg h168 (by decide) (by decide) (addi 28 28 (if a.preset = .mainnet then 1808 else 3352))
    (by generalize a.preset = pr; cases pr <;> decide) (decode168 a.preset _ h168.board) (lantern_store_size.retireAddi _ _ h168.agree h168.board 28 28 (if a.preset = .mainnet then 1808 else 3352)) rfl 28 (by decide)
    (s168.reg 28 + ((if a.preset = .mainnet then 1808 else 3352) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have x168 : s172.reg 28 = addr (GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset) := by rw [z168.value,x164];generalize a.preset = pr;cases pr <;> rfl
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : s172.mem = s.mem := by rw [m168];exact b168
  obtain ⟨u176,s176,h176,p172,z172⟩ := writeReg h172 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode172 a.preset _ h172.board) (lantern_store_size.retireAdd _ _ h172.agree h172.board 28 10 28) rfl 28 (by decide)
    (s172.reg 10 + s172.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  have x172 : s176.reg 28 = addr (a.state+GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset) := by rw [z172.value,z168.other 10 (by decide),z164.other 10 (by decide),z160.other 10 (by decide),g10,x168];exact (plusAddr _ _ _ rfl)
  have m172 := z172.mem
  have k176 := k172.put z172 (by unfold Guard;decide)
  have b176 : s176.mem = s.mem := by rw [m172];exact b172
  obtain ⟨u180,s180,h180,p176,z176⟩ := load8 h176 (by decide) (by decide)
    11 (by decide) 28 0 (by generalize a.preset = pr; cases pr <;> decide) (decode176 a.preset _ h176.board) (header a) (headerSpan he).fit (headerSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((headerSpan he).rd q hq))
    (by rw [x172];exact plusAddr _ 0 _ rfl)
  have x176 : s180.reg 11 = addr (a.start) :=
    z176.value.trans (congrArg addr (show readLE s176.mem (header a) 8 = a.start from by rw [b176,orig];exact he.start))
  have m176 := z176.mem
  have k180 := k176.put z176 (by unfold Guard;decide)
  have b180 : s180.mem = s.mem := by rw [m176];exact b176
  obtain ⟨u184,s184,h184,p180,z180⟩ := writeReg h180 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode180 a.preset _ h180.board) (lantern_store_size.retireAdd _ _ h180.agree h180.board 11 10 11) rfl 11 (by decide)
    (s180.reg 10 + s180.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  have x180 : s184.reg 11 = addr (a.state+a.start) := by rw [z180.value,z176.other 10 (by decide),z172.other 10 (by decide),z168.other 10 (by decide),z164.other 10 (by decide),z160.other 10 (by decide),g10,x176];exact (plusAddr _ _ _ rfl)
  have m180 := z180.mem
  have k184 := k180.put z180 (by unfold Guard;decide)
  have b184 : s184.mem = s.mem := by rw [m180];exact b180
  obtain ⟨u188,s188,h188,p184,z184⟩ := load8 h184 (by decide) (by decide)
    13 (by decide) 28 8 (by generalize a.preset = pr; cases pr <;> decide) (decode184 a.preset _ h184.board) (header a+8) (countSpan he).fit (countSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((countSpan he).rd q hq))
    (by rw [z180.other 28 (by decide),z176.other 28 (by decide),x172];exact plusAddr _ 8 _ rfl)
  have x184 : s188.reg 13 = addr (a.count) :=
    z184.value.trans (congrArg addr (show readLE s184.mem (header a+8) 8 = a.count from by rw [b184,orig];exact he.count))
  have m184 := z184.mem
  have k188 := k184.put z184 (by unfold Guard;decide)
  have b188 : s188.mem = s.mem := by rw [m184];exact b184
  exact ⟨_,
    _,
    h188,
    ((((((p160.join p164).join p168).join p172).join p176).join p180).join p184),
    b188,
    k188,
    (by rw [z184.other 10 (by decide), z180.other 10 (by decide), z176.other 10 (by decide), z172.other 10 (by decide), z168.other 10 (by decide), z164.other 10 (by decide), z160.other 10 (by decide), g10]),
    (by rw [z184.other 11 (by decide),x180];rfl),
    (by rw [z184.other 12 (by decide), z180.other 12 (by decide), z176.other 12 (by decide), z172.other 12 (by decide), z168.other 12 (by decide), z164.other 12 (by decide), z160.other 12 (by decide), g12]),
    x184,
    (by rw [z184.other 14 (by decide), z180.other 14 (by decide), z176.other 14 (by decide), z172.other 14 (by decide), z168.other 14 (by decide), z164.other 14 (by decide), z160.other 14 (by decide), g14]),
    (by rw [z184.other 15 (by decide), z180.other 15 (by decide), z176.other 15 (by decide), z172.other 15 (by decide), z168.other 15 (by decide), z164.other 15 (by decide), z160.other 15 (by decide), g15]),
    (by rw [z184.other 16 (by decide), z180.other 16 (by decide), z176.other 16 (by decide), z172.other 16 (by decide), z168.other 16 (by decide), z164.other 16 (by decide), z160.other 16 (by decide), g16]),
    (by rw [z184.other 17 (by decide), z180.other 17 (by decide), z176.other 17 (by decide), z172.other 17 (by decide), z168.other 17 (by decide), z164.other 17 (by decide), x160])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
