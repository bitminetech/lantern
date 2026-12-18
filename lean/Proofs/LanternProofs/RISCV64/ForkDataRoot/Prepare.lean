import LanternProofs.RISCV64.ForkDataRoot.Store
import LanternProofs.RISCV64.ForkDataRoot.Decode1
import LanternProofs.RISCV64.ForkDataRoot.Decode2
import LanternProofs.RISCV64.ForkDataRoot.Guard

noncomputable section
namespace Lantern.Proofs.RISCV64.ForkDataRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def fullTicks (a : Args) : List Tick :=
  [(0,rd a.work 8),
   (4,[]),
   (8,[]),
   (12,rd a.version 4),
   (16,wr (a.work+32) 8),
   (20,wr (a.work+40) 8),
   (24,wr (a.work+48) 8),
   (28,wr (a.work+56) 8),
   (32,rd (a.genesis+0) 4),
   (36,wr (a.work+64) 4),
   (40,rd (a.genesis+4) 4),
   (44,wr (a.work+68) 4),
   (48,rd (a.genesis+8) 4),
   (52,wr (a.work+72) 4),
   (56,rd (a.genesis+12) 4),
   (60,wr (a.work+76) 4),
   (64,rd (a.genesis+16) 4),
   (68,wr (a.work+80) 4),
   (72,rd (a.genesis+20) 4),
   (76,wr (a.work+84) 4),
   (80,rd (a.genesis+24) 4),
   (84,wr (a.work+88) 4),
   (88,rd (a.genesis+28) 4),
   (92,wr (a.work+92) 4),
   (96,[]),
   (100,wr (a.work+96) 8),
   (104,[]),
   (108,[]),
   (112,[]),
   (116,[])]

structure Transfer (e : Env) (m : Lantern.Reference.Memory) (a : Args) (v : SailMachine) (t : CPU)
    : Prop extends Live e m a v t where
  pc : t.pc = e.base
  first : t.reg 10 = addr (a.work+32)
  count : t.reg 11 = addr (a.work+96)
  header : t.reg 12 = addr (a.work+8)
  payload : Staged m t.mem a
  segment : Segment e e.sail e.cpu v t ((fullTicks a).map (observe e))

theorem prepare (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity) :
    ∃ v t, Transfer e m a v t := by
  obtain ⟨u12,s12,h12,w0,inputs,mem⟩ := guardRun (j := 12) he ha (by omega) (Or.inr rfl)
  have pre12 : Prefix m a 0 s12.mem := mem.symm ▸ Lantern.Reference.ForkDataRoot.start m a
  have g12 := inputs.genesis
  have b12 := inputs.work
  have ga := he.genesisAlign
  have wa := he.workAlign
  obtain ⟨u16,s16,h16,w12,r16⟩ := loadInput he ha space h12 (by decide) (by decide)
    10 0 (by decide) (decode12 _ h12.board) pre12 (by decide) a.version
    (by unfold Inside;omega) (he.versionAlign)
    (by rw [inputs.version];exact BitVec.add_zero _)
  have pre16 : Prefix m a 0 s16.mem := r16.mem.symm ▸ pre12
  have g16 := (r16.other 11 (by decide)).trans g12
  have b16 := (r16.other 12 (by decide)).trans b12
  obtain ⟨u20,s20,h20,w16,r20,store16⟩ := store8 he ha space h16 (by decide) (by decide)
    5 32 (by decide) (decode16 _ h16.board) (a.work+32)
    (by unfold Mutable;omega) (by omega) (by rw [b16];exact (BitVec.ofNat_add a.work 32).symm)
    (u32At m a.version) (by have : u32At m a.version < 2^32 := GetMaxPayloadGasLimit.readLE_lt _ _ 4;omega) r16.value
  have pre20 : Prefix m a 8 s20.mem := pre16.next he space (by decide) rfl store16 (first m a)
  have g20 := (r20 11).trans g16
  have b20 := (r20 12).trans b16
  obtain ⟨u24,s24,h24,w20,r24,store20⟩ := store8 he ha space h20 (by decide) (by decide)
    0 40 (by decide) (decode20 _ h20.board) (a.work+40)
    (by unfold Mutable;omega) (by omega) (by rw [b20];exact (BitVec.ofNat_add a.work 40).symm)
    (0) (by decide) rfl
  have pre24 : Prefix m a 16 s24.mem := pre20.next he space (by decide) rfl store20 (zeros (by decide) (by decide))
  have g24 := (r24 11).trans g20
  have b24 := (r24 12).trans b20
  obtain ⟨u28,s28,h28,w24,r28,store24⟩ := store8 he ha space h24 (by decide) (by decide)
    0 48 (by decide) (decode24 _ h24.board) (a.work+48)
    (by unfold Mutable;omega) (by omega) (by rw [b24];exact (BitVec.ofNat_add a.work 48).symm)
    (0) (by decide) rfl
  have pre28 : Prefix m a 24 s28.mem := pre24.next he space (by decide) rfl store24 (zeros (by decide) (by decide))
  have g28 := (r28 11).trans g24
  have b28 := (r28 12).trans b24
  obtain ⟨u32,s32,h32,w28,r32,store28⟩ := store8 he ha space h28 (by decide) (by decide)
    0 56 (by decide) (decode28 _ h28.board) (a.work+56)
    (by unfold Mutable;omega) (by omega) (by rw [b28];exact (BitVec.ofNat_add a.work 56).symm)
    (0) (by decide) rfl
  have pre32 : Prefix m a 32 s32.mem := pre28.next he space (by decide) rfl store28 (zeros (by decide) (by decide))
  have g32 := (r32 11).trans g28
  have b32 := (r32 12).trans b28
  obtain ⟨u36,s36,h36,w32,r36⟩ := loadInput he ha space h32 (by decide) (by decide)
    11 0 (by decide) (decode32 _ h32.board) pre32 (by decide) (a.genesis+0)
    (by unfold Inside;omega) (by omega)
    (by rw [g32];exact (BitVec.ofNat_add a.genesis 0).symm)
  have pre36 : Prefix m a 32 s36.mem := r36.mem.symm ▸ pre32
  have g36 := (r36.other 11 (by decide)).trans g32
  have b36 := (r36.other 12 (by decide)).trans b32
  obtain ⟨u40,s40,h40,w36,r40,store36⟩ := store4 he ha space h36 (by decide) (by decide)
    64 (by decide) (decode36 _ h36.board) (a.work+64)
    (by unfold Mutable;omega) (by omega) (by rw [b36];exact (BitVec.ofNat_add a.work 64).symm)
    (u32At m (a.genesis+0)) (GetMaxPayloadGasLimit.readLE_lt _ _ 4) r36.value
  have pre40 : Prefix m a 36 s40.mem := pre36.next he space (by decide) rfl store36 (genesisWord (by decide) rfl)
  have g40 := (r40 11).trans g36
  have b40 := (r40 12).trans b36
  obtain ⟨u44,s44,h44,w40,r44⟩ := loadInput he ha space h40 (by decide) (by decide)
    11 4 (by decide) (decode40 _ h40.board) pre40 (by decide) (a.genesis+4)
    (by unfold Inside;omega) (by omega)
    (by rw [g40];exact (BitVec.ofNat_add a.genesis 4).symm)
  have pre44 : Prefix m a 36 s44.mem := r44.mem.symm ▸ pre40
  have g44 := (r44.other 11 (by decide)).trans g40
  have b44 := (r44.other 12 (by decide)).trans b40
  obtain ⟨u48,s48,h48,w44,r48,store44⟩ := store4 he ha space h44 (by decide) (by decide)
    68 (by decide) (decode44 _ h44.board) (a.work+68)
    (by unfold Mutable;omega) (by omega) (by rw [b44];exact (BitVec.ofNat_add a.work 68).symm)
    (u32At m (a.genesis+4)) (GetMaxPayloadGasLimit.readLE_lt _ _ 4) r44.value
  have pre48 : Prefix m a 40 s48.mem := pre44.next he space (by decide) rfl store44 (genesisWord (by decide) rfl)
  have g48 := (r48 11).trans g44
  have b48 := (r48 12).trans b44
  obtain ⟨u52,s52,h52,w48,r52⟩ := loadInput he ha space h48 (by decide) (by decide)
    11 8 (by decide) (decode48 _ h48.board) pre48 (by decide) (a.genesis+8)
    (by unfold Inside;omega) (by omega)
    (by rw [g48];exact (BitVec.ofNat_add a.genesis 8).symm)
  have pre52 : Prefix m a 40 s52.mem := r52.mem.symm ▸ pre48
  have g52 := (r52.other 11 (by decide)).trans g48
  have b52 := (r52.other 12 (by decide)).trans b48
  obtain ⟨u56,s56,h56,w52,r56,store52⟩ := store4 he ha space h52 (by decide) (by decide)
    72 (by decide) (decode52 _ h52.board) (a.work+72)
    (by unfold Mutable;omega) (by omega) (by rw [b52];exact (BitVec.ofNat_add a.work 72).symm)
    (u32At m (a.genesis+8)) (GetMaxPayloadGasLimit.readLE_lt _ _ 4) r52.value
  have pre56 : Prefix m a 44 s56.mem := pre52.next he space (by decide) rfl store52 (genesisWord (by decide) rfl)
  have g56 := (r56 11).trans g52
  have b56 := (r56 12).trans b52
  obtain ⟨u60,s60,h60,w56,r60⟩ := loadInput he ha space h56 (by decide) (by decide)
    11 12 (by decide) (decode56 _ h56.board) pre56 (by decide) (a.genesis+12)
    (by unfold Inside;omega) (by omega)
    (by rw [g56];exact (BitVec.ofNat_add a.genesis 12).symm)
  have pre60 : Prefix m a 44 s60.mem := r60.mem.symm ▸ pre56
  have g60 := (r60.other 11 (by decide)).trans g56
  have b60 := (r60.other 12 (by decide)).trans b56
  obtain ⟨u64,s64,h64,w60,r64,store60⟩ := store4 he ha space h60 (by decide) (by decide)
    76 (by decide) (decode60 _ h60.board) (a.work+76)
    (by unfold Mutable;omega) (by omega) (by rw [b60];exact (BitVec.ofNat_add a.work 76).symm)
    (u32At m (a.genesis+12)) (GetMaxPayloadGasLimit.readLE_lt _ _ 4) r60.value
  have pre64 : Prefix m a 48 s64.mem := pre60.next he space (by decide) rfl store60 (genesisWord (by decide) rfl)
  have g64 := (r64 11).trans g60
  have b64 := (r64 12).trans b60
  obtain ⟨u68,s68,h68,w64,r68⟩ := loadInput he ha space h64 (by decide) (by decide)
    11 16 (by decide) (decode64 _ h64.board) pre64 (by decide) (a.genesis+16)
    (by unfold Inside;omega) (by omega)
    (by rw [g64];exact (BitVec.ofNat_add a.genesis 16).symm)
  have pre68 : Prefix m a 48 s68.mem := r68.mem.symm ▸ pre64
  have g68 := (r68.other 11 (by decide)).trans g64
  have b68 := (r68.other 12 (by decide)).trans b64
  obtain ⟨u72,s72,h72,w68,r72,store68⟩ := store4 he ha space h68 (by decide) (by decide)
    80 (by decide) (decode68 _ h68.board) (a.work+80)
    (by unfold Mutable;omega) (by omega) (by rw [b68];exact (BitVec.ofNat_add a.work 80).symm)
    (u32At m (a.genesis+16)) (GetMaxPayloadGasLimit.readLE_lt _ _ 4) r68.value
  have pre72 : Prefix m a 52 s72.mem := pre68.next he space (by decide) rfl store68 (genesisWord (by decide) rfl)
  have g72 := (r72 11).trans g68
  have b72 := (r72 12).trans b68
  obtain ⟨u76,s76,h76,w72,r76⟩ := loadInput he ha space h72 (by decide) (by decide)
    11 20 (by decide) (decode72 _ h72.board) pre72 (by decide) (a.genesis+20)
    (by unfold Inside;omega) (by omega)
    (by rw [g72];exact (BitVec.ofNat_add a.genesis 20).symm)
  have pre76 : Prefix m a 52 s76.mem := r76.mem.symm ▸ pre72
  have g76 := (r76.other 11 (by decide)).trans g72
  have b76 := (r76.other 12 (by decide)).trans b72
  obtain ⟨u80,s80,h80,w76,r80,store76⟩ := store4 he ha space h76 (by decide) (by decide)
    84 (by decide) (decode76 _ h76.board) (a.work+84)
    (by unfold Mutable;omega) (by omega) (by rw [b76];exact (BitVec.ofNat_add a.work 84).symm)
    (u32At m (a.genesis+20)) (GetMaxPayloadGasLimit.readLE_lt _ _ 4) r76.value
  have pre80 : Prefix m a 56 s80.mem := pre76.next he space (by decide) rfl store76 (genesisWord (by decide) rfl)
  have g80 := (r80 11).trans g76
  have b80 := (r80 12).trans b76
  obtain ⟨u84,s84,h84,w80,r84⟩ := loadInput he ha space h80 (by decide) (by decide)
    11 24 (by decide) (decode80 _ h80.board) pre80 (by decide) (a.genesis+24)
    (by unfold Inside;omega) (by omega)
    (by rw [g80];exact (BitVec.ofNat_add a.genesis 24).symm)
  have pre84 : Prefix m a 56 s84.mem := r84.mem.symm ▸ pre80
  have g84 := (r84.other 11 (by decide)).trans g80
  have b84 := (r84.other 12 (by decide)).trans b80
  obtain ⟨u88,s88,h88,w84,r88,store84⟩ := store4 he ha space h84 (by decide) (by decide)
    88 (by decide) (decode84 _ h84.board) (a.work+88)
    (by unfold Mutable;omega) (by omega) (by rw [b84];exact (BitVec.ofNat_add a.work 88).symm)
    (u32At m (a.genesis+24)) (GetMaxPayloadGasLimit.readLE_lt _ _ 4) r84.value
  have pre88 : Prefix m a 60 s88.mem := pre84.next he space (by decide) rfl store84 (genesisWord (by decide) rfl)
  have g88 := (r88 11).trans g84
  have b88 := (r88 12).trans b84
  obtain ⟨u92,s92,h92,w88,r92⟩ := loadInput he ha space h88 (by decide) (by decide)
    11 28 (by decide) (decode88 _ h88.board) pre88 (by decide) (a.genesis+28)
    (by unfold Inside;omega) (by omega)
    (by rw [g88];exact (BitVec.ofNat_add a.genesis 28).symm)
  have pre92 : Prefix m a 60 s92.mem := r92.mem.symm ▸ pre88
  have b92 := (r92.other 12 (by decide)).trans b88
  obtain ⟨u96,s96,h96,w92,r96,store92⟩ := store4 he ha space h92 (by decide) (by decide)
    92 (by decide) (decode92 _ h92.board) (a.work+92)
    (by unfold Mutable;omega) (by omega) (by rw [b92];exact (BitVec.ofNat_add a.work 92).symm)
    (u32At m (a.genesis+28)) (GetMaxPayloadGasLimit.readLE_lt _ _ 4) r92.value
  have pre96 : Prefix m a 64 s96.mem := pre92.next he space (by decide) rfl store92 (genesisWord (by decide) rfl)
  have b96 := (r96 12).trans b92
  obtain ⟨u100,s100,h100,w96,r100⟩ := writeReg h96 (by decide) (by decide)
    _ (by decide) (decode96 _ h96.board) (lantern_store_size.retireAddi _ _ h96.agree h96.board 5 0 64)
    rfl 5 (by decide) (64) (rfl) (ds := []) rfl
  have pre100 : Prefix m a 64 s100.mem := r100.mem.symm ▸ pre96
  have b100 := (r100.other 12 (by decide)).trans b96
  obtain ⟨u104,s104,h104,w100,r104,store100⟩ := store8 he ha space h100 (by decide) (by decide)
    5 96 (by decide) (decode100 _ h100.board) (a.work+96)
    (by unfold Mutable;omega) (by omega) (by rw [b100];exact (BitVec.ofNat_add a.work 96).symm)
    (64) (by decide) r100.value
  have st104 := pre100.finish he space store100
  have b104 := (r104 12).trans b100
  obtain ⟨u108,s108,h108,w104,r108⟩ := writeReg h104 (by decide) (by decide)
    _ (by decide) (decode104 _ h104.board) (lantern_store_size.retireAddi _ _ h104.agree h104.board 10 12 32)
    rfl 10 (by decide) (addr (a.work+32)) (by
      change cpuPut (cpuAdvance s104 4) 10 (s104.reg 12 + addr 32) = _
      rw [b104,← BitVec.ofNat_add]) (ds := []) rfl
  have st108 : Staged m s108.mem a := r108.mem.symm ▸ st104
  have b108 := (r108.other 12 (by decide)).trans b104
  obtain ⟨u112,s112,h112,w108,r112⟩ := writeReg h108 (by decide) (by decide)
    _ (by decide) (decode108 _ h108.board) (lantern_store_size.retireAddi _ _ h108.agree h108.board 11 12 96)
    rfl 11 (by decide) (addr (a.work+96)) (by
      change cpuPut (cpuAdvance s108 4) 11 (s108.reg 12 + addr 96) = _
      rw [b108,← BitVec.ofNat_add]) (ds := []) rfl
  have st112 : Staged m s112.mem a := r112.mem.symm ▸ st108
  have b112 := (r112.other 12 (by decide)).trans b108
  obtain ⟨u116,s116,h116,w112,r116⟩ := writeReg h112 (by decide) (by decide)
    _ (by decide) (decode112 _ h112.board) (lantern_store_size.retireAddi _ _ h112.agree h112.board 12 12 8)
    rfl 12 (by decide) (addr (a.work+8)) (by
      change cpuPut (cpuAdvance s112 4) 12 (s112.reg 12 + addr 8) = _
      rw [b112,← BitVec.ofNat_add]) (ds := []) rfl
  have st116 : Staged m s116.mem a := r116.mem.symm ▸ st112

  have rt : Retired u116 s116 (jump (-180)) :=
    ProduceInSlashing.retireJump _ _ h116.agree h116.board _ (by decide) (by
      rw [h116.pc,pcNat h116.code (by decide)]
      have := h116.code.aligned
      omega)
  have eq : cpuStep s116 (jump (-180)) = {s116 with pc := e.base} := by
    change {s116 with pc := s116.pc + (-180#21).signExtend 64} = _
    rw [h116.pc,start,BitVec.add_assoc,BitVec.add_assoc]
    exact congrArg (fun pc => {s116 with pc := pc}) (BitVec.add_zero e.base)
  obtain ⟨v,hv,w116⟩ := execute h116 (by decide) (by decide) _ (by decide)
    (decode116 _ h116.board) rt rfl eq h116.code h116.held h116.memory (ds := []) rfl
  exact ⟨_,_,hv,rfl,(r116.other 10 (by decide)).trans ((r112.other 10 (by decide)).trans r108.value),
    (r116.other 11 (by decide)).trans r112.value,r116.value,st116,
    w0.join (w12.join (w16.join (w20.join (w24.join (w28.join (w32.join (w36.join (w40.join (w44.join (w48.join (w52.join (w56.join (w60.join (w64.join (w68.join (w72.join (w76.join (w80.join (w84.join (w88.join (w92.join (w96.join (w100.join (w104.join (w108.join (w112.join (w116)))))))))))))))))))))))))))⟩

end Lantern.Proofs.RISCV64.ForkDataRoot
