import LanternProofs.RISCV64.ShuffledIndex.Resume
import LanternProofs.RISCV64.ShuffledIndex.Stage37

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open EthLib.Consensus.Shuffle
def bucketEvents (e : Env) (l : List Event) := (prepareEvents e 200 ++ setupEvents e 216) ++ l

theorem bucketCall {x : Nat} (ha : admitted e m a) (h : Round e m a u s 200 x j)
    (hj : j < 256) (hp : p < 2^40) (msg : s.reg 5 = addr (packed j p)) :
    ∃ v t f l, HashRun e a 37 v t f l ∧ Round e m a f.sail f.cpu 232 x j ∧
      Segment e u s f.sail f.cpu (bucketEvents e l) ∧ seedAt f.cpu.mem (low e+40) = bucketBits (seedAt m a.seed) j (p/256) ∧
      f.cpu.reg 20 = s.reg 20 ∧ f.cpu.reg 22 = s.reg 22 := by
  obtain ⟨w,r,prep,pre,held,first,last,len⟩ := prepare37 ha h msg (packFits hj hp)
  obtain ⟨v,t,call,cpu,mem,keep⟩ := setup37 ha prep.toReady first
  have orig : Original e m t.mem := mem.symm ▸ prep.original
  have seed : seedAt t.mem (low e) = seedAt m a.seed := mem.symm ▸ prep.seed
  rw [← mem] at last len
  obtain ⟨f,l,hash⟩ := call.run ha orig len (by decide)
  obtain ⟨ret,regs,path⟩ := hash.resume ha prep keep mem
  exact ⟨_,_,_,_,hash,ret,(pre.join cpu).join path,
    bucketValue (f := f.cpu.mem) (j := (f.cpu.reg 10).toNat) seed hj last len hash.result.result,
    (regs _ (by decide)).trans (held _ (by decide)),(regs _ (by decide)).trans (held _ (by decide))⟩

end Lantern.Proofs.RISCV64.ShuffledIndex
