import LanternProofs.RISCV64.lantern_node_size.Plan

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def afterLists (e : Env) (a : Args) (r : Room) (total : Nat) : RunPlan :=
  let roots := total + n r .dbRoots * 8
  rootsPlan e a (n r .dbRoots) total (productPlan e a r .dbSlots 478 104 roots
    (fixedPlan e a (roots + n r .dbSlots * 104)))

def afterCounts (e : Env) (a : Args) (r : Room) (total : Nat) : RunPlan :=
  let outbound := total + listBytes (n r .p2pOut)
  bytesPlan e a r .p2pOut 388 total
    (bytesPlan e a r .engineBytes 414 outbound (afterLists e a r (outbound + listBytes (n r .engineBytes))))

def countPlan (e : Env) (a : Args) (r : Room) (total : Nat) : RunPlan :=
  let t1 := total + n r .blocks * 248
  let t2 := t1 + n r .checkpoints * 48
  let t3 := t2 + n r .powBlocks * 96
  let t4 := t3 + n r .peers * 240
  let t5 := t4 + n r .messages * 96
  let t6 := t5 + n r .blobs * 72
  let t7 := t6 + n r .apiStreams * 720
  let t8 := t7 + n r .pool * 96
  let t9 := t8 + n r .proposers * 136
  let t10 := t9 + n r .eth1Blocks * 88
  let t11 := t10 + n r .eth1Deposits * 280
  productPlan e a r .blocks 80 248 total
    (productPlan e a r .checkpoints 108 48 t1
      (productPlan e a r .powBlocks 136 96 t2
        (productPlan e a r .peers 164 240 t3
          (productPlan e a r .messages 192 96 t4
            (productPlan e a r .blobs 220 72 t5
              (productPlan e a r .apiStreams 248 720 t6
                (productPlan e a r .pool 276 96 t7
                  (productPlan e a r .proposers 304 136 t8
                    (productPlan e a r .eth1Blocks 332 88 t9
                      (productPlan e a r .eth1Deposits 360 280 t10 (afterCounts e a r t11)))))))))))

def plan (e : Env) (a : Args) (r : Room) : RunPlan :=
  let requests := termSize r .requestBytes .streams 95
  let responses := termSize r .responseBytes .responses 39
  widthPlan e a r .requestBytes 0
    (variablePlan e a r .requestBytes .streams 12 95
      (widthPlan e a r .responseBytes 36
        (variablePlan e a r .responseBytes .responses 48 39
          (addPlan e a requests responses 72 (countPlan e a r (requests + responses))))))

theorem countReplay {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {path : List Event} (p : Point e 80 path) (total : Nat) (ht : total < 2^64)
    (hreg : p.cursor.s.reg 28 = addr total) (hin : p.cursor.s.reg 10 = addr a.room) :
    Conforms e a path (countPlan e a (decodeRoom m a.room) total) := by
  unfold countPlan
  apply conformsProduct ha he p (blocksSite e a) total ht hreg hin
  intro q1 b1 r1 g1
  apply conformsProduct ha he q1 (checkpointsSite e a) _ b1 r1 g1
  intro q2 b2 r2 g2
  apply conformsProduct ha he q2 (powBlocksSite e a) _ b2 r2 g2
  intro q3 b3 r3 g3
  apply conformsProduct ha he q3 (peersSite e a) _ b3 r3 g3
  intro q4 b4 r4 g4
  apply conformsProduct ha he q4 (messagesSite e a) _ b4 r4 g4
  intro q5 b5 r5 g5
  apply conformsProduct ha he q5 (blobsSite e a) _ b5 r5 g5
  intro q6 b6 r6 g6
  apply conformsProduct ha he q6 (apiStreamsSite e a) _ b6 r6 g6
  intro q7 b7 r7 g7
  apply conformsProduct ha he q7 (poolSite e a) _ b7 r7 g7
  intro q8 b8 r8 g8
  apply conformsProduct ha he q8 (proposersSite e a) _ b8 r8 g8
  intro q9 b9 r9 g9
  apply conformsProduct ha he q9 (eth1BlocksSite e a) _ b9 r9 g9
  intro q10 b10 r10 g10
  apply conformsProduct ha he q10 (eth1DepositsSite e a) _ b10 r10 g10
  intro q11 b11 r11 g11
  unfold afterCounts afterLists
  apply conformsBytes ha he q11 (outboundSite e a) _ b11 r11 g11
  intro q12 b12 r12 g12
  apply conformsBytes ha he q12 (engineSite e a) _ b12 r12 g12
  intro q13 b13 r13 g13
  apply conformsRoots ha he q13 _ b13 r13 g13
  intro q14 b14 r14 g14
  apply conformsProduct ha he q14 (dbSlotsSite e a) _ b14 r14 g14
  intro q15 b15 r15 _
  exact conformsFixed ha he q15 _ b15 r15

theorem replay {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a) :
    Conforms e a [] (plan e a (decodeRoom m a.room)) := by
  unfold plan
  have h : (enter e m a ha).cursor.s.reg 10 = addr a.room := ha.2.argRegs 0 (by simp [argsList])
  apply conformsWidth ha he (enter e m a ha) (requestSite e a) h
  intro request fit1 read1 _ arg1
  apply conformsVariable ha he request (streamsSite e a) arg1 fit1 read1
  intro streams fit2 count _ arg2
  apply conformsWidth ha he streams (responseSite e a) arg2
  intro response fit3 read2 saved arg3
  apply conformsVariable ha he response (responsesSite e a) arg3 fit3 read2
  intro amounts fit4 result main arg4
  have add : HalfSite 72 (cAdd 5 28) := ⟨by decide, by decide, by decide, by decide, decode72⟩
  apply conformsAdd ha amounts add responseSumSite _ _ fit2 fit4 result
    ((main (by decide)).trans (saved.trans count)) rfl rfl rfl
  intro rest fits reg arg
  exact countReplay ha he rest _ fits reg (arg.trans arg4)

end Lantern.Proofs.RISCV64.lantern_node_size
