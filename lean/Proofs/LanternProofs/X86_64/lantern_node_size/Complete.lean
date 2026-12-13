import LanternProofs.X86_64.lantern_node_size.End

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def afterLists (e : Env) (a : Args) (room : Room) (total : Nat) : RunPlan :=
  let afterRoots := total + n room .dbRoots * 8
  rootPlan e a (n room .dbRoots) total
    (productPlan e a room .dbSlots 104 459 4 2 2 afterRoots
      (fixedPlan e (afterRoots + n room .dbSlots * 104)))

def afterCounts (e : Env) (a : Args) (room : Room) (total : Nat) : RunPlan :=
  let network := total + listBytes (n room .p2pOut)
  let engine := network + listBytes (n room .engineBytes)
  listPlan e a room .p2pOut 385 total
    (listPlan e a room .engineBytes 404 network (afterLists e a room engine))

def bodyPlan (e : Env) (a : Args) (room : Room) (total : Nat) : RunPlan :=
  let t1 := total + n room .blocks * 248
  let t2 := t1 + n room .checkpoints * 48
  let t3 := t2 + n room .powBlocks * 96
  let t4 := t3 + n room .peers * 240
  let t5 := t4 + n room .messages * 96
  let t6 := t5 + n room .blobs * 72
  let t7 := t6 + n room .apiStreams * 720
  let t8 := t7 + n room .pool * 96
  let t9 := t8 + n room .proposers * 136
  let t10 := t9 + n room .eth1Blocks * 88
  let t11 := t10 + n room .eth1Deposits * 280
  productPlan e a room .blocks 248 94 3 6 6 total
    (productPlan e a room .checkpoints 48 120 4 6 6 t1
      (productPlan e a room .powBlocks 96 147 4 6 6 t2
        (productPlan e a room .peers 240 174 4 6 6 t3
          (productPlan e a room .messages 96 201 4 6 6 t4
            (productPlan e a room .blobs 72 228 4 6 6 t5
              (productPlan e a room .apiStreams 720 255 4 6 6 t6
                (productPlan e a room .pool 96 282 4 6 6 t7
                  (productPlan e a room .proposers 136 309 4 6 6 t8
                    (productPlan e a room .eth1Blocks 88 336 4 6 6 t9
                      (productPlan e a room .eth1Deposits 280 363 7 2 2 t10
                        (afterCounts e a room t11)))))))))))

def plan (e : Env) (a : Args) (room : Room) : RunPlan :=
  let streams := variableAmount room .requestBytes .streams 95
  let responses := variableAmount room .responseBytes .responses 39
  let sumNext := sumPlan e 85 6 streams responses (bodyPlan e a room (streams + responses))
  let resp := widthPlan e a room .responseBytes 41 7
    (variablePlan e a room .responseBytes .responses 39 61 7 sumNext)
  widthPlan e a room .requestBytes 0 4
    (variablePlan e a room .requestBytes .streams 95 17 4
      ⟨⟨startCommit e ++ resp.slice.trace, resp.slice.reads⟩, resp.value⟩)

theorem countedReplay {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {tr acs} (p : Point e 94 tr acs) (total : Nat) (ht : total < 2^64) (hr : p.state.regs.get .r8 = addr total) :
    Conforms e a tr acs (bodyPlan e a (decodeRoom m a.room) total) := by
  unfold bodyPlan
  apply conformsProduct ha he blocksPhase p total ht hr
  intro q1 b1 a1
  apply conformsProduct ha he checkpointsPhase q1 _ b1 a1
  intro q2 b2 a2
  apply conformsProduct ha he powBlocksPhase q2 _ b2 a2
  intro q3 b3 a3
  apply conformsProduct ha he peersPhase q3 _ b3 a3
  intro q4 b4 a4
  apply conformsProduct ha he messagesPhase q4 _ b4 a4
  intro q5 b5 a5
  apply conformsProduct ha he blobsPhase q5 _ b5 a5
  intro q6 b6 a6
  apply conformsProduct ha he apiStreamsPhase q6 _ b6 a6
  intro q7 b7 a7
  apply conformsProduct ha he poolPhase q7 _ b7 a7
  intro q8 b8 a8
  apply conformsProduct ha he proposersPhase q8 _ b8 a8
  intro q9 b9 a9
  apply conformsProduct ha he eth1BlocksPhase q9 _ b9 a9
  intro q10 b10 a10
  apply conformsProduct ha he eth1DepositsPhase q10 _ b10 a10
  intro q11 b11 a11

  unfold afterCounts afterLists
  apply listConforms ha he q11 outboundList _ b11 a11
  intro p12 b12 a12
  apply listConforms ha he p12 engineList _ b12 a12
  intro p13 b13 a13
  apply rootConforms ha he p13 _ b13 a13
  intro p14 b14 a14
  apply conformsProduct ha he dbSlotsPhase p14 _ b14 a14
  intro p15 b15 a15
  exact fixedConforms ha he p15 _ b15 a15

theorem replay {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a) :
    Conforms e a [] [] (plan e a (decodeRoom m a.room)) := by
  unfold plan
  apply widthConforms ha he (enter e m a ha) requestPhase
  intro rWidth widthGood widthVal _
  apply variableConforms ha he (raw := .requestBytes) rWidth variableStreams widthGood widthVal
  intro rProduct productGood productVal _
  apply prependPlain
  let new := copyRegister ha rProduct .r8 .rax (by decide) rfl (by decide)
  have htotal := (copyWrites ha rProduct .r8 .rax (by decide) rfl (by decide)).trans productVal
  apply widthConforms ha he new responsePhase
  intro sWidth widthGood widthVal accWidth
  apply variableConforms ha he (raw := .responseBytes) sWidth variableResponses widthGood widthVal
  intro sProduct productSane responseVal accProduct
  apply sumConforms ha (off := 85) (len := 6) sProduct _ _ productGood productSane
    (accProduct.trans (accWidth.trans htotal)) responseVal rfl rfl (by decide)
  intro q good reg
  exact countedReplay ha he q _ good reg

end Lantern.Proofs.X86_64.lantern_node_size
