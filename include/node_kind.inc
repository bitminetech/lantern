/* NODE_JSON order from lantern.inc. Each nonzero word is the backward
 * displacement from the directory base to a descriptor in descriptors.inc.
 * Requirements: docs/reference/node.md#function-lantern_node_type_of_kind. */
    .p2align 3
lantern_node_kind_offsets:
    .quad lantern_node_kind_offsets - lantern_type_SignedBeaconBlock
    .quad lantern_node_kind_offsets - lantern_type_BeaconState
    .quad lantern_node_kind_offsets - lantern_type_SignedVoluntaryExit
    .quad lantern_node_kind_offsets - lantern_type_ProposerSlashing
    .quad lantern_node_kind_offsets - lantern_type_AttesterSlashing
.if FORK >= FORK_CAPELLA
    .quad lantern_node_kind_offsets - lantern_type_SignedBLSToExecutionChange
.else
    .quad 0
.endif
    .quad lantern_node_kind_offsets - lantern_type_Attestation
.if FORK >= FORK_ELECTRA
    .quad lantern_node_kind_offsets - lantern_type_SingleAttestation
.else
    .quad 0
.endif
    .quad lantern_node_kind_offsets - lantern_type_Attestations
.if FORK <= FORK_FULU
.if FORK >= FORK_BELLATRIX
    .quad lantern_node_kind_offsets - lantern_type_SignedBlindedBeaconBlock
.else
    .quad lantern_node_kind_offsets - lantern_type_SignedBeaconBlock
.endif
.else
    .quad 0
.endif
.if FORK >= FORK_DENEB && FORK < FORK_FULU
    .quad lantern_node_kind_offsets - lantern_type_BlobSidecar
.else
    .quad 0
.endif
.if FORK >= FORK_FULU
    .quad lantern_node_kind_offsets - lantern_type_DataColumnSidecar
.else
    .quad 0
.endif
    .quad lantern_node_kind_offsets - lantern_type_SignedAggregateAndProof
.if FORK >= FORK_ALTAIR
    .quad lantern_node_kind_offsets - lantern_type_SyncCommitteeMessage
.else
    .quad 0
.endif
.if FORK >= FORK_ALTAIR
    .quad lantern_node_kind_offsets - lantern_type_SyncCommitteeContribution
.else
    .quad 0
.endif
.if FORK >= FORK_ALTAIR
    .quad lantern_node_kind_offsets - lantern_type_SignedContributionAndProof
.else
    .quad 0
.endif
    .quad lantern_node_kind_offsets - lantern_type_BeaconCommitteeSubscription
.if FORK >= FORK_ALTAIR
    .quad lantern_node_kind_offsets - lantern_type_SyncCommitteeSubscription
.else
    .quad 0
.endif
    .quad lantern_node_kind_offsets - lantern_type_ProposerPreparation
    .quad lantern_node_kind_offsets - lantern_type_BeaconBlock
.if FORK >= FORK_DENEB
    .quad lantern_node_kind_offsets - lantern_type_BlockContents
.else
    .quad 0
.endif
.if FORK >= FORK_ALTAIR
    .quad lantern_node_kind_offsets - lantern_type_LightClientBootstrap
.else
    .quad 0
.endif
.if FORK >= FORK_ALTAIR
    .quad lantern_node_kind_offsets - lantern_type_LightClientUpdate
.else
    .quad 0
.endif
.if FORK >= FORK_ALTAIR
    .quad lantern_node_kind_offsets - lantern_type_LightClientFinalityUpdate
.else
    .quad 0
.endif
.if FORK >= FORK_ALTAIR
    .quad lantern_node_kind_offsets - lantern_type_LightClientOptimisticUpdate
.else
    .quad 0
.endif
    .quad lantern_node_kind_offsets - lantern_type_SignedValidatorRegistrationV1
.if FORK <= FORK_FULU
.if FORK >= FORK_BELLATRIX
    .quad lantern_node_kind_offsets - lantern_type_BlindedBeaconBlock
.else
    .quad lantern_node_kind_offsets - lantern_type_BeaconBlock
.endif
.else
    .quad 0
.endif
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
    .quad lantern_node_kind_offsets - lantern_type_SignedBuilderBid
.else
    .quad 0
.endif
.if FORK >= FORK_GLOAS
    .quad lantern_node_kind_offsets - lantern_type_SignedExecutionPayloadEnvelope
.else
    .quad 0
.endif
.if FORK >= FORK_GLOAS
    .quad lantern_node_kind_offsets - lantern_type_PayloadAttestationMessage
.else
    .quad 0
.endif
.if FORK >= FORK_GLOAS
    .quad lantern_node_kind_offsets - lantern_type_PayloadAttestation
.else
    .quad 0
.endif
.if FORK >= FORK_GLOAS
    .quad lantern_node_kind_offsets - lantern_type_SignedExecutionPayloadBid
.else
    .quad 0
.endif
.if FORK >= FORK_GLOAS
    .quad lantern_node_kind_offsets - lantern_type_SignedProposerPreferences
.else
    .quad 0
.endif
.if FORK >= FORK_GLOAS
    .quad lantern_node_kind_offsets - lantern_type_ExecutionPayloadEnvelope
.else
    .quad 0
.endif
.if . - lantern_node_kind_offsets != 34 * 8
.error "wrong NODE_JSON directory size"
.endif
