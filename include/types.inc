/*
 * The SSZ types of one fork, from consensus-specs v1.7.0-beta.5 (36888ee):
 * each type of the fork TYPES_FORK (include/forks.inc) at its latest
 * definition in phase0 to that fork, under the names that SSZ_NAMES sets
 * (include/ssz_types.inc). Types come before the types that hold them. Needs
 * ssz.inc, ssz_types.inc, preset.inc, lantern.inc and forks.inc first. The
 * layout of each value is asm-ssz's Value; the field offsets that this file
 * sets, T_field, are offsets in such a value.
 *
 * Aliases of one layout share one name here: Slot, Epoch, Gwei,
 * ValidatorIndex, CommitteeIndex, WithdrawalIndex, BlobIndex, ColumnIndex,
 * RowIndex and SubnetID are Uint64; Root, Hash32, Domain and Bytes32 are
 * Bytes32; Version, DomainType and ForkDigest are Bytes4; ExecutionAddress
 * is Bytes20; BLSPubkey, KZGCommitment and KZGProof are Bytes48;
 * BLSSignature is Bytes96; ParticipationFlags is Uint8.
 */

/* ------------------------------------------------------------ Basic types */

SSZ_UINT Uint8, 1
SSZ_UINT Uint64, 8
SSZ_UINT Uint256, 32
SSZ_BOOLEAN Boolean
SSZ_BYTE_VECTOR Bytes4, 4
SSZ_BYTE_VECTOR Bytes20, 20
SSZ_BYTE_VECTOR Bytes32, 32
SSZ_BYTE_VECTOR Bytes48, 48
SSZ_BYTE_VECTOR Bytes96, 96

/* ------------------------------------------------------------ Byte and bit strings */

SSZ_BIT_VECTOR JustificationBits, JUSTIFICATION_BITS_LENGTH
SSZ_BIT_VECTOR Attnets, ATTESTATION_SUBNET_COUNT
.if TYPES_FORK >= FORK_GLOAS
SSZ_PROGRESSIVE_BIT_LIST AggregationBits
SSZ_BIT_VECTOR CommitteeBits, MAX_COMMITTEES_PER_SLOT
.elseif TYPES_FORK >= FORK_ELECTRA
SSZ_BIT_LIST AggregationBits, MAX_VALIDATORS_PER_COMMITTEE * MAX_COMMITTEES_PER_SLOT
SSZ_BIT_VECTOR CommitteeBits, MAX_COMMITTEES_PER_SLOT
.else
SSZ_BIT_LIST AggregationBits, MAX_VALIDATORS_PER_COMMITTEE
.endif
.if TYPES_FORK >= FORK_ALTAIR
SSZ_BIT_VECTOR SyncCommitteeBits, SYNC_COMMITTEE_SIZE
SSZ_BIT_VECTOR SyncSubcommitteeBits, SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT
SSZ_BIT_VECTOR Syncnets, SYNC_COMMITTEE_SUBNET_COUNT
.endif
.if TYPES_FORK >= FORK_BELLATRIX
SSZ_BYTE_VECTOR LogsBloom, BYTES_PER_LOGS_BLOOM
SSZ_BYTE_LIST ExtraData, MAX_EXTRA_DATA_BYTES
.if TYPES_FORK >= FORK_GLOAS
SSZ_PROGRESSIVE_LIST Transaction, Uint8
.else
SSZ_BYTE_LIST Transaction, MAX_BYTES_PER_TRANSACTION
.endif
.endif
.if TYPES_FORK >= FORK_DENEB
SSZ_BYTE_VECTOR Blob, BYTES_PER_FIELD_ELEMENT * FIELD_ELEMENTS_PER_BLOB
.endif
.if TYPES_FORK >= FORK_FULU
SSZ_BYTE_VECTOR Cell, BYTES_PER_FIELD_ELEMENT * FIELD_ELEMENTS_PER_CELL
.if TYPES_FORK >= FORK_GLOAS
SSZ_PROGRESSIVE_BIT_LIST CellsBitList
.else
SSZ_BIT_LIST CellsBitList, MAX_BLOB_COMMITMENTS_PER_BLOCK
.endif
.endif
.if TYPES_FORK >= FORK_GLOAS
SSZ_BIT_VECTOR ExecutionPayloadAvailability, SLOTS_PER_HISTORICAL_ROOT
SSZ_BIT_VECTOR PayloadTimelinessCommitteeBits, PTC_SIZE
SSZ_PROGRESSIVE_LIST BlockAccessList, Uint8
.endif

/* ------------------------------------------------------------ Vectors and lists of basic and byte types */

SSZ_VECTOR BlockRoots, Bytes32, SLOTS_PER_HISTORICAL_ROOT          /* also StateRoots */
SSZ_LIST HistoricalRoots, Bytes32, HISTORICAL_ROOTS_LIMIT
SSZ_VECTOR RandaoMixes, Bytes32, EPOCHS_PER_HISTORICAL_VECTOR
SSZ_VECTOR Slashings, Uint64, EPOCHS_PER_SLASHINGS_VECTOR
SSZ_LIST_EIP7688 Balances, Uint64, VALIDATOR_REGISTRY_LIMIT      /* also InactivityScores */
SSZ_VECTOR DepositProof, Bytes32, DEPOSIT_CONTRACT_TREE_DEPTH + 1
.if TYPES_FORK >= FORK_ELECTRA
SSZ_LIST_EIP7688 AttestingIndices, Uint64, MAX_VALIDATORS_PER_COMMITTEE * MAX_COMMITTEES_PER_SLOT
.else
SSZ_LIST AttestingIndices, Uint64, MAX_VALIDATORS_PER_COMMITTEE
.endif
.if TYPES_FORK >= FORK_ALTAIR
SSZ_LIST_EIP7688 EpochParticipation, Uint8, VALIDATOR_REGISTRY_LIMIT
SSZ_VECTOR SyncCommitteePubkeys, Bytes48, SYNC_COMMITTEE_SIZE
.endif
.if TYPES_FORK >= FORK_BELLATRIX
SSZ_LIST_EIP7688 Transactions, Transaction, MAX_TRANSACTIONS_PER_PAYLOAD
.endif
.if TYPES_FORK >= FORK_DENEB
SSZ_LIST_EIP7688 BlobKZGCommitments, Bytes48, MAX_BLOB_COMMITMENTS_PER_BLOCK  /* also KZGProofs */
SSZ_LIST VersionedHashes, Bytes32, MAX_BLOB_COMMITMENTS_PER_BLOCK
.endif
.if TYPES_FORK == FORK_DENEB || TYPES_FORK == FORK_ELECTRA
SSZ_VECTOR KZGCommitmentInclusionProof, Bytes32, KZG_COMMITMENT_INCLUSION_PROOF_DEPTH
.endif
.if TYPES_FORK >= FORK_FULU
SSZ_VECTOR ProposerLookahead, Uint64, (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH
SSZ_LIST_EIP7688 DataColumn, Cell, MAX_BLOB_COMMITMENTS_PER_BLOCK
SSZ_LIST DataColumnIndices, Uint64, NUMBER_OF_COLUMNS
.endif
.if TYPES_FORK == FORK_FULU
SSZ_VECTOR KZGCommitmentsInclusionProof, Bytes32, KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH
.endif
.if TYPES_FORK >= FORK_GLOAS
SSZ_VECTOR PayloadTimelinessCommittee, Uint64, PTC_SIZE
SSZ_LIST PayloadTimelinessCommitteeIndices, Uint64, PTC_SIZE
SSZ_VECTOR PayloadTimelinessCommitteeWindow, PayloadTimelinessCommittee, (MIN_SEED_LOOKAHEAD + 2) * SLOTS_PER_EPOCH
.endif

/* ------------------------------------------------------------ Containers of fixed size */

SSZ_CONTAINER Fork, 0
SSZ_FIELD Fork, previous_version, Bytes4
SSZ_FIELD Fork, current_version, Bytes4
SSZ_FIELD Fork, epoch, Uint64
SSZ_END Fork

SSZ_CONTAINER ForkData, 0
SSZ_FIELD ForkData, current_version, Bytes4
SSZ_FIELD ForkData, genesis_validators_root, Bytes32
SSZ_END ForkData

SSZ_CONTAINER Checkpoint, 0
SSZ_FIELD Checkpoint, epoch, Uint64
SSZ_FIELD Checkpoint, root, Bytes32
SSZ_END Checkpoint

SSZ_CONTAINER Validator, 0
SSZ_FIELD Validator, pubkey, Bytes48
SSZ_FIELD Validator, withdrawal_credentials, Bytes32
SSZ_FIELD Validator, effective_balance, Uint64
SSZ_FIELD Validator, slashed, Boolean
SSZ_FIELD Validator, activation_eligibility_epoch, Uint64
SSZ_FIELD Validator, activation_epoch, Uint64
SSZ_FIELD Validator, exit_epoch, Uint64
SSZ_FIELD Validator, withdrawable_epoch, Uint64
SSZ_END Validator

SSZ_CONTAINER AttestationData, 0
SSZ_FIELD AttestationData, slot, Uint64
SSZ_FIELD AttestationData, index, Uint64
SSZ_FIELD AttestationData, beacon_block_root, Bytes32
SSZ_FIELD AttestationData, source, Checkpoint
SSZ_FIELD AttestationData, target, Checkpoint
SSZ_END AttestationData

SSZ_CONTAINER Eth1Data, 0
SSZ_FIELD Eth1Data, deposit_root, Bytes32
SSZ_FIELD Eth1Data, deposit_count, Uint64
SSZ_FIELD Eth1Data, block_hash, Bytes32
SSZ_END Eth1Data

SSZ_CONTAINER DepositMessage, 0
SSZ_FIELD DepositMessage, pubkey, Bytes48
SSZ_FIELD DepositMessage, withdrawal_credentials, Bytes32
SSZ_FIELD DepositMessage, amount, Uint64
SSZ_END DepositMessage

SSZ_CONTAINER DepositData, 0
SSZ_FIELD DepositData, pubkey, Bytes48
SSZ_FIELD DepositData, withdrawal_credentials, Bytes32
SSZ_FIELD DepositData, amount, Uint64
SSZ_FIELD DepositData, signature, Bytes96
SSZ_END DepositData

SSZ_CONTAINER BeaconBlockHeader, 0
SSZ_FIELD BeaconBlockHeader, slot, Uint64
SSZ_FIELD BeaconBlockHeader, proposer_index, Uint64
SSZ_FIELD BeaconBlockHeader, parent_root, Bytes32
SSZ_FIELD BeaconBlockHeader, state_root, Bytes32
SSZ_FIELD BeaconBlockHeader, body_root, Bytes32
SSZ_END BeaconBlockHeader

SSZ_CONTAINER SignedBeaconBlockHeader, 0
SSZ_FIELD SignedBeaconBlockHeader, message, BeaconBlockHeader
SSZ_FIELD SignedBeaconBlockHeader, signature, Bytes96
SSZ_END SignedBeaconBlockHeader

SSZ_CONTAINER SigningData, 0
SSZ_FIELD SigningData, object_root, Bytes32
SSZ_FIELD SigningData, domain, Bytes32
SSZ_END SigningData

SSZ_CONTAINER ProposerSlashing, 0
SSZ_FIELD ProposerSlashing, signed_header_1, SignedBeaconBlockHeader
SSZ_FIELD ProposerSlashing, signed_header_2, SignedBeaconBlockHeader
SSZ_END ProposerSlashing

SSZ_CONTAINER Deposit, 0
SSZ_FIELD Deposit, proof, DepositProof
SSZ_FIELD Deposit, data, DepositData
SSZ_END Deposit

SSZ_CONTAINER VoluntaryExit, 0
SSZ_FIELD VoluntaryExit, epoch, Uint64
SSZ_FIELD VoluntaryExit, validator_index, Uint64
SSZ_END VoluntaryExit

SSZ_CONTAINER SignedVoluntaryExit, 0
SSZ_FIELD SignedVoluntaryExit, message, VoluntaryExit
SSZ_FIELD SignedVoluntaryExit, signature, Bytes96
SSZ_END SignedVoluntaryExit

.if TYPES_FORK <= FORK_BELLATRIX
SSZ_CONTAINER HistoricalBatch, 0
SSZ_FIELD HistoricalBatch, block_roots, BlockRoots
SSZ_FIELD HistoricalBatch, state_roots, BlockRoots
SSZ_END HistoricalBatch
.endif

.if TYPES_FORK >= FORK_ALTAIR
SSZ_CONTAINER SyncAggregate, 0
SSZ_FIELD SyncAggregate, sync_committee_bits, SyncCommitteeBits
SSZ_FIELD SyncAggregate, sync_committee_signature, Bytes96
SSZ_END SyncAggregate

SSZ_CONTAINER SyncCommittee, 0
SSZ_FIELD SyncCommittee, pubkeys, SyncCommitteePubkeys
SSZ_FIELD SyncCommittee, aggregate_pubkey, Bytes48
SSZ_END SyncCommittee

SSZ_CONTAINER SyncCommitteeMessage, 0
SSZ_FIELD SyncCommitteeMessage, slot, Uint64
SSZ_FIELD SyncCommitteeMessage, beacon_block_root, Bytes32
SSZ_FIELD SyncCommitteeMessage, validator_index, Uint64
SSZ_FIELD SyncCommitteeMessage, signature, Bytes96
SSZ_END SyncCommitteeMessage

SSZ_CONTAINER SyncCommitteeContribution, 0
SSZ_FIELD SyncCommitteeContribution, slot, Uint64
SSZ_FIELD SyncCommitteeContribution, beacon_block_root, Bytes32
SSZ_FIELD SyncCommitteeContribution, subcommittee_index, Uint64
SSZ_FIELD SyncCommitteeContribution, aggregation_bits, SyncSubcommitteeBits
SSZ_FIELD SyncCommitteeContribution, signature, Bytes96
SSZ_END SyncCommitteeContribution

SSZ_CONTAINER ContributionAndProof, 0
SSZ_FIELD ContributionAndProof, aggregator_index, Uint64
SSZ_FIELD ContributionAndProof, contribution, SyncCommitteeContribution
SSZ_FIELD ContributionAndProof, selection_proof, Bytes96
SSZ_END ContributionAndProof

SSZ_CONTAINER SignedContributionAndProof, 0
SSZ_FIELD SignedContributionAndProof, message, ContributionAndProof
SSZ_FIELD SignedContributionAndProof, signature, Bytes96
SSZ_END SignedContributionAndProof

SSZ_CONTAINER SyncAggregatorSelectionData, 0
SSZ_FIELD SyncAggregatorSelectionData, slot, Uint64
SSZ_FIELD SyncAggregatorSelectionData, subcommittee_index, Uint64
SSZ_END SyncAggregatorSelectionData
.endif

.if TYPES_FORK >= FORK_CAPELLA
SSZ_CONTAINER Withdrawal, 0
SSZ_FIELD Withdrawal, index, Uint64
SSZ_FIELD Withdrawal, validator_index, Uint64
SSZ_FIELD Withdrawal, address, Bytes20
SSZ_FIELD Withdrawal, amount, Uint64
SSZ_END Withdrawal

SSZ_CONTAINER BLSToExecutionChange, 0
SSZ_FIELD BLSToExecutionChange, validator_index, Uint64
SSZ_FIELD BLSToExecutionChange, from_bls_pubkey, Bytes48
SSZ_FIELD BLSToExecutionChange, to_execution_address, Bytes20
SSZ_END BLSToExecutionChange

SSZ_CONTAINER SignedBLSToExecutionChange, 0
SSZ_FIELD SignedBLSToExecutionChange, message, BLSToExecutionChange
SSZ_FIELD SignedBLSToExecutionChange, signature, Bytes96
SSZ_END SignedBLSToExecutionChange

SSZ_CONTAINER HistoricalSummary, 0
SSZ_FIELD HistoricalSummary, block_summary_root, Bytes32
SSZ_FIELD HistoricalSummary, state_summary_root, Bytes32
SSZ_END HistoricalSummary
.endif

.if TYPES_FORK == FORK_DENEB || TYPES_FORK == FORK_ELECTRA
SSZ_CONTAINER BlobSidecar, 0
SSZ_FIELD BlobSidecar, index, Uint64
SSZ_FIELD BlobSidecar, blob, Blob
SSZ_FIELD BlobSidecar, kzg_commitment, Bytes48
SSZ_FIELD BlobSidecar, kzg_proof, Bytes48
SSZ_FIELD BlobSidecar, signed_block_header, SignedBeaconBlockHeader
SSZ_FIELD BlobSidecar, kzg_commitment_inclusion_proof, KZGCommitmentInclusionProof
SSZ_END BlobSidecar

SSZ_CONTAINER BlobIdentifier, 0
SSZ_FIELD BlobIdentifier, block_root, Bytes32
SSZ_FIELD BlobIdentifier, index, Uint64
SSZ_END BlobIdentifier
.endif

.if TYPES_FORK >= FORK_ELECTRA
SSZ_CONTAINER PendingDeposit, 0
SSZ_FIELD PendingDeposit, pubkey, Bytes48
SSZ_FIELD PendingDeposit, withdrawal_credentials, Bytes32
SSZ_FIELD PendingDeposit, amount, Uint64
SSZ_FIELD PendingDeposit, signature, Bytes96
SSZ_FIELD PendingDeposit, slot, Uint64
SSZ_END PendingDeposit

SSZ_CONTAINER PendingPartialWithdrawal, 0
SSZ_FIELD PendingPartialWithdrawal, validator_index, Uint64
SSZ_FIELD PendingPartialWithdrawal, amount, Uint64
SSZ_FIELD PendingPartialWithdrawal, withdrawable_epoch, Uint64
SSZ_END PendingPartialWithdrawal

SSZ_CONTAINER PendingConsolidation, 0
SSZ_FIELD PendingConsolidation, source_index, Uint64
SSZ_FIELD PendingConsolidation, target_index, Uint64
SSZ_END PendingConsolidation

SSZ_CONTAINER DepositRequest, 0
SSZ_FIELD DepositRequest, pubkey, Bytes48
SSZ_FIELD DepositRequest, withdrawal_credentials, Bytes32
SSZ_FIELD DepositRequest, amount, Uint64
SSZ_FIELD DepositRequest, signature, Bytes96
SSZ_FIELD DepositRequest, index, Uint64
SSZ_END DepositRequest

SSZ_CONTAINER WithdrawalRequest, 0
SSZ_FIELD WithdrawalRequest, source_address, Bytes20
SSZ_FIELD WithdrawalRequest, validator_pubkey, Bytes48
SSZ_FIELD WithdrawalRequest, amount, Uint64
SSZ_END WithdrawalRequest

SSZ_CONTAINER ConsolidationRequest, 0
SSZ_FIELD ConsolidationRequest, source_address, Bytes20
SSZ_FIELD ConsolidationRequest, source_pubkey, Bytes48
SSZ_FIELD ConsolidationRequest, target_pubkey, Bytes48
SSZ_END ConsolidationRequest

SSZ_CONTAINER SingleAttestation, 0
SSZ_FIELD SingleAttestation, committee_index, Uint64
SSZ_FIELD SingleAttestation, attester_index, Uint64
SSZ_FIELD SingleAttestation, data, AttestationData
SSZ_FIELD SingleAttestation, signature, Bytes96
SSZ_END SingleAttestation
.endif

.if TYPES_FORK >= FORK_FULU
SSZ_CONTAINER MatrixEntry, 0
SSZ_FIELD MatrixEntry, cell, Cell
SSZ_FIELD MatrixEntry, kzg_proof, Bytes48
SSZ_FIELD MatrixEntry, column_index, Uint64
SSZ_FIELD MatrixEntry, row_index, Uint64
SSZ_END MatrixEntry

SSZ_CONTAINER PartialDataColumnGroupID, 0
SSZ_FIELD PartialDataColumnGroupID, beacon_block_root, Bytes32
.if TYPES_FORK >= FORK_GLOAS
SSZ_FIELD PartialDataColumnGroupID, slot, Uint64
.endif
SSZ_END PartialDataColumnGroupID

/* gloas p2p-interface.md, proposer_preferences: from fulu for the messages of the epoch before the gloas fork */
SSZ_CONTAINER ProposerPreferences, 0
SSZ_FIELD ProposerPreferences, dependent_root, Bytes32
SSZ_FIELD ProposerPreferences, proposal_slot, Uint64
SSZ_FIELD ProposerPreferences, validator_index, Uint64
SSZ_FIELD ProposerPreferences, fee_recipient, Bytes20
SSZ_FIELD ProposerPreferences, target_gas_limit, Uint64
SSZ_END ProposerPreferences

SSZ_CONTAINER SignedProposerPreferences, 0
SSZ_FIELD SignedProposerPreferences, message, ProposerPreferences
SSZ_FIELD SignedProposerPreferences, signature, Bytes96
SSZ_END SignedProposerPreferences
.endif

.if TYPES_FORK >= FORK_GLOAS
SSZ_CONTAINER Builder, 0
SSZ_FIELD Builder, pubkey, Bytes48
SSZ_FIELD Builder, version, Uint8
SSZ_FIELD Builder, execution_address, Bytes20
SSZ_FIELD Builder, balance, Uint64
SSZ_FIELD Builder, deposit_epoch, Uint64
SSZ_FIELD Builder, withdrawable_epoch, Uint64
SSZ_END Builder

SSZ_CONTAINER BuilderPendingWithdrawal, 0
SSZ_FIELD BuilderPendingWithdrawal, fee_recipient, Bytes20
SSZ_FIELD BuilderPendingWithdrawal, amount, Uint64
SSZ_FIELD BuilderPendingWithdrawal, builder_index, Uint64
SSZ_END BuilderPendingWithdrawal

SSZ_CONTAINER BuilderPendingPayment, 0
SSZ_FIELD BuilderPendingPayment, weight, Uint64
SSZ_FIELD BuilderPendingPayment, withdrawal, BuilderPendingWithdrawal
SSZ_FIELD BuilderPendingPayment, proposer_index, Uint64
SSZ_END BuilderPendingPayment

SSZ_CONTAINER BuilderDepositRequest, 0
SSZ_FIELD BuilderDepositRequest, pubkey, Bytes48
SSZ_FIELD BuilderDepositRequest, withdrawal_credentials, Bytes32
SSZ_FIELD BuilderDepositRequest, amount, Uint64
SSZ_FIELD BuilderDepositRequest, signature, Bytes96
SSZ_END BuilderDepositRequest

SSZ_CONTAINER BuilderExitRequest, 0
SSZ_FIELD BuilderExitRequest, source_address, Bytes20
SSZ_FIELD BuilderExitRequest, pubkey, Bytes48
SSZ_END BuilderExitRequest

SSZ_CONTAINER PayloadAttestationData, 0
SSZ_FIELD PayloadAttestationData, beacon_block_root, Bytes32
SSZ_FIELD PayloadAttestationData, slot, Uint64
SSZ_FIELD PayloadAttestationData, payload_present, Boolean
SSZ_FIELD PayloadAttestationData, blob_data_available, Boolean
SSZ_END PayloadAttestationData

SSZ_PROGRESSIVE_CONTAINER PayloadAttestation, 0
SSZ_FIELD PayloadAttestation, aggregation_bits, PayloadTimelinessCommitteeBits
SSZ_FIELD PayloadAttestation, data, PayloadAttestationData
SSZ_FIELD PayloadAttestation, signature, Bytes96
SSZ_END PayloadAttestation

SSZ_CONTAINER PayloadAttestationMessage, 0
SSZ_FIELD PayloadAttestationMessage, validator_index, Uint64
SSZ_FIELD PayloadAttestationMessage, data, PayloadAttestationData
SSZ_FIELD PayloadAttestationMessage, signature, Bytes96
SSZ_END PayloadAttestationMessage
.endif

/* ------------------------------------------------------------ Lists of containers */

SSZ_LIST Eth1DataVotes, Eth1Data, EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH
SSZ_LIST_EIP7688 Validators, Validator, VALIDATOR_REGISTRY_LIMIT
SSZ_LIST_EIP7688 ProposerSlashings, ProposerSlashing, MAX_PROPOSER_SLASHINGS
SSZ_LIST_EIP7688 Deposits, Deposit, MAX_DEPOSITS
SSZ_LIST_EIP7688 VoluntaryExits, SignedVoluntaryExit, MAX_VOLUNTARY_EXITS
.if TYPES_FORK >= FORK_CAPELLA
SSZ_LIST HistoricalSummaries, HistoricalSummary, HISTORICAL_ROOTS_LIMIT
SSZ_LIST_EIP7688 BLSToExecutionChanges, SignedBLSToExecutionChange, MAX_BLS_TO_EXECUTION_CHANGES
SSZ_LIST_EIP7688 Withdrawals, Withdrawal, MAX_WITHDRAWALS_PER_PAYLOAD
.endif
.if TYPES_FORK >= FORK_ELECTRA
SSZ_LIST_EIP7688 PendingDeposits, PendingDeposit, PENDING_DEPOSITS_LIMIT
SSZ_LIST_EIP7688 PendingPartialWithdrawals, PendingPartialWithdrawal, PENDING_PARTIAL_WITHDRAWALS_LIMIT
SSZ_LIST_EIP7688 PendingConsolidations, PendingConsolidation, PENDING_CONSOLIDATIONS_LIMIT
SSZ_LIST_EIP7688 DepositRequests, DepositRequest, MAX_DEPOSIT_REQUESTS_PER_PAYLOAD
SSZ_LIST_EIP7688 WithdrawalRequests, WithdrawalRequest, MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD
SSZ_LIST_EIP7688 ConsolidationRequests, ConsolidationRequest, MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD
.endif
.if TYPES_FORK >= FORK_GLOAS
SSZ_PROGRESSIVE_LIST Builders, Builder
SSZ_PROGRESSIVE_LIST BuilderPendingWithdrawals, BuilderPendingWithdrawal
SSZ_VECTOR BuilderPendingPayments, BuilderPendingPayment, 2 * SLOTS_PER_EPOCH
SSZ_PROGRESSIVE_LIST BuilderDepositRequests, BuilderDepositRequest
SSZ_PROGRESSIVE_LIST BuilderExitRequests, BuilderExitRequest
SSZ_PROGRESSIVE_LIST PayloadAttestations, PayloadAttestation
.endif

/* ------------------------------------------------------------ Containers of variable size */

SSZ_CONTAINER_EIP7688 IndexedAttestation, 1
SSZ_FIELD IndexedAttestation, attesting_indices, AttestingIndices
SSZ_FIELD IndexedAttestation, data, AttestationData
SSZ_FIELD IndexedAttestation, signature, Bytes96
SSZ_END IndexedAttestation

SSZ_CONTAINER AttesterSlashing, 1
SSZ_FIELD AttesterSlashing, attestation_1, IndexedAttestation
SSZ_FIELD AttesterSlashing, attestation_2, IndexedAttestation
SSZ_END AttesterSlashing

SSZ_CONTAINER_EIP7688 Attestation, 1
SSZ_FIELD Attestation, aggregation_bits, AggregationBits
SSZ_FIELD Attestation, data, AttestationData
SSZ_FIELD Attestation, signature, Bytes96
.if TYPES_FORK >= FORK_ELECTRA
SSZ_FIELD Attestation, committee_bits, CommitteeBits
.endif
SSZ_END Attestation

SSZ_CONTAINER AggregateAndProof, 1
SSZ_FIELD AggregateAndProof, aggregator_index, Uint64
SSZ_FIELD AggregateAndProof, aggregate, Attestation
SSZ_FIELD AggregateAndProof, selection_proof, Bytes96
SSZ_END AggregateAndProof

SSZ_CONTAINER SignedAggregateAndProof, 1
SSZ_FIELD SignedAggregateAndProof, message, AggregateAndProof
SSZ_FIELD SignedAggregateAndProof, signature, Bytes96
SSZ_END SignedAggregateAndProof

.if TYPES_FORK == FORK_PHASE0
SSZ_CONTAINER PendingAttestation, 1
SSZ_FIELD PendingAttestation, aggregation_bits, AggregationBits
SSZ_FIELD PendingAttestation, data, AttestationData
SSZ_FIELD PendingAttestation, inclusion_delay, Uint64
SSZ_FIELD PendingAttestation, proposer_index, Uint64
SSZ_END PendingAttestation

SSZ_LIST PendingAttestations, PendingAttestation, MAX_ATTESTATIONS * SLOTS_PER_EPOCH
.endif

/*
 * ExecutionPayloadHeader: in gloas, deneb's, whose block_hash upgrade_lc_header proves, with
 * capella's as CapellaExecutionPayloadHeader (gloas light-client/fork.md).
 */
.if TYPES_FORK >= FORK_BELLATRIX
SSZ_CONTAINER ExecutionPayloadHeader, 1
SSZ_FIELD ExecutionPayloadHeader, parent_hash, Bytes32
SSZ_FIELD ExecutionPayloadHeader, fee_recipient, Bytes20
SSZ_FIELD ExecutionPayloadHeader, state_root, Bytes32
SSZ_FIELD ExecutionPayloadHeader, receipts_root, Bytes32
SSZ_FIELD ExecutionPayloadHeader, logs_bloom, LogsBloom
SSZ_FIELD ExecutionPayloadHeader, prev_randao, Bytes32
SSZ_FIELD ExecutionPayloadHeader, block_number, Uint64
SSZ_FIELD ExecutionPayloadHeader, gas_limit, Uint64
SSZ_FIELD ExecutionPayloadHeader, gas_used, Uint64
SSZ_FIELD ExecutionPayloadHeader, timestamp, Uint64
SSZ_FIELD ExecutionPayloadHeader, extra_data, ExtraData
SSZ_FIELD ExecutionPayloadHeader, base_fee_per_gas, Uint256
SSZ_FIELD ExecutionPayloadHeader, block_hash, Bytes32
SSZ_FIELD ExecutionPayloadHeader, transactions_root, Bytes32
.if TYPES_FORK >= FORK_CAPELLA
SSZ_FIELD ExecutionPayloadHeader, withdrawals_root, Bytes32
.endif
.if TYPES_FORK >= FORK_DENEB
SSZ_FIELD ExecutionPayloadHeader, blob_gas_used, Uint64
SSZ_FIELD ExecutionPayloadHeader, excess_blob_gas, Uint64
.endif
SSZ_END ExecutionPayloadHeader
.if TYPES_FORK >= FORK_GLOAS
SSZ_CONTAINER CapellaExecutionPayloadHeader, 1
SSZ_FIELD CapellaExecutionPayloadHeader, parent_hash, Bytes32
SSZ_FIELD CapellaExecutionPayloadHeader, fee_recipient, Bytes20
SSZ_FIELD CapellaExecutionPayloadHeader, state_root, Bytes32
SSZ_FIELD CapellaExecutionPayloadHeader, receipts_root, Bytes32
SSZ_FIELD CapellaExecutionPayloadHeader, logs_bloom, LogsBloom
SSZ_FIELD CapellaExecutionPayloadHeader, prev_randao, Bytes32
SSZ_FIELD CapellaExecutionPayloadHeader, block_number, Uint64
SSZ_FIELD CapellaExecutionPayloadHeader, gas_limit, Uint64
SSZ_FIELD CapellaExecutionPayloadHeader, gas_used, Uint64
SSZ_FIELD CapellaExecutionPayloadHeader, timestamp, Uint64
SSZ_FIELD CapellaExecutionPayloadHeader, extra_data, ExtraData
SSZ_FIELD CapellaExecutionPayloadHeader, base_fee_per_gas, Uint256
SSZ_FIELD CapellaExecutionPayloadHeader, block_hash, Bytes32
SSZ_FIELD CapellaExecutionPayloadHeader, transactions_root, Bytes32
SSZ_FIELD CapellaExecutionPayloadHeader, withdrawals_root, Bytes32
SSZ_END CapellaExecutionPayloadHeader
.endif

SSZ_CONTAINER PowBlock, 0
SSZ_FIELD PowBlock, block_hash, Bytes32
SSZ_FIELD PowBlock, parent_hash, Bytes32
SSZ_FIELD PowBlock, total_difficulty, Uint256
SSZ_END PowBlock

SSZ_CONTAINER_EIP7688 ExecutionPayload, 1
SSZ_FIELD ExecutionPayload, parent_hash, Bytes32
SSZ_FIELD ExecutionPayload, fee_recipient, Bytes20
SSZ_FIELD ExecutionPayload, state_root, Bytes32
SSZ_FIELD ExecutionPayload, receipts_root, Bytes32
SSZ_FIELD ExecutionPayload, logs_bloom, LogsBloom
SSZ_FIELD ExecutionPayload, prev_randao, Bytes32
SSZ_FIELD ExecutionPayload, block_number, Uint64
SSZ_FIELD ExecutionPayload, gas_limit, Uint64
SSZ_FIELD ExecutionPayload, gas_used, Uint64
SSZ_FIELD ExecutionPayload, timestamp, Uint64
SSZ_FIELD ExecutionPayload, extra_data, ExtraData
SSZ_FIELD ExecutionPayload, base_fee_per_gas, Uint256
SSZ_FIELD ExecutionPayload, block_hash, Bytes32
SSZ_FIELD ExecutionPayload, transactions, Transactions
.if TYPES_FORK >= FORK_CAPELLA
SSZ_FIELD ExecutionPayload, withdrawals, Withdrawals
.endif
.if TYPES_FORK >= FORK_DENEB
SSZ_FIELD ExecutionPayload, blob_gas_used, Uint64
SSZ_FIELD ExecutionPayload, excess_blob_gas, Uint64
.endif
.if TYPES_FORK >= FORK_GLOAS
SSZ_FIELD ExecutionPayload, block_access_list, BlockAccessList
SSZ_FIELD ExecutionPayload, slot_number, Uint64
.endif
SSZ_END ExecutionPayload
.endif

.if TYPES_FORK >= FORK_ELECTRA
SSZ_CONTAINER_EIP7688 ExecutionRequests, 1
SSZ_FIELD ExecutionRequests, deposits, DepositRequests
SSZ_FIELD ExecutionRequests, withdrawals, WithdrawalRequests
SSZ_FIELD ExecutionRequests, consolidations, ConsolidationRequests
.if TYPES_FORK >= FORK_GLOAS
SSZ_FIELD ExecutionRequests, builder_deposits, BuilderDepositRequests
SSZ_FIELD ExecutionRequests, builder_exits, BuilderExitRequests
.endif
SSZ_END ExecutionRequests

SSZ_LIST_EIP7688 AttesterSlashings, AttesterSlashing, MAX_ATTESTER_SLASHINGS_ELECTRA
SSZ_LIST_EIP7688 Attestations, Attestation, MAX_ATTESTATIONS_ELECTRA
.else
SSZ_LIST AttesterSlashings, AttesterSlashing, MAX_ATTESTER_SLASHINGS
SSZ_LIST Attestations, Attestation, MAX_ATTESTATIONS
.endif

/* ePBS (gloas): the bid in a block, the payload envelope, the payload attestations. */
.if TYPES_FORK >= FORK_GLOAS
SSZ_PROGRESSIVE_CONTAINER ExecutionPayloadBid, 1
SSZ_FIELD ExecutionPayloadBid, parent_block_hash, Bytes32
SSZ_FIELD ExecutionPayloadBid, parent_block_root, Bytes32
SSZ_FIELD ExecutionPayloadBid, block_hash, Bytes32
SSZ_FIELD ExecutionPayloadBid, prev_randao, Bytes32
SSZ_FIELD ExecutionPayloadBid, fee_recipient, Bytes20
SSZ_FIELD ExecutionPayloadBid, gas_limit, Uint64
SSZ_FIELD ExecutionPayloadBid, builder_index, Uint64
SSZ_FIELD ExecutionPayloadBid, slot, Uint64
SSZ_FIELD ExecutionPayloadBid, value, Uint64
SSZ_FIELD ExecutionPayloadBid, execution_payment, Uint64
SSZ_FIELD ExecutionPayloadBid, blob_kzg_commitments, BlobKZGCommitments
SSZ_FIELD ExecutionPayloadBid, execution_requests_root, Bytes32
SSZ_END ExecutionPayloadBid

SSZ_CONTAINER SignedExecutionPayloadBid, 1
SSZ_FIELD SignedExecutionPayloadBid, message, ExecutionPayloadBid
SSZ_FIELD SignedExecutionPayloadBid, signature, Bytes96
SSZ_END SignedExecutionPayloadBid

SSZ_PROGRESSIVE_CONTAINER ExecutionPayloadEnvelope, 1
SSZ_FIELD ExecutionPayloadEnvelope, payload, ExecutionPayload
SSZ_FIELD ExecutionPayloadEnvelope, execution_requests, ExecutionRequests
SSZ_FIELD ExecutionPayloadEnvelope, builder_index, Uint64
SSZ_FIELD ExecutionPayloadEnvelope, beacon_block_root, Bytes32
SSZ_FIELD ExecutionPayloadEnvelope, parent_beacon_block_root, Bytes32
SSZ_END ExecutionPayloadEnvelope

SSZ_CONTAINER SignedExecutionPayloadEnvelope, 1
SSZ_FIELD SignedExecutionPayloadEnvelope, message, ExecutionPayloadEnvelope
SSZ_FIELD SignedExecutionPayloadEnvelope, signature, Bytes96
SSZ_END SignedExecutionPayloadEnvelope

SSZ_PROGRESSIVE_CONTAINER IndexedPayloadAttestation, 1
SSZ_FIELD IndexedPayloadAttestation, attesting_indices, PayloadTimelinessCommitteeIndices
SSZ_FIELD IndexedPayloadAttestation, data, PayloadAttestationData
SSZ_FIELD IndexedPayloadAttestation, signature, Bytes96
SSZ_END IndexedPayloadAttestation
.endif

/* NewPayloadRequest (bellatrix beacon-chain.md), the request of verify_and_notify_new_payload. */
.if TYPES_FORK >= FORK_BELLATRIX
SSZ_CONTAINER_EIP7688 NewPayloadRequest, 1
SSZ_FIELD NewPayloadRequest, execution_payload, ExecutionPayload
.if TYPES_FORK >= FORK_DENEB
SSZ_FIELD NewPayloadRequest, versioned_hashes, VersionedHashes
SSZ_FIELD NewPayloadRequest, parent_beacon_block_root, Bytes32
.endif
.if TYPES_FORK >= FORK_ELECTRA
SSZ_FIELD NewPayloadRequest, execution_requests, ExecutionRequests
.endif
SSZ_END NewPayloadRequest
.endif

SSZ_CONTAINER_EIP7688 BeaconBlockBody, 1
SSZ_FIELD BeaconBlockBody, randao_reveal, Bytes96
SSZ_FIELD BeaconBlockBody, eth1_data, Eth1Data
SSZ_FIELD BeaconBlockBody, graffiti, Bytes32
SSZ_FIELD BeaconBlockBody, proposer_slashings, ProposerSlashings
SSZ_FIELD BeaconBlockBody, attester_slashings, AttesterSlashings
SSZ_FIELD BeaconBlockBody, attestations, Attestations
SSZ_FIELD BeaconBlockBody, deposits, Deposits
SSZ_FIELD BeaconBlockBody, voluntary_exits, VoluntaryExits
.if TYPES_FORK >= FORK_ALTAIR
SSZ_FIELD BeaconBlockBody, sync_aggregate, SyncAggregate
.endif
.if TYPES_FORK >= FORK_BELLATRIX && TYPES_FORK <= FORK_FULU
SSZ_FIELD BeaconBlockBody, execution_payload, ExecutionPayload
.endif
.if TYPES_FORK >= FORK_CAPELLA
SSZ_FIELD BeaconBlockBody, bls_to_execution_changes, BLSToExecutionChanges
.endif
.if TYPES_FORK >= FORK_DENEB && TYPES_FORK <= FORK_FULU
SSZ_FIELD BeaconBlockBody, blob_kzg_commitments, BlobKZGCommitments
.endif
.if TYPES_FORK >= FORK_ELECTRA && TYPES_FORK <= FORK_FULU
SSZ_FIELD BeaconBlockBody, execution_requests, ExecutionRequests
.endif
.if TYPES_FORK >= FORK_GLOAS
SSZ_FIELD BeaconBlockBody, signed_execution_payload_bid, SignedExecutionPayloadBid
SSZ_FIELD BeaconBlockBody, payload_attestations, PayloadAttestations
SSZ_FIELD BeaconBlockBody, parent_execution_requests, ExecutionRequests
.endif
SSZ_END BeaconBlockBody

SSZ_CONTAINER BeaconBlock, 1
SSZ_FIELD BeaconBlock, slot, Uint64
SSZ_FIELD BeaconBlock, proposer_index, Uint64
SSZ_FIELD BeaconBlock, parent_root, Bytes32
SSZ_FIELD BeaconBlock, state_root, Bytes32
SSZ_FIELD BeaconBlock, body, BeaconBlockBody
SSZ_END BeaconBlock

SSZ_CONTAINER SignedBeaconBlock, 1
SSZ_FIELD SignedBeaconBlock, message, BeaconBlock
SSZ_FIELD SignedBeaconBlock, signature, Bytes96
SSZ_END SignedBeaconBlock

/*
 * The blinded blocks of beacon-APIs v4.0.0 (Bellatrix to Electra BlindedBeaconBlockBody,
 * BlindedBeaconBlock, SignedBlindedBeaconBlock): BeaconBlockBody's fields in their order, with
 * execution_payload_header in the place of execution_payload, so that a block and its blinded
 * block have one hash_tree_root. Gloas has none: the bid in the block replaces them.
 */
.if TYPES_FORK >= FORK_BELLATRIX && TYPES_FORK <= FORK_FULU
SSZ_CONTAINER BlindedBeaconBlockBody, 1
SSZ_FIELD BlindedBeaconBlockBody, randao_reveal, Bytes96
SSZ_FIELD BlindedBeaconBlockBody, eth1_data, Eth1Data
SSZ_FIELD BlindedBeaconBlockBody, graffiti, Bytes32
SSZ_FIELD BlindedBeaconBlockBody, proposer_slashings, ProposerSlashings
SSZ_FIELD BlindedBeaconBlockBody, attester_slashings, AttesterSlashings
SSZ_FIELD BlindedBeaconBlockBody, attestations, Attestations
SSZ_FIELD BlindedBeaconBlockBody, deposits, Deposits
SSZ_FIELD BlindedBeaconBlockBody, voluntary_exits, VoluntaryExits
SSZ_FIELD BlindedBeaconBlockBody, sync_aggregate, SyncAggregate
SSZ_FIELD BlindedBeaconBlockBody, execution_payload_header, ExecutionPayloadHeader
.if TYPES_FORK >= FORK_CAPELLA
SSZ_FIELD BlindedBeaconBlockBody, bls_to_execution_changes, BLSToExecutionChanges
.endif
.if TYPES_FORK >= FORK_DENEB
SSZ_FIELD BlindedBeaconBlockBody, blob_kzg_commitments, BlobKZGCommitments
.endif
.if TYPES_FORK >= FORK_ELECTRA
SSZ_FIELD BlindedBeaconBlockBody, execution_requests, ExecutionRequests
.endif
SSZ_END BlindedBeaconBlockBody

SSZ_CONTAINER BlindedBeaconBlock, 1
SSZ_FIELD BlindedBeaconBlock, slot, Uint64
SSZ_FIELD BlindedBeaconBlock, proposer_index, Uint64
SSZ_FIELD BlindedBeaconBlock, parent_root, Bytes32
SSZ_FIELD BlindedBeaconBlock, state_root, Bytes32
SSZ_FIELD BlindedBeaconBlock, body, BlindedBeaconBlockBody
SSZ_END BlindedBeaconBlock

SSZ_CONTAINER SignedBlindedBeaconBlock, 1
SSZ_FIELD SignedBlindedBeaconBlock, message, BlindedBeaconBlock
SSZ_FIELD SignedBlindedBeaconBlock, signature, Bytes96
SSZ_END SignedBlindedBeaconBlock
.endif

SSZ_CONTAINER_EIP7688 BeaconState, 1
SSZ_FIELD BeaconState, genesis_time, Uint64
SSZ_FIELD BeaconState, genesis_validators_root, Bytes32
SSZ_FIELD BeaconState, slot, Uint64
SSZ_FIELD BeaconState, fork, Fork
SSZ_FIELD BeaconState, latest_block_header, BeaconBlockHeader
SSZ_FIELD BeaconState, block_roots, BlockRoots
SSZ_FIELD BeaconState, state_roots, BlockRoots
SSZ_FIELD BeaconState, historical_roots, HistoricalRoots
SSZ_FIELD BeaconState, eth1_data, Eth1Data
SSZ_FIELD BeaconState, eth1_data_votes, Eth1DataVotes
SSZ_FIELD BeaconState, eth1_deposit_index, Uint64
SSZ_FIELD BeaconState, validators, Validators
SSZ_FIELD BeaconState, balances, Balances
SSZ_FIELD BeaconState, randao_mixes, RandaoMixes
SSZ_FIELD BeaconState, slashings, Slashings
.if TYPES_FORK == FORK_PHASE0
SSZ_FIELD BeaconState, previous_epoch_attestations, PendingAttestations
SSZ_FIELD BeaconState, current_epoch_attestations, PendingAttestations
.else
SSZ_FIELD BeaconState, previous_epoch_participation, EpochParticipation
SSZ_FIELD BeaconState, current_epoch_participation, EpochParticipation
.endif
SSZ_FIELD BeaconState, justification_bits, JustificationBits
SSZ_FIELD BeaconState, previous_justified_checkpoint, Checkpoint
SSZ_FIELD BeaconState, current_justified_checkpoint, Checkpoint
SSZ_FIELD BeaconState, finalized_checkpoint, Checkpoint
.if TYPES_FORK >= FORK_ALTAIR
SSZ_FIELD BeaconState, inactivity_scores, Balances
SSZ_FIELD BeaconState, current_sync_committee, SyncCommittee
SSZ_FIELD BeaconState, next_sync_committee, SyncCommittee
.endif
.if TYPES_FORK >= FORK_BELLATRIX && TYPES_FORK <= FORK_FULU
SSZ_FIELD BeaconState, latest_execution_payload_header, ExecutionPayloadHeader
.endif
.if TYPES_FORK >= FORK_GLOAS
SSZ_FIELD BeaconState, latest_block_hash, Bytes32
.endif
.if TYPES_FORK >= FORK_CAPELLA
SSZ_FIELD BeaconState, next_withdrawal_index, Uint64
SSZ_FIELD BeaconState, next_withdrawal_validator_index, Uint64
SSZ_FIELD BeaconState, historical_summaries, HistoricalSummaries
.endif
.if TYPES_FORK >= FORK_ELECTRA
SSZ_FIELD BeaconState, deposit_requests_start_index, Uint64
SSZ_FIELD BeaconState, deposit_balance_to_consume, Uint64
SSZ_FIELD BeaconState, exit_balance_to_consume, Uint64
SSZ_FIELD BeaconState, earliest_exit_epoch, Uint64
SSZ_FIELD BeaconState, consolidation_balance_to_consume, Uint64
SSZ_FIELD BeaconState, earliest_consolidation_epoch, Uint64
SSZ_FIELD BeaconState, pending_deposits, PendingDeposits
SSZ_FIELD BeaconState, pending_partial_withdrawals, PendingPartialWithdrawals
SSZ_FIELD BeaconState, pending_consolidations, PendingConsolidations
.endif
.if TYPES_FORK >= FORK_FULU
SSZ_FIELD BeaconState, proposer_lookahead, ProposerLookahead
.endif
.if TYPES_FORK >= FORK_GLOAS
SSZ_FIELD BeaconState, builders, Builders
SSZ_FIELD BeaconState, next_withdrawal_builder_index, Uint64
SSZ_FIELD BeaconState, execution_payload_availability, ExecutionPayloadAvailability
SSZ_FIELD BeaconState, builder_pending_payments, BuilderPendingPayments
SSZ_FIELD BeaconState, builder_pending_withdrawals, BuilderPendingWithdrawals
SSZ_FIELD BeaconState, latest_execution_payload_bid, ExecutionPayloadBid
SSZ_FIELD BeaconState, payload_expected_withdrawals, Withdrawals
SSZ_FIELD BeaconState, ptc_window, PayloadTimelinessCommitteeWindow
.endif
SSZ_END BeaconState

.if TYPES_FORK >= FORK_FULU
SSZ_CONTAINER DataColumnSidecar, 1
SSZ_FIELD DataColumnSidecar, index, Uint64
SSZ_FIELD DataColumnSidecar, column, DataColumn
.if TYPES_FORK >= FORK_GLOAS
SSZ_FIELD DataColumnSidecar, kzg_proofs, BlobKZGCommitments
SSZ_FIELD DataColumnSidecar, slot, Uint64
SSZ_FIELD DataColumnSidecar, beacon_block_root, Bytes32
.else
SSZ_FIELD DataColumnSidecar, kzg_commitments, BlobKZGCommitments
SSZ_FIELD DataColumnSidecar, kzg_proofs, BlobKZGCommitments
SSZ_FIELD DataColumnSidecar, signed_block_header, SignedBeaconBlockHeader
SSZ_FIELD DataColumnSidecar, kzg_commitments_inclusion_proof, KZGCommitmentsInclusionProof
.endif
SSZ_END DataColumnSidecar

SSZ_CONTAINER DataColumnsByRootIdentifier, 1
SSZ_FIELD DataColumnsByRootIdentifier, block_root, Bytes32
SSZ_FIELD DataColumnsByRootIdentifier, columns, DataColumnIndices
SSZ_END DataColumnsByRootIdentifier

.if TYPES_FORK == FORK_FULU
SSZ_CONTAINER PartialDataColumnHeader, 1
SSZ_FIELD PartialDataColumnHeader, kzg_commitments, BlobKZGCommitments
SSZ_FIELD PartialDataColumnHeader, signed_block_header, SignedBeaconBlockHeader
SSZ_FIELD PartialDataColumnHeader, kzg_commitments_inclusion_proof, KZGCommitmentsInclusionProof
SSZ_END PartialDataColumnHeader

SSZ_LIST OptionalPartialDataColumnHeader, PartialDataColumnHeader, 1
.endif

SSZ_CONTAINER PartialDataColumnSidecar, 1
SSZ_FIELD PartialDataColumnSidecar, cells_present_bitmap, CellsBitList
SSZ_FIELD PartialDataColumnSidecar, partial_column, DataColumn
SSZ_FIELD PartialDataColumnSidecar, kzg_proofs, BlobKZGCommitments
.if TYPES_FORK == FORK_FULU
SSZ_FIELD PartialDataColumnSidecar, header, OptionalPartialDataColumnHeader
.endif
SSZ_END PartialDataColumnSidecar

SSZ_CONTAINER PartialDataColumnPartsMetadata, 1
SSZ_FIELD PartialDataColumnPartsMetadata, available, CellsBitList
SSZ_FIELD PartialDataColumnPartsMetadata, requests, CellsBitList
SSZ_END PartialDataColumnPartsMetadata
.endif

/* ------------------------------------------------------------ Req/resp messages */

/*
 * The messages of the req/resp methods (docs/reference/req-resp.md): the containers that
 * p2p-interface.md states in its text, and its list types. A list limit that is a config
 * value takes the value of the mainnet and minimal configs (REQUEST_*_LIMIT of
 * include/lantern.inc); the request handlers check counts against the config.
 */
SSZ_LIST ErrorMessage, Uint8, 256

SSZ_CONTAINER Status, 0
SSZ_FIELD Status, fork_digest, Bytes4
SSZ_FIELD Status, finalized_root, Bytes32
SSZ_FIELD Status, finalized_epoch, Uint64
SSZ_FIELD Status, head_root, Bytes32
SSZ_FIELD Status, head_slot, Uint64
SSZ_END Status

.if TYPES_FORK >= FORK_FULU
SSZ_CONTAINER StatusV2, 0
SSZ_FIELD StatusV2, fork_digest, Bytes4
SSZ_FIELD StatusV2, finalized_root, Bytes32
SSZ_FIELD StatusV2, finalized_epoch, Uint64
SSZ_FIELD StatusV2, head_root, Bytes32
SSZ_FIELD StatusV2, head_slot, Uint64
SSZ_FIELD StatusV2, earliest_available_slot, Uint64
SSZ_END StatusV2
.endif

SSZ_CONTAINER MetaData, 0
SSZ_FIELD MetaData, seq_number, Uint64
SSZ_FIELD MetaData, attnets, Attnets
SSZ_END MetaData

.if TYPES_FORK >= FORK_ALTAIR
SSZ_CONTAINER MetaDataV2, 0
SSZ_FIELD MetaDataV2, seq_number, Uint64
SSZ_FIELD MetaDataV2, attnets, Attnets
SSZ_FIELD MetaDataV2, syncnets, Syncnets
SSZ_END MetaDataV2
.endif

.if TYPES_FORK >= FORK_FULU
SSZ_CONTAINER MetaDataV3, 0
SSZ_FIELD MetaDataV3, seq_number, Uint64
SSZ_FIELD MetaDataV3, attnets, Attnets
SSZ_FIELD MetaDataV3, syncnets, Syncnets
SSZ_FIELD MetaDataV3, custody_group_count, Uint64
SSZ_END MetaDataV3
.endif

SSZ_CONTAINER BeaconBlocksByRangeRequest, 0
SSZ_FIELD BeaconBlocksByRangeRequest, start_slot, Uint64
SSZ_FIELD BeaconBlocksByRangeRequest, count, Uint64
SSZ_FIELD BeaconBlocksByRangeRequest, step, Uint64
SSZ_END BeaconBlocksByRangeRequest

.if TYPES_FORK >= FORK_DENEB
SSZ_LIST BeaconBlockRoots, Bytes32, REQUEST_BLOCKS_LIMIT_DENEB
.else
SSZ_LIST BeaconBlockRoots, Bytes32, REQUEST_BLOCKS_LIMIT
.endif

.if TYPES_FORK == FORK_DENEB || TYPES_FORK == FORK_ELECTRA
SSZ_CONTAINER BlobSidecarsByRangeRequest, 0
SSZ_FIELD BlobSidecarsByRangeRequest, start_slot, Uint64
SSZ_FIELD BlobSidecarsByRangeRequest, count, Uint64
SSZ_END BlobSidecarsByRangeRequest
.if TYPES_FORK == FORK_ELECTRA
SSZ_LIST BlobIdentifiers, BlobIdentifier, REQUEST_BLOB_SIDECARS_LIMIT_ELECTRA
.else
SSZ_LIST BlobIdentifiers, BlobIdentifier, REQUEST_BLOB_SIDECARS_LIMIT
.endif
.endif

.if TYPES_FORK >= FORK_FULU
SSZ_CONTAINER DataColumnSidecarsByRangeRequest, 1
SSZ_FIELD DataColumnSidecarsByRangeRequest, start_slot, Uint64
SSZ_FIELD DataColumnSidecarsByRangeRequest, count, Uint64
SSZ_FIELD DataColumnSidecarsByRangeRequest, columns, DataColumnIndices
SSZ_END DataColumnSidecarsByRangeRequest

SSZ_LIST DataColumnsByRootIdentifiers, DataColumnsByRootIdentifier, REQUEST_BLOCKS_LIMIT_DENEB

SSZ_CONTAINER BeaconBlocksByHeadRequest, 0
SSZ_FIELD BeaconBlocksByHeadRequest, beacon_root, Bytes32
SSZ_FIELD BeaconBlocksByHeadRequest, count, Uint64
SSZ_END BeaconBlocksByHeadRequest
.endif

.if TYPES_FORK >= FORK_GLOAS
SSZ_CONTAINER ExecutionPayloadEnvelopesByRangeRequest, 0
SSZ_FIELD ExecutionPayloadEnvelopesByRangeRequest, start_slot, Uint64
SSZ_FIELD ExecutionPayloadEnvelopesByRangeRequest, count, Uint64
SSZ_END ExecutionPayloadEnvelopesByRangeRequest

SSZ_LIST ExecutionPayloadEnvelopeRoots, Bytes32, REQUEST_PAYLOADS_LIMIT
SSZ_LIST SignedExecutionPayloadEnvelopes, SignedExecutionPayloadEnvelope, REQUEST_PAYLOADS_LIMIT
.endif

SSZ_CONTAINER ENRForkID, 0
SSZ_FIELD ENRForkID, fork_digest, Bytes4
SSZ_FIELD ENRForkID, next_fork_version, Bytes4
SSZ_FIELD ENRForkID, next_fork_epoch, Uint64
SSZ_END ENRForkID

/*
 * Beacon API request bodies (beacon-APIs v4.0.0), lantern's containers of their JSON objects, so
 * that lantern_json_decode reads them: the items of prepareBeaconCommitteeSubnet,
 * prepareSyncCommitteeSubnets (its list's limit: a validator has at most SYNC_COMMITTEE_SIZE
 * places) and prepareBeaconProposer.
 */
SSZ_CONTAINER BeaconCommitteeSubscription, 0
SSZ_FIELD BeaconCommitteeSubscription, validator_index, Uint64
SSZ_FIELD BeaconCommitteeSubscription, committee_index, Uint64
SSZ_FIELD BeaconCommitteeSubscription, committees_at_slot, Uint64
SSZ_FIELD BeaconCommitteeSubscription, slot, Uint64
SSZ_FIELD BeaconCommitteeSubscription, is_aggregator, Boolean
SSZ_END BeaconCommitteeSubscription

.if TYPES_FORK >= FORK_ALTAIR
SSZ_LIST SyncCommitteeIndices, Uint64, SYNC_COMMITTEE_SIZE

SSZ_CONTAINER SyncCommitteeSubscription, 1
SSZ_FIELD SyncCommitteeSubscription, validator_index, Uint64
SSZ_FIELD SyncCommitteeSubscription, sync_committee_indices, SyncCommitteeIndices
SSZ_FIELD SyncCommitteeSubscription, until_epoch, Uint64
SSZ_END SyncCommitteeSubscription
.endif

SSZ_CONTAINER ProposerPreparation, 0
SSZ_FIELD ProposerPreparation, validator_index, Uint64
SSZ_FIELD ProposerPreparation, fee_recipient, Bytes20
SSZ_END ProposerPreparation

/*
 * The builder API (builder-specs v0.6.1, specs/<fork>/builder.md): ValidatorRegistrationV1,
 * SignedValidatorRegistrationV1 and the registerValidator body, a list of them, in every fork; from
 * bellatrix to fulu the fork's BuilderBid (header, from deneb blob_kzg_commitments, from electra
 * execution_requests, value, pubkey) and SignedBuilderBid.
 */
SSZ_CONTAINER ValidatorRegistrationV1, 0
SSZ_FIELD ValidatorRegistrationV1, fee_recipient, Bytes20
SSZ_FIELD ValidatorRegistrationV1, gas_limit, Uint64
SSZ_FIELD ValidatorRegistrationV1, timestamp, Uint64
SSZ_FIELD ValidatorRegistrationV1, pubkey, Bytes48
SSZ_END ValidatorRegistrationV1

SSZ_CONTAINER SignedValidatorRegistrationV1, 0
SSZ_FIELD SignedValidatorRegistrationV1, message, ValidatorRegistrationV1
SSZ_FIELD SignedValidatorRegistrationV1, signature, Bytes96
SSZ_END SignedValidatorRegistrationV1

SSZ_LIST SignedValidatorRegistrations, SignedValidatorRegistrationV1, VALIDATOR_REGISTRY_LIMIT

.if TYPES_FORK >= FORK_BELLATRIX && TYPES_FORK <= FORK_FULU
SSZ_CONTAINER BuilderBid, 1
SSZ_FIELD BuilderBid, header, ExecutionPayloadHeader
.if TYPES_FORK >= FORK_DENEB
SSZ_FIELD BuilderBid, blob_kzg_commitments, BlobKZGCommitments
.endif
.if TYPES_FORK >= FORK_ELECTRA
SSZ_FIELD BuilderBid, execution_requests, ExecutionRequests
.endif
SSZ_FIELD BuilderBid, value, Uint256
SSZ_FIELD BuilderBid, pubkey, Bytes48
SSZ_END BuilderBid

SSZ_CONTAINER SignedBuilderBid, 1
SSZ_FIELD SignedBuilderBid, message, BuilderBid
SSZ_FIELD SignedBuilderBid, signature, Bytes96
SSZ_END SignedBuilderBid
.endif

/*
 * Engine API results (execution-apis 981aa66), lantern's containers of the result of
 * engine_getPayload, decoded by lantern_engine_json_decode: GetPayloadResult from capella (the
 * result of engine_getPayloadV1 is the ExecutionPayload), with a BlobsBundle from deneb
 * (BlobsBundleV1; V2 in fulu, CELLS_PER_EXT_BLOB proofs a blob) and the request list from electra
 * (each item a request type and its data; a deposit list is the longest).
 */
.if TYPES_FORK >= FORK_DENEB
.if TYPES_FORK >= FORK_FULU
SSZ_LIST BundleProofs, Bytes48, MAX_BLOB_COMMITMENTS_PER_BLOCK * CELLS_PER_EXT_BLOB
.else
SSZ_LIST BundleProofs, Bytes48, MAX_BLOB_COMMITMENTS_PER_BLOCK
.endif
SSZ_LIST BundleBlobs, Blob, MAX_BLOB_COMMITMENTS_PER_BLOCK

SSZ_CONTAINER BlobsBundle, 1
SSZ_FIELD BlobsBundle, commitments, BlobKZGCommitments
SSZ_FIELD BlobsBundle, proofs, BundleProofs
SSZ_FIELD BlobsBundle, blobs, BundleBlobs
SSZ_END BlobsBundle
.endif

.if TYPES_FORK >= FORK_ELECTRA
SSZ_BYTE_LIST RequestBytes, 1 + 192 * MAX_DEPOSIT_REQUESTS_PER_PAYLOAD
.if TYPES_FORK >= FORK_GLOAS
SSZ_LIST ExecutionRequestsList, RequestBytes, 5
.else
SSZ_LIST ExecutionRequestsList, RequestBytes, 3
.endif
.endif

.if TYPES_FORK >= FORK_CAPELLA
SSZ_CONTAINER GetPayloadResult, 1
SSZ_FIELD GetPayloadResult, execution_payload, ExecutionPayload
SSZ_FIELD GetPayloadResult, block_value, Uint256
.if TYPES_FORK >= FORK_DENEB
SSZ_FIELD GetPayloadResult, blobs_bundle, BlobsBundle
SSZ_FIELD GetPayloadResult, should_override_builder, Boolean
.endif
.if TYPES_FORK >= FORK_ELECTRA
SSZ_FIELD GetPayloadResult, execution_requests, ExecutionRequestsList
.endif
SSZ_END GetPayloadResult
.endif

/* Block production (node.md, produceBlockV3): deneb to fulu BlockContents, the block with the bundle's proofs and blobs. */
.if TYPES_FORK >= FORK_DENEB && TYPES_FORK <= FORK_FULU
SSZ_CONTAINER BlockContents, 1
SSZ_FIELD BlockContents, block, BeaconBlock
SSZ_FIELD BlockContents, kzg_proofs, BundleProofs
SSZ_FIELD BlockContents, blobs, BundleBlobs
SSZ_END BlockContents

/* Block publishing (node.md, publishBlockV2): deneb to fulu SignedBlockContents, the signed block with its proofs and blobs. */
SSZ_CONTAINER SignedBlockContents, 1
SSZ_FIELD SignedBlockContents, signed_block, SignedBeaconBlock
SSZ_FIELD SignedBlockContents, kzg_proofs, BundleProofs
SSZ_FIELD SignedBlockContents, blobs, BundleBlobs
SSZ_END SignedBlockContents
.endif

/* Envelope publishing (node.md, publishExecutionPayloadEnvelope): gloas SignedExecutionPayloadEnvelopeContents, the signed envelope with its proofs and blobs. */
.if TYPES_FORK >= FORK_GLOAS
SSZ_CONTAINER SignedExecutionPayloadEnvelopeContents, 1
SSZ_FIELD SignedExecutionPayloadEnvelopeContents, signed_execution_payload_envelope, SignedExecutionPayloadEnvelope
SSZ_FIELD SignedExecutionPayloadEnvelopeContents, kzg_proofs, BundleProofs
SSZ_FIELD SignedExecutionPayloadEnvelopeContents, blobs, BundleBlobs
SSZ_END SignedExecutionPayloadEnvelopeContents
.endif

/*
 * Block production (node.md, produceBlockV4): gloas BlockContents, the block with its envelope and
 * the bundle's proofs and blobs; the BuilderConfig of the request (beacon-APIs v5.0.0-beta.0,
 * types/gloas/builder_entry.yaml and request_auth.yaml), whose BuilderUrl is text in JSON.
 */
.if TYPES_FORK >= FORK_GLOAS
SSZ_CONTAINER BlockContents, 1
SSZ_FIELD BlockContents, block, BeaconBlock
SSZ_FIELD BlockContents, execution_payload_envelope, ExecutionPayloadEnvelope
SSZ_FIELD BlockContents, kzg_proofs, BundleProofs
SSZ_FIELD BlockContents, blobs, BundleBlobs
SSZ_END BlockContents

SSZ_BYTE_LIST BuilderUrl, MAX_BUILDER_URL_SIZE
SSZ_BYTE_LIST BuilderAuthData, MAX_BUILDER_AUTH_DATA_SIZE
SSZ_LIST BuilderPubkeys, Bytes48, MAX_BUILDER_PUBKEYS

SSZ_CONTAINER BuilderRequestAuth, 1
SSZ_FIELD BuilderRequestAuth, data, BuilderAuthData
SSZ_FIELD BuilderRequestAuth, slot, Uint64
SSZ_END BuilderRequestAuth

SSZ_CONTAINER SignedBuilderRequestAuth, 1
SSZ_FIELD SignedBuilderRequestAuth, message, BuilderRequestAuth
SSZ_FIELD SignedBuilderRequestAuth, signature, Bytes96
SSZ_END SignedBuilderRequestAuth

SSZ_CONTAINER BuilderEntry, 1
SSZ_FIELD BuilderEntry, url, BuilderUrl
SSZ_FIELD BuilderEntry, auth, SignedBuilderRequestAuth
SSZ_FIELD BuilderEntry, builder_pubkeys, BuilderPubkeys
SSZ_FIELD BuilderEntry, max_execution_payment, Uint64
SSZ_FIELD BuilderEntry, min_bid, Uint64
SSZ_FIELD BuilderEntry, builder_boost_factor, Uint64
SSZ_END BuilderEntry

SSZ_LIST BuilderEntries, BuilderEntry, MAX_BUILDER_ENTRIES

SSZ_CONTAINER BuilderConfig, 1
SSZ_FIELD BuilderConfig, min_bid, Uint64
SSZ_FIELD BuilderConfig, builder_boost_factor, Uint64
SSZ_FIELD BuilderConfig, builders, BuilderEntries
SSZ_END BuilderConfig
.endif

/*
 * Light client data (light-client.md): altair's types, with capella's header from capella,
 * electra's branches from electra, and gloas's header and branches from gloas.
 */
.if TYPES_FORK >= FORK_ALTAIR
.if TYPES_FORK >= FORK_GLOAS
SSZ_VECTOR SyncCommitteeBranch, Bytes32, 11                        /* also NextSyncCommitteeBranch */
SSZ_VECTOR FinalityBranch, Bytes32, 9
.elseif TYPES_FORK >= FORK_ELECTRA
SSZ_VECTOR SyncCommitteeBranch, Bytes32, 6                         /* also NextSyncCommitteeBranch */
SSZ_VECTOR FinalityBranch, Bytes32, 7
.else
SSZ_VECTOR SyncCommitteeBranch, Bytes32, 5                         /* also NextSyncCommitteeBranch */
SSZ_VECTOR FinalityBranch, Bytes32, 6
.endif
.if TYPES_FORK >= FORK_GLOAS
SSZ_VECTOR ExecutionBranch, Bytes32, 11
SSZ_CONTAINER LightClientHeader, 0
SSZ_FIELD LightClientHeader, beacon, BeaconBlockHeader
SSZ_FIELD LightClientHeader, execution_block_hash, Bytes32
SSZ_FIELD LightClientHeader, execution_branch, ExecutionBranch
SSZ_END LightClientHeader
.set LC_VARIABLE, 0
.elseif TYPES_FORK >= FORK_CAPELLA
SSZ_VECTOR ExecutionBranch, Bytes32, 4
SSZ_CONTAINER LightClientHeader, 1
SSZ_FIELD LightClientHeader, beacon, BeaconBlockHeader
SSZ_FIELD LightClientHeader, execution, ExecutionPayloadHeader
SSZ_FIELD LightClientHeader, execution_branch, ExecutionBranch
SSZ_END LightClientHeader
.set LC_VARIABLE, 1
.else
SSZ_CONTAINER LightClientHeader, 0
SSZ_FIELD LightClientHeader, beacon, BeaconBlockHeader
SSZ_END LightClientHeader
.set LC_VARIABLE, 0
.endif

SSZ_CONTAINER LightClientBootstrap, LC_VARIABLE
SSZ_FIELD LightClientBootstrap, header, LightClientHeader
SSZ_FIELD LightClientBootstrap, current_sync_committee, SyncCommittee
SSZ_FIELD LightClientBootstrap, current_sync_committee_branch, SyncCommitteeBranch
SSZ_END LightClientBootstrap

SSZ_CONTAINER LightClientUpdate, LC_VARIABLE
SSZ_FIELD LightClientUpdate, attested_header, LightClientHeader
SSZ_FIELD LightClientUpdate, next_sync_committee, SyncCommittee
SSZ_FIELD LightClientUpdate, next_sync_committee_branch, SyncCommitteeBranch
SSZ_FIELD LightClientUpdate, finalized_header, LightClientHeader
SSZ_FIELD LightClientUpdate, finality_branch, FinalityBranch
SSZ_FIELD LightClientUpdate, sync_aggregate, SyncAggregate
SSZ_FIELD LightClientUpdate, signature_slot, Uint64
SSZ_END LightClientUpdate

SSZ_CONTAINER LightClientFinalityUpdate, LC_VARIABLE
SSZ_FIELD LightClientFinalityUpdate, attested_header, LightClientHeader
SSZ_FIELD LightClientFinalityUpdate, finalized_header, LightClientHeader
SSZ_FIELD LightClientFinalityUpdate, finality_branch, FinalityBranch
SSZ_FIELD LightClientFinalityUpdate, sync_aggregate, SyncAggregate
SSZ_FIELD LightClientFinalityUpdate, signature_slot, Uint64
SSZ_END LightClientFinalityUpdate

SSZ_CONTAINER LightClientOptimisticUpdate, LC_VARIABLE
SSZ_FIELD LightClientOptimisticUpdate, attested_header, LightClientHeader
SSZ_FIELD LightClientOptimisticUpdate, sync_aggregate, SyncAggregate
SSZ_FIELD LightClientOptimisticUpdate, signature_slot, Uint64
SSZ_END LightClientOptimisticUpdate
.endif
