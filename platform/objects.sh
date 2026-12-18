# Assemble the lantern objects and the dependency objects for one target.
# Sourced by platform/<OS>/build.sh, which defines as() with the target flags
# and sets isa and root. build_objects OS OUT_DIR leaves the dependency objects
# in $deps (and in $deps_off for the signatures-off runner), and liblantern-mainnet.a
# and liblantern-minimal.a in OUT_DIR. On x86-64 and ARM64 also $deps_sha and
# $deps_off_sha, with asm-crypto's sha variant, and liblantern-<preset>-lx.a, the
# binary's copy of the core built with it (shell.md, The sha variant).

# The asm-crypto objects lantern calls, and those that its dependencies call.
CRYPTO_OBJECTS="sha256 hmac bls12381 chacha20 aes x25519 p256 secp256k1 sha512 ed25519 keccak"

# The forks that lantern's core has an object for (include/forks.inc).
FORKS="phase0 altair bellatrix capella deneb electra fulu gloas"
fork_number() {
    case $1 in
      phase0) echo 0 ;; altair) echo 1 ;; bellatrix) echo 2 ;; capella) echo 3 ;;
      deneb) echo 4 ;; electra) echo 5 ;; fulu) echo 6 ;; gloas) echo 7 ;;
      *) echo "unknown fork $1" >&2; exit 2 ;;
    esac
}

build_objects() {
    os=$1
    out=$2
    # The build's commit for getNodeVersionV2 (app.md): the first 8 hex digits of the checkout's HEAD, if any
    # (safe.directory: the checkout of a CI job belongs to another user than the build's container).
    commit=$(git -c safe.directory="$root" -C "$root" rev-parse HEAD 2>/dev/null | cut -c1-8)
    case $commit in
      [0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]) commit_flag=-Wa,-defsym,LANTERN_COMMIT=0x$commit ;;
      *) commit_flag= ;;
    esac
    dep=$root/build/deps
    plat=$root/platform/$os
    mkdir -p "$out/deps"

    deps=""
    for name in $CRYPTO_OBJECTS; do
        as -I"$dep/asm-crypto/include" -I"$dep/asm-crypto/platform/$os" \
            -c "$dep/asm-crypto/asm/core/$isa/$name.s" -o "$out/deps/crypto-$name.o"
        deps="$deps $out/deps/crypto-$name.o"
    done
    as -I"$dep/asm-ssz/include" -I"$dep/asm-ssz/platform/$os" \
        -c "$dep/asm-ssz/asm/core/$isa/ssz.s" -o "$out/deps/ssz.o"
    deps="$deps $out/deps/ssz.o"
    as -I"$dep/asm-snappy/include" -I"$dep/asm-snappy/platform/$os" \
        -c "$dep/asm-snappy/asm/core/$isa/snappy.s" -o "$out/deps/snappy.o"
    deps="$deps $out/deps/snappy.o"
    # asm-libp2p's core, and the asm-quic core it calls; their shells are not linked.
    as -I"$dep/asm-libp2p/include" -I"$dep/asm-crypto/include" -I"$dep/asm-quic/include" \
        -I"$dep/asm-libp2p/platform/$os" -I"$dep/asm-libp2p/asm/core/$isa" \
        -c "$dep/asm-libp2p/asm/core/$isa/libp2p.s" -o "$out/deps/libp2p.o"
    as -I"$dep/asm-quic/include" -I"$dep/asm-crypto/include" -I"$dep/asm-quic/platform/$os" \
        -I"$dep/asm-quic/asm/core/$isa" -c "$dep/asm-quic/asm/core/$isa/quic.s" -o "$out/deps/quic.o"
    deps="$deps $out/deps/libp2p.o $out/deps/quic.o"
    # asm-discv5's core (node records for NODE_EV_ENR), and the asm-rlp core it calls.
    as -I"$dep/asm-discv5/include" -I"$dep/asm-crypto/include" -I"$dep/asm-rlp/include" -I"$dep/asm-discv5/platform/$os" \
        -c "$dep/asm-discv5/asm/core/$isa/discv5.s" -o "$out/deps/discv5.o"
    as -I"$dep/asm-rlp/include" -I"$dep/asm-rlp/platform/$os" -c "$dep/asm-rlp/asm/core/$isa/rlp.s" -o "$out/deps/rlp.o"
    deps="$deps $out/deps/discv5.o $out/deps/rlp.o"
    # asm-libp2p's shell: the sockets, the monotonic clock and the random bytes of the binary.
    as -I"$dep/asm-libp2p/include" -I"$dep/asm-libp2p/platform/$os" \
        -c "$dep/asm-libp2p/asm/shell/$os/$isa/shell.s" -o "$out/deps/libp2p-shell.o"

    # The signatures-off test runner (tests/runner/bls_off.c) links a copy of the
    # BLS object whose four signature checks are renamed, so that the stand-ins
    # of bls_off.c take their names. $deps_off is $deps with that copy.
    prefix=""
    [ "$os" = macos ] && prefix=_
    # sr_hash needs the serial implementation proved by asm-crypto in both
    # profiles. Rename its entry, leaving the original text and ABI intact.
    llvm-objcopy --redefine-sym "${prefix}crypto_sha256=${prefix}crypto_sr_sha256" \
        "$out/deps/crypto-sha256.o" "$out/deps/crypto-sr-sha256.o"
    deps="$deps $out/deps/crypto-sr-sha256.o"

    renames=""
    for fn in crypto_bls_verify crypto_bls_fast_aggregate_verify crypto_bls_eth_fast_aggregate_verify \
              crypto_bls_fast_aggregate_verify_cached; do
        renames="$renames --redefine-sym $prefix$fn=$prefix${fn}_real"
    done
    llvm-objcopy $renames "$out/deps/crypto-bls12381.o" "$out/deps/crypto-bls12381-off.o"
    deps_off=$(echo "$deps" | sed 's#crypto-bls12381\.o#crypto-bls12381-off.o#')

    # asm-crypto's sha variant (shell.md, The sha variant) on x86-64 and ARM64: its SHA-256 object,
    # and $deps_sha and $deps_off_sha, $deps and $deps_off with it.
    deps_sha=""
    deps_off_sha=""
    if [ "$isa" != riscv64 ]; then
        as -I"$dep/asm-crypto/include" -I"$dep/asm-crypto/platform/$os" \
            -c "$dep/asm-crypto/asm/core/$isa/sha256x.s" -o "$out/deps/crypto-sha256x.o"
        deps_sha=$(echo "$deps" | sed 's#crypto-sha256\.o#crypto-sha256x.o#')
        deps_off_sha=$(echo "$deps_off" | sed 's#crypto-sha256\.o#crypto-sha256x.o#')
        if [ "$isa" = x86_64 ]; then   # and its BLS object with mulx, adcx and adox (bls12381x.s), and its signatures-off copy
            as -I"$dep/asm-crypto/include" -I"$dep/asm-crypto/platform/$os" -I"$dep/asm-crypto/asm/core/$isa" \
                -c "$dep/asm-crypto/asm/core/$isa/bls12381x.s" -o "$out/deps/crypto-bls12381x.o"
            llvm-objcopy $renames "$out/deps/crypto-bls12381x.o" "$out/deps/crypto-bls12381x-off.o"
            deps_sha=$(echo "$deps_sha" | sed 's#crypto-bls12381\.o#crypto-bls12381x.o#')
            deps_off_sha=$(echo "$deps_off_sha" | sed 's#crypto-bls12381-off\.o#crypto-bls12381x-off.o#')
        fi
    fi

    # One archive per preset. The core files include preset.inc from the
    # preset's folder in include/.
    for preset in mainnet minimal; do
        objects=""
        mkdir -p "$out/$preset"
        # The core (include/forks.inc): asm/core/<ISA>/common.s once, and
        # asm/core/<ISA>/lantern.s once for each fork in $FORKS, with FORK set.
        core="-I$root/include/$preset -I$root/include -I$plat -I$root/asm/core/$isa -I$dep/asm-ssz/include -I$dep/asm-crypto/include -I$dep/asm-snappy/include -I$dep/asm-libp2p/include -I$dep/asm-discv5/include"
        as $core -c "$root/asm/core/$isa/common.s" -o "$out/$preset/common.o"
        objects="$objects $out/$preset/common.o"
        # The binary's startup and loop: its own object, which only the binary pulls from the library.
        if [ -e "$root/asm/core/$isa/app.s" ]; then
            as $core $commit_flag -c "$root/asm/core/$isa/app.s" -o "$out/$preset/app.o"
            objects="$objects $out/$preset/app.o"
        fi
        for fork in $FORKS; do
            as $core -Wa,-defsym,FORK=$(fork_number $fork) -c "$root/asm/core/$isa/lantern.s" -o "$out/$preset/$fork.o"
            objects="$objects $out/$preset/$fork.o"
        done
        # A name the assembler does not know becomes an undefined symbol, not an error:
        # the core objects may only call asm-ssz, asm-crypto, asm-snappy, asm-libp2p, asm-discv5 and each other.
        unknown=$(llvm-nm -u $objects | sed 's/^ *U //; s/^_//' | grep -v '^\(crypto_\|ssz_\|snappy_\|libp2p_\|discv5_\|lantern_\)' | grep -v ':$' | grep . || true)
        if [ -n "$unknown" ]; then
            echo "objects.sh: undefined symbols in the core of $os $isa $preset: $unknown" >&2
            exit 1
        fi
        shell=$root/asm/shell/$os/$isa/shell.s
        if [ -e "$shell" ]; then
            as $core -I"$root/asm/shell/$os/$isa" -c "$shell" -o "$out/$preset/shell.o"
            objects="$objects $out/$preset/shell.o"
        fi
        rm -f "$out/liblantern-$preset.a"
        if [ "$os" = macos ]; then
            llvm-ar --format=darwin rcs "$out/liblantern-$preset.a" $objects
        else
            llvm-ar rcs "$out/liblantern-$preset.a" $objects
        fi
        # The binary's sha copy (shell.md, The sha variant): the core objects but the shell, and
        # $deps_sha, each symbol they define with the prefix lx_. Their calls of the shell keep
        # its names. The entry point picks lx_lantern_app_main or lantern_app_main.
        if [ -n "$deps_sha" ]; then
            lx=$out/$preset/lx
            mkdir -p "$lx"
            coreobjects=$(echo $objects | tr ' ' '\n' | grep -v '/shell\.o$')
            llvm-nm --defined-only -g $coreobjects $deps_sha | awk 'NF == 3 { print $3 }' | sort -u \
                | sed "s/^$prefix\(.*\)$/$prefix\1 ${prefix}lx_\1/" > "$lx/names.txt"
            lxobjects=""
            for o in $coreobjects $deps_sha; do
                llvm-objcopy --redefine-syms="$lx/names.txt" "$o" "$lx/$(basename "$o")"
                lxobjects="$lxobjects $lx/$(basename "$o")"
            done
            rm -f "$out/liblantern-$preset-lx.a"
            if [ "$os" = macos ]; then
                llvm-ar --format=darwin rcs "$out/liblantern-$preset-lx.a" $lxobjects
            else
                llvm-ar rcs "$out/liblantern-$preset-lx.a" $lxobjects
            fi
        fi
    done
}
