#!/usr/bin/env bash
set -e
curl -sSfL -o "$RUNNER_TEMP/kurtosis.tar.gz" \
  https://github.com/kurtosis-tech/kurtosis-cli-release-artifacts/releases/download/1.23.0/kurtosis-cli_1.23.0_linux_arm64.tar.gz
echo "1a1c5eb356eadece5b6a8da9eec1a23bd1cb7f8fdb230d22e89c28b977b798fc  $RUNNER_TEMP/kurtosis.tar.gz" | sha256sum -c
tar -xzf "$RUNNER_TEMP/kurtosis.tar.gz" -C "$RUNNER_TEMP" kurtosis
"$RUNNER_TEMP/kurtosis" analytics disable
