#ifndef LANTERN_TEST_SHA_VARIANT_H
#define LANTERN_TEST_SHA_VARIANT_H

/* The CPU features of asm-crypto's sha variant (shell.md, The sha variant). */
#if defined(__x86_64__)
#include <cpuid.h>
static int sha_variant_supported(void) {
    unsigned a, b, c, d;
    if (!__get_cpuid(1, &a, &b, &c, &d) || !(c & bit_SSSE3)) return 0;
    if (!__get_cpuid_count(7, 0, &a, &b, &c, &d)) return 0;
    return (b & bit_SHA) != 0;
}
#elif defined(_WIN32)
#include <windows.h>
static int sha_variant_supported(void) { return IsProcessorFeaturePresent(PF_ARM_V8_CRYPTO_INSTRUCTIONS_AVAILABLE) != 0; }
#elif defined(__APPLE__)
#include <sys/sysctl.h>
static int sha_variant_supported(void) {
    int v = 0;
    size_t n = sizeof v;
    return sysctlbyname("hw.optional.arm.FEAT_SHA256", &v, &n, NULL, 0) == 0 && v == 1;
}
#else
#include <sys/auxv.h>
static int sha_variant_supported(void) { return (getauxval(AT_HWCAP) & (1UL << 6)) != 0; }   /* HWCAP_SHA2 */
#endif

#endif
