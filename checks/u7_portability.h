// Uses <immintrin.h> on x86-64 with AVX-512F, VPOPCNTDQ, GFNI and BMI2, and portable
// definitions of the same intrinsics elsewhere. Outside Linux, threads are not pinned.
#pragma once
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <bit>

#if !defined(U7_PORTABLE_SIMD) && defined(__x86_64__) && defined(__AVX512F__) && \
    defined(__AVX512VPOPCNTDQ__) && defined(__GFNI__) && defined(__BMI2__)
#include <immintrin.h>
#define U7_SIMD_NATIVE 1
#else
#define U7_SIMD_NATIVE 0
struct alignas(64) __m512i { unsigned char b[64]; };
typedef uint16_t __mmask16;
namespace u7simd {
inline uint32_t d(const __m512i& v, int k) { uint32_t x; std::memcpy(&x, v.b + 4 * k, 4); return x; }
inline void d(__m512i& v, int k, uint32_t x) { std::memcpy(v.b + 4 * k, &x, 4); }
inline uint64_t q(const __m512i& v, int k) { uint64_t x; std::memcpy(&x, v.b + 8 * k, 8); return x; }
inline void q(__m512i& v, int k, uint64_t x) { std::memcpy(v.b + 8 * k, &x, 8); }
}  // namespace u7simd
inline __m512i _mm512_loadu_si512(const void* p) { __m512i v; std::memcpy(v.b, p, 64); return v; }
inline void _mm512_storeu_si512(void* p, __m512i v) { std::memcpy(p, v.b, 64); }
inline __m512i _mm512_setzero_si512() { __m512i v{}; return v; }
inline __m512i _mm512_and_si512(__m512i a, __m512i b) {
  for (int i = 0; i < 64; i++) a.b[i] &= b.b[i];
  return a;
}
inline __m512i _mm512_set1_epi32(int x) {
  __m512i v;
  for (int k = 0; k < 16; k++) u7simd::d(v, k, uint32_t(x));
  return v;
}
inline __m512i _mm512_set1_epi64(long long x) {
  __m512i v;
  for (int k = 0; k < 8; k++) u7simd::q(v, k, uint64_t(x));
  return v;
}
inline __m512i _mm512_setr_epi32(int e0, int e1, int e2, int e3, int e4, int e5, int e6, int e7,
                                 int e8, int e9, int e10, int e11, int e12, int e13, int e14, int e15) {
  const int e[16] = {e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15};
  __m512i v;
  for (int k = 0; k < 16; k++) u7simd::d(v, k, uint32_t(e[k]));
  return v;
}
inline __m512i _mm512_add_epi32(__m512i a, __m512i b) {
  for (int k = 0; k < 16; k++) u7simd::d(a, k, u7simd::d(a, k) + u7simd::d(b, k));
  return a;
}
inline __m512i _mm512_add_epi64(__m512i a, __m512i b) {
  for (int k = 0; k < 8; k++) u7simd::q(a, k, u7simd::q(a, k) + u7simd::q(b, k));
  return a;
}
inline __m512i _mm512_popcnt_epi64(__m512i a) {
  for (int k = 0; k < 8; k++) u7simd::q(a, k, uint64_t(std::popcount(u7simd::q(a, k))));
  return a;
}
inline long long _mm512_reduce_add_epi64(__m512i a) {
  uint64_t s = 0;
  for (int k = 0; k < 8; k++) s += u7simd::q(a, k);
  return (long long)s;
}
inline void _mm512_mask_compressstoreu_epi32(void* p, __mmask16 k, __m512i a) {
  unsigned char* o = static_cast<unsigned char*>(p);
  for (int i = 0; i < 16; i++)
    if ((k >> i) & 1) { std::memcpy(o, a.b + 4 * i, 4); o += 4; }
}
inline __m512i _mm512_maskz_compress_epi32(__mmask16 k, __m512i a) {
  __m512i r{};
  int j = 0;
  for (int i = 0; i < 16; i++)
    if ((k >> i) & 1) u7simd::d(r, j++, u7simd::d(a, i));
  return r;
}
// GF(2) affine map per byte: bit t of each result byte is the parity of
// (byte 7-t of the matrix qword for that lane) AND (source byte), XOR bit t of b.
inline __m512i _mm512_gf2p8affine_epi64_epi8(__m512i x, __m512i A, int b) {
  for (int j = 0; j < 8; j++) {
    const uint64_t m = u7simd::q(A, j);
    for (int i = 0; i < 8; i++) {
      const unsigned s = x.b[8 * j + i];
      unsigned r = 0;
      for (int t = 0; t < 8; t++) r |= unsigned(std::popcount(unsigned((m >> (8 * (7 - t))) & 0xff) & s) & 1) << t;
      x.b[8 * j + i] = (unsigned char)(r ^ unsigned(b & 0xff));
    }
  }
  return x;
}
#endif

#if !U7_SIMD_NATIVE
inline unsigned long long _pdep_u64(unsigned long long src, unsigned long long mask) {
  unsigned long long r = 0;
  for (unsigned long long bit = 1; mask; bit <<= 1) {
    if (src & bit) r |= mask & (0 - mask);
    mask &= mask - 1;
  }
  return r;
}
#endif

#if !defined(__linux__)
#include <pthread.h>
#include <thread>
struct cpu_set_t { unsigned long long bits[16]; };
#define CPU_SETSIZE 1024
#define CPU_ZERO(s) (*(s) = cpu_set_t{})
#define CPU_SET(i, s) ((s)->bits[(i) / 64] |= 1ull << ((i) % 64))
#define CPU_ISSET(i, s) ((((s)->bits[(i) / 64]) >> ((i) % 64)) & 1ull)
inline int sched_getaffinity(int, size_t, cpu_set_t* s) {
  *s = cpu_set_t{};
  unsigned n = std::thread::hardware_concurrency();
  if (!n) n = 1;
  for (unsigned i = 0; i < n && i < CPU_SETSIZE; i++) CPU_SET(i, s);
  return 0;
}
inline int pthread_setaffinity_np(pthread_t, size_t, const cpu_set_t*) { return 0; }
#endif
