# Changelog

All notable changes to this project are documented in this file. Release
sections are written by the release automation (release-plz) from
conventional-commit subjects; never edit a released section by hand.

Releases before 0.1 are git tags only (`v0.0.N`), for consumers to pin; 0.1.0
is reserved for the first crates.io release
([#90](https://github.com/MorphIQ-Labs/morphiq-numerics/issues/90)).

## [Unreleased]

## [0.1.6](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.1.5...v0.1.6) - 2026-12-29

### Performance

- *(linalg)* inline the obstacle residual check in row loops ([#488](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/488))

## [0.1.5](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.1.4...v0.1.5) - 2026-12-28

### Performance

- *(normal)* streamline strong log-CDF and elementary kernels ([#485](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/485))
- *(asin)* skip unused square roots in direct SIMD groups ([#483](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/483))

## [0.1.4](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.1.3...v0.1.4) - 2026-12-27

### Fixed

- *(normal)* keep tiny-input CDF batches on SIMD lanes ([#481](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/481))

## [0.1.3](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.1.2...v0.1.3) - 2026-12-27

### Performance

- *(normal)* run the CDF family's tail first stage on SIMD lanes ([#474](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/474))
- *(fast)* reduce NEON coefficient loading overhead in batched normal CDF ([#475](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/475))
- *(normal)* run the density's first stage on lanes ([#473](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/473))

## [0.1.2](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.1.1...v0.1.2) - 2026-12-25

### Performance

- *(fast)* streamline energy tails and finish distance subtrees independently ([#469](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/469))

## [0.1.1](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.1.0...v0.1.1) - 2026-12-25

### Added

- *(normal)* add strong and fast scalar and SIMD normal quantiles ([#464](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/464))

### Other

- add morphiqlabs.com homepage metadata and README links ([#462](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/462))

## [0.1.0](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.38...v0.1.0) - 2026-12-22

### Other

- link the 0.1.0 numerical contracts and assurance guide from the package

## [0.0.38](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.37...v0.0.38) - 2026-12-20

### Other

- *(trig)* measure strong scalar and batched trigonometric paths ([#453](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/453))

## [0.0.37](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.36...v0.0.37) - 2026-12-19

### Added

- *(fast)* add opt-in fused complex vector energy ([#450](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/450))
- *(reduce)* add deterministic fused and batched reductions ([#383](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/383))
- *(formal)* prove obstacle policy success from row-local witnesses ([#443](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/443))
- *(formal)* prove policy iteration succeeds on nondegenerate M-matrix problems ([#440](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/440))
- *(linalg)* [**breaking**] bound policy iteration's releases and scale its limit ([#439](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/439))
- *(linalg)* verified obstacle solve by policy iteration ([#434](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/434))
- *(formal)* prove the remaining published bounds on the 0.1 surface ([#430](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/430))
- *(formal)* prove the bivariate normal lane kernel equals the scalar function ([#427](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/427))
- *(formal)* prove the fast lane kernels equal the scalar functions ([#426](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/426))
- *(formal)* prove the log cdf lane kernel equals the scalar function ([#424](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/424))
- *(formal)* prove the cdf, complement and centered lane kernels equal the scalar functions ([#422](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/422))
- *(formal)* prove the normal density's lane kernel equals the scalar function ([#415](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/415))
- *(formal)* prove the trig lane kernels equal the scalar functions ([#412](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/412))
- *(formal)* prove the erfcx lane kernel equals the scalar function ([#409](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/409))
- *(formal)* prove the asin lane kernel equals the scalar function ([#405](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/405))

### Performance

- *(fast)* inline the split erfcx domain screen ([#452](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/452))
- *(simd)* choose AVX-512 table reads per CPU and enter short slices directly ([#454](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/454))

## [0.0.36](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.35...v0.0.36) - 2026-12-06

### Added

- *(formal)* prove the asinh lane kernel equals the scalar function ([#403](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/403))
- *(formal)* prove the SIMD ln_1p kernel equals the scalar function ([#401](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/401))

## [0.0.35](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.34...v0.0.35) - 2026-12-04

### Added

- *(formal)* prove the SIMD ln kernel equals the scalar function ([#399](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/399))
- *(formal)* prove the SIMD expm1 kernel equals the scalar function ([#397](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/397))
- *(formal)* prove exp's and exp2's lane kernels equal the scalar functions ([#395](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/395))
- *(formal)* prove the tridiagonal solver ([#392](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/392))

## [0.0.34](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.33...v0.0.34) - 2026-11-30

### Added

- *(formal)* machine-check ulp, NaN bits, random streams and the strong normal pair ([#388](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/388))

## [0.0.33](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.32...v0.0.33) - 2026-11-30

### Added

- *(formal)* machine-check intervals, checked double words and Moments2 ([#386](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/386))
- *(formal)* machine-check the log-space functions ([#382](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/382))

## [0.0.32](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.31...v0.0.32) - 2026-11-29

### Added

- *(linalg)* single-pass dominant Thomas solve and minimum pivot ([#380](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/380))

## [0.0.31](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.30...v0.0.31) - 2026-11-29

### Added

- *(formal)* machine-check log_norm_pdf ([#376](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/376))
- *(formal)* machine-check the public exp entry ([#371](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/371))

### Fixed

- give reduce, eft and DoubleWord NaN results the same bits on every target ([#370](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/370))

## [0.0.30](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.29...v0.0.30) - 2026-11-21

### Added

- *(numerics)* integrate trig SIMD, proofs and solver optimization ([#344](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/344))
- *(elementary)* add matching radix logarithm SIMD slices ([#308](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/308))

### Other

- *(formal)* prove fast trig polynomial tails ([#318](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/318))
- *(formal)* certify fast trig table constants ([#317](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/317))
- *(formal)* prove the accurate tangent path ([#316](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/316))
- *(formal)* prove the full Q256 reciprocal contract ([#315](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/315))
- *(formal)* prove trig quadrant selection and accurate rounding ([#314](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/314))
- *(formal)* prove signed accurate trig series bounds ([#313](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/313))
- *(formal)* prove trig reduction window and truncation ([#311](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/311))
- *(formal)* prove scalar radix logarithm fast paths and entries ([#307](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/307))
- *(formal)* prove accurate radix logarithm rounding ([#306](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/306))

## [0.0.29](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.28...v0.0.29) - 2026-11-18

### Performance

- *(fast)* specialize the normal CDF far tail

## [0.0.28](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.27...v0.0.28) - 2026-11-11

### Other

- *(formal)* prove accurate radix logarithm reconstruction ([#299](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/299))

## [0.0.27](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.26...v0.0.27) - 2026-11-09

### Other

- *(release)* verify registry packages and post-merge formal execution ([#298](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/298))

## [0.0.26](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.25...v0.0.26) - 2026-11-07

### Added

- *(linalg)* [**breaking**] checked Brennan–Schwartz obstacle solve; typed pair-normalization refusals ([#292](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/292))

### Performance

- *(random)* specialize fast normal-pair radius and short slices ([#291](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/291))

## [0.0.25](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.24...v0.0.25) - 2026-11-04

### Added

- *(fast)* add bounded normal pairs for Monte Carlo ([#283](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/283))
- *(reduce)* add checked mergeable moment estimates ([#286](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/286))

## [0.0.24](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.23...v0.0.24) - 2026-11-04

### Other

- *(fuzz)* check elementary contracts against MPFR ([#278](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/278))

## [0.0.23](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.22...v0.0.23) - 2026-11-03

### Fixed

- *(simd)* scope helper compilation to supported backends ([#275](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/275))

### Other

- refresh project overview and numerical contract guidance ([#274](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/274))

## [0.0.22](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.21...v0.0.22) - 2026-11-02

### Added

- *(fast)* division-free normal CDF with a proved relative lower-tail bound ([#271](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/271))
- *(double-word)* double-word exponential with FMA-exact products ([#268](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/268))

## [0.0.21](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.20...v0.0.21) - 2026-11-01

### Added

- *(fast)* keep the 2^-51 exp and add exp_coarse at 2^-38 ([#265](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/265))

### Other

- use MorphIQ Risk naming throughout ([#263](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/263))

### Performance

- *(exp)* shorten the fast exponential dependency chain ([#261](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/261))

## [0.0.20](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.19...v0.0.20) - 2026-10-31

### Performance

- *(simd)* read the AVX-512 exp table with a hardware gather ([#258](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/258))

## [0.0.19](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.18...v0.0.19) - 2026-10-31

### Added

- *(fast)* bounded normal log-CDF scalar and SIMD primitives ([#256](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/256))

## [0.0.18](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.17...v0.0.18) - 2026-10-30

### Performance

- *(ln)* specialize exact scalar and SIMD reductions

## [0.0.17](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.16...v0.0.17) - 2026-10-29

### Added

- *(fast)* add bounded ln scalar and SIMD primitives ([#249](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/249))

## [0.0.16](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.15...v0.0.16) - 2026-10-29

### Added

- *(fast)* add proved bounded exp and Gaussian primitives

## [0.0.15](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.14...v0.0.15) - 2026-10-27

### Other

- require accuracy and cost decisions for numerical paths ([#239](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/239))

## [0.0.14](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.13...v0.0.14) - 2026-10-26

### Added

- *(normal)* bivariate normal distribution function with proved bounds ([#228](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/228))

## [0.0.13](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.12...v0.0.13) - 2026-10-25

### Added

- *(linalg)* add explicit checked unpivoted Thomas contract ([#226](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/226))

## [0.0.12](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.11...v0.0.12) - 2026-10-23

### Added

- *(elementary)* correctly rounded asin, asinh and atan2 ([#218](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/218))

## [0.0.11](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.10...v0.0.11) - 2026-10-23

### Added

- *(linalg)* add reusable Thomas factors with checked domains and SIMD solves ([#220](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/220))

## [0.0.10](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.9...v0.0.10) - 2026-10-21

### Added

- *(log-space)* add checked log-weight normalization ([#197](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/197))

## [0.0.9](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.8...v0.0.9) - 2026-10-17

### Performance

- integrate certified normal stages and lane optimizations
- *(normal)* certify finite tails and far log-CDF stages

## [0.0.8](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.7...v0.0.8) - 2026-10-15

### Added

- *(normal)* implement scalar and SIMD normal compositions ([#157](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/157))

### Performance

- *(lanes)* measure scalar and SIMD kernels on native x86 hardware ([#164](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/164))

## [0.0.7](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.6...v0.0.7) - 2026-10-14

### Added

- *(interval)* add finite outward-rounded arithmetic ([#159](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/159))

## [0.0.6](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.5...v0.0.6) - 2026-10-14

### Added

- *(normal)* add erfcx scalar and SIMD kernels ([#145](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/145))

## [0.0.5](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.4...v0.0.5) - 2026-10-13

### Performance

- *(log-space)* specialize scalar two-term log-sum-exp ([#143](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/143))

## [0.0.4](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.3...v0.0.4) - 2026-10-13

### Added

- *(ln)* prove fallback kernels and vectorize their evaluation ([#140](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/140))

## [0.0.3](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.2...v0.0.3) - 2026-10-13

### Added

- *(formal)* complete expm1 small paths and entry proofs ([#138](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/138))

## [0.0.2](https://github.com/MorphIQ-Labs/morphiq-numerics/compare/v0.0.1...v0.0.2) - 2026-10-12

### Added

- *(simd)* batch exp2 and expm1 with scalar-equivalent lanes ([#137](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/137))
- *(formal)* prove expm1 general fallback bounds ([#136](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/136))
- *(formal)* prove exp2 entry and fallback rounding ([#135](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/135))
- *(formal)* prove exp2 fallback accurate value ([#133](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/133))

### Performance

- *(elementary)* prove exp2 and expm1 exponential stages ([#131](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/131))
- *(ln)* prove and vectorize the reciprocal first stage ([#130](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/130))

## [0.0.1](https://github.com/MorphIQ-Labs/morphiq-numerics/releases/tag/v0.0.1) - 2026-10-12

### Added

- *(formal)* prove ln's accurate path end to end ([#117](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/117))
- *(logspace)* log_sum_exp_pairs, log_sum_exp_and_normalize, and a lane backend cascade ([#116](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/116))
- *(simd)* lane evaluation that returns the scalar bits ([#115](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/115))
- *(formal)* prove ln's reduction ([#113](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/113))
- *(formal)* prove exp's small-argument path end to end ([#112](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/112))
- *(formal)* prove exp's accurate path end to end ([#111](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/111))
- *(normal)* log_norm_pdf ([#109](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/109))
- *(logspace)* log_sum_exp and log_diff_exp ([#106](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/106))
- *(formal)* prove exp's fast path end to end ([#105](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/105))
- *(formal)* prove exp's argument reduction ([#103](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/103))
- *(formal)* prove the rounding test every kernel shares ([#102](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/102))
- *(formal)* prove the Q128 and Q256 contracts ([#86](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/86))
- *(random)* Box–Muller normal pairs, with a correctly rounded sqrt ([#83](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/83))
- *(elementary)* sin, cos, sincos and tan, correctly rounded where the worst cases reach ([#82](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/82))
- *(elementary)* expm1 within a proved bound, accurate as x → 0 ([#81](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/81))
- *(elementary)* correctly rounded exp2 and log2, and log10 within its proved bound ([#80](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/80))
- *(elementary)* correctly rounded ln and ln_1p ([#73](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/73))
- *(exp)* correctly rounded exp ([#71](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/71))
- *(double-word)* checked operations bound to each theorem's hypotheses ([#77](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/77))
- *(reduce)* sums, dot products and sums of squares in a specified order, with Sum2 and Dot2 ([#69](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/69))
- *(formal)* prove no double-word operation overflows, in IEEE 754 arithmetic ([#65](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/65))
- *(formal)* prove the double-word divisions' bounds in binary64 ([#68](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/68))
- *(formal)* prove the double-word products' bounds in binary64 ([#63](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/63))
- *(formal)* prove the additive double-word bounds in binary64 ([#60](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/60))
- *(formal)* machine-checked double-word bounds and two_prod exactness ([#58](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/58))
- *(random)* SplitMix64 and xoshiro256++ streams with exact unit uniforms ([#53](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/53))
- *(eft)* error-free transforms and double-word arithmetic ([#52](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/52))
- *(ulp)* units in the last place and ordered-bits distance ([#51](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/51))

### Other

- release tagging with release-plz ([#122](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/122))
- remove PLAN.md; GitHub issues, epics and milestones are the record ([#101](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/101))
- *(eft)* two_prod's domain is the proof's sufficient hypothesis ([#59](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/59))
- determinism digest over every public function ([#55](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/55))
- initial commit

### Performance

- *(elementary)* ln_1p fast path with an exact reduction and no division ([#119](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/119))
- *(elementary)* exp fast path in binary64 with a constant-bound rounding test ([#118](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/118))
- mark the primitives inline for cross-crate callers ([#54](https://github.com/MorphIQ-Labs/morphiq-numerics/pull/54))
