# Pairwise Geometry and O-Information Cannot Identify Interaction Order: A Formally Verified Five-Party Framework and Eight-Confound Audit of Macroscopic Human Brains and Language Models

**Anders Houlberg and Ainders Math Lab** · Ainders · 15 December 2026 · v1.0.1  
[Read the paper](PAPER.md) · [Repository](https://github.com/joangorting/ainders-higher-order-brain-llm-geometry) · [Attribution](AUTHORS.md) · [Citation](CITATION.cff) · [License](LICENSE)

Two positive probability laws can agree on **every pair distribution and on zero O-information** while only one has an irreducible fifth-order interaction. The paper constructs such laws and shows what can be learned by fitting all four-site marginals. Appendix B maps the formal claims to Lean declarations. Appendix C records fit discrepancies and the limits of numerical verification.

## What the evidence supports

| Evidence | Scope |
|---|---|
| Lean 4 | 92 standalone Lean v4.34.1 files, including 51 dependencies and 41 core modules. [111 unique unconditional standard-axiom theorems](receipts/lean_111_unconditional.stdout) · [41/41 `leanchecker` core modules](receipts/leanchecker.stdout) |
| Empirical receipts | [20/20 empirical JSON receipts](python/verify_empirical_receipts.py) checked, including the article-level binary counts and stratified summaries. |
| Paper proofs | Strictly positive matched laws throughout the attainable full-support range and the entropy identity for a four-site maximum-entropy projection. Rational intervals certify the explicit binary example and the noisy ring calculations. |
| Human recordings | Four distinct cohorts with 19, 100, 88 and 50 participants. The 257 participants contribute macroscopic scalp EEG or whole-cortex BOLD fMRI measurements. There is no single pooled human test or inference about single-neuron or intracellular dynamics. |
| Model activations | Token-frequency conditioning attenuates all four headline pooled e-values in 44/44 paired comparisons. Separate tilts retain evidence for Qwen norms in 7/11 splits. |
| Structural controls | Static *C. elegans* graph and orientation experiments test geometry. They supply no dynamical measure of interaction order. |

The tests concern the observed laws and their reference models. They do not establish a classifier, a direct difference between systems or a marker of consciousness.

## Eight-confound summary

| # | Confound | What the control shows | Paper |
| ---: | --- | --- | --- |
| 1 | Lower-order structure in pair geometry and O-information | Identical pairs and $\Omega=0$ permit different orders. Matching all four-site marginals isolates $I_5$. | §§2–4.3 |
| 2 | Reference, filtering and spatial mixing | EEG changes depend on the reference and band. Pair fits already capture much of the observed shift. | §§5–7 |
| 3 | Probe choice, axis signs and discretization | A signed kernel can miss entire directions. Reversing a PC or changing the number of bins can change the conclusion. | §§4.4–4.5, 8.1–8.2 |
| 4 | Incomplete maximum-entropy fits | Feasibility and entropy bounds distinguish a measured increment from residual fitting error. Several ternary fits miss tolerance. | §§4.6, 6.3, Appendix C |
| 5 | Marginal distributions in phase surrogates | Rank Gaussianization removes the shared across-layer PC1 divergence detections. | §8.3 |
| 6 | Token order and segment boundaries | Shuffling preserves some excesses. Dropping first positions removes the shared raw PC1 detections. | §§8.1–8.4 |
| 7 | Temporal fifth-order autocorrelation | Persistent five-vector dependence can drive extreme phase ranks with $I_5=0$ at each time. Use independent sampling units. | §4.7 |
| 8 | Input-level common-cause mixing | Token-frequency strata weaken all four large pooled binary results under a common tilt. Qwen norms retain evidence with separate tilts. | §8.5 |

## What the formal results explain

| Sources | Modules | Receipts | Result |
| --- | ---: | ---: | --- |
| [Core](lean) and [Source geometry](lean/astra62) | 4 + 9 | 44 | Five-point metric bounds, source realization, entropy-cost and visibility inequalities |
| [Ternary contrasts](lean/astra63) | 9 | 17 | A fixed cyclic ternary kernel across all 120 channel orders spans at most 6 of 32 directions, or 5 after centering. Positive interactions can be invisible to every such kernel. A linear dual bound certifies entropy gain. |
| [Parity and stability](lean/astra64) | 10 | 21 | Any strictly positive balanced ternary law can arise from uncorrelated real variables with any positive diagonal covariance. Binary zero-line-sum residuals are parity multiples. Ternary Walsh inversion recovers every direction if all kernel coefficients are nonzero. Quadratic bounds certify entropy and fit error. |
| [Memory and document tests](lean/astra65) | 9 | 29 | `Ghost` exhibits fifth-order temporal dependence with uniform one-time observations. `Bags` bounds an e-value for independent documents with arbitrary within-document dependence. The exact binary conditional test is derived separately in §4.7. |

For five sites the entropy regret is at most $\lVert L\rVert_2^2/64$ and the distance to the maximum-entropy fit at most $\lVert L\rVert_2/16$, where $L$ is the orthogonal projection of the log of a positive feasible fit onto the top-order space. The [Cambridge calculation](receipts/astra64_verify.stdout) gives 152/152 interval widths below $3.05\times10^{-25}$ nats. Sign averaging retains one direction carrying just 0.02208% of the squared fifth-order kernel norm. All 152 tables attain both score signs across orientations and 133 reverse under a global flip.

## Verify the release

Run these commands from the repository root. The first checks file integrity. The Python checks below use the standard library and require no network access. The verification environment used Python 3.13.18.

```sh
shasum -a 256 -c receipts/SHA256SUMS.txt
python3 -O -E -B python/verify_empirical_receipts.py
python3 -O -E -B python/verify.py
python3 -O -E -B python/controls.py
python3 -O -E -B python/*64/sharp.py
python3 -O -E -B python/*64/controls.py
(cd results && python3 -O -E -B ../python/*65/controls.py) | cmp - receipts/*65_controls.stdout
python3 -O -E -B python/pentagram_synergy_kernel.py
```

The empirical verifier tests selected fields and decision rules in 20 empirical JSON files. It checks recorded comparisons, fit diagnostics and surrogate arithmetic, including 24 rank and position rows, 11 replication rows and four EEG duality panels.

For v1.0.1 the verifier enumerates conditional binary tables from pooled counts and all 358 retained strata, checks both tilt products and reconstructs 24 mixture laws. It checks the ordered row digest and recounts the paired comparisons from per-seed e-values. Resplit counts are unavailable. The historical v1.0.0 check uses saved stratum summaries. The absolute differences from these archived floating-point calculations must be below `1e-10`. Replaying large exponentiated values at this precision can depend on Python and the platform math library.

The checksum manifest also covers the separate GPU transform check (`results/check.json`), follow-up analyses and text records. File integrity, internal consistency and independent reproduction from raw measurements are three distinct checks.

The finite geometry check enumerates 120 permutations and 23,352 metrics and constructs 2,121 rational witnesses. The sign checks use outward-rounded rational intervals. These finite computations complement the universal Lean proofs.

### Compile the formalization and run all four steps

Use Bash, Python 3.10 or later, NumPy, Elan and a built Lake project providing the imported OAI modules. Set `OAI_HARNESS` to its absolute directory, containing `lean-toolchain` and the Lake configuration. The build used the following revisions.

| Component | Revision |
|---|---|
| Lean | `leanprover/lean4:v4.34.1` |
| [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) | `0a7d702ba75db81ba09de7600adeefcd637588c1` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| lemmata | `a2dd430f283febd755a6ee6932d0b0fdabfb330c` |
| fixed-point-theorems | `770940ddf9878cf61952ed53d910b92bca841838` |

The external Lake project supplies the import path and `leanchecker`. Use the pinned project's compatibility patches when building its dependencies. The release script assumes the imported OAI modules have been built. From the repository root, the following commands list the required modules and build them in the configured Lake project if needed.

```sh
imports="$(grep -h '^import OAI\.' lean/*.lean lean/deps/*.lean | cut -d' ' -f2 | sort -u)"
printf '%s\n' "$imports"
(cd "$OAI_HARNESS" && printf '%s\n' "$imports" | xargs lake build)
```

If NumPy is installed in a separate environment, set `NUMPY_PYTHON` to that interpreter. To save and compare the logs, run

```sh
out="$(mktemp -d)"
SAVE_AXIOM_LOG="$out/axioms" SAVE_LEANCHECKER_LOG="$out/kernel" \
  bash scripts/verify_all.sh --leanchecker
cmp "$out/axioms" receipts/lean_111_unconditional.stdout
cmp "$out/kernel" receipts/leanchecker.stdout
```

1. Check the build inventory and scan all 92 Lean sources for forbidden proof shortcuts.
2. Compile the dependencies and core sources with warnings as errors and check all 111 distinct axiom reports against the requested declarations. Each saved report lists exactly `[propext, Classical.choice, Quot.sound]`.
3. Replay all 41 core modules through `leanchecker`. Omitting `--leanchecker` skips this step.
4. Run the finite, rational, visibility, iterative proportional fitting (IPF) and empirical checks. All Python checks run with `-O -E -B`. Generated files stay in a temporary directory. Two standard-library checks compare integer sharpness and rational controls with their saved outputs. The independent-document control must match its archived output byte for byte. The binary bridge is recomputed. The Chennu refit uses `results/main.npz` if supplied and checks the archived summary otherwise.

## Reading the numerical records

- **[Propofol EEG](results/main.json)** uses index 0 for common average and index 1 for Cz. The suffixes in [the order ladder](results/order_ladder.json) and [the O-information comparison](results/oinfo_head2head.json) are reversed. Section 5 uses the array order in [the analysis code](python/brain_study.py).
- **[Resting EEG](results/eegmmidb_n100_exact.json) and [clinical EEG](results/ds004504_n88_results.json)** have separate [resting](results/eegmmidb_n100_exact_ipf_certified.json) and [clinical](results/ds004504_n88_exact_ipf_certified.json) refits and [entropy bounds](results/astra63_duality_cert_eeg_cohorts.json). The binary fits reach the four-site tolerance. Some ternary fits stop at the iteration limit. The earlier phase probabilities remain descriptive.
- **[Pooled fMRI and model sensitivity](results/qwen25_and_sensitivity_exact_ipf.json)** reports observed and surrogate fit diagnostics. The [rank and position controls](results/llm_copula_pt_decisive.json) and [additional model tests](results/llm_3rd_arch_smollm2_copula_pt.json) use a different ensemble size. A scalar identity discrepancy and a maximum marginal error measure different quantities.
- **[White graph comparison](receipts/celegans_vs_gromov_delta.stdout)** uses the corrected parity enumeration. Section 9 explains why the earlier tour statistics in [the historical output](receipts/celegans_structural_controls.stdout) are excluded. [Cook orientation results](results/worm.json) include all 1,024 assignments.

### Reading the Cambridge and model controls

[The Cambridge replay](receipts/astra63_audit.stdout) prints the legacy reference suffixes. At **index 1 (Cz)** the paired mean moderate-minus-baseline change in O-information is +0.00477982 nats. The pair fit contributes +0.00457878 (95.794%) and the residual +0.00020104 (4.206%). The residual has unadjusted signed-rank $p=0.00945$ and exploratory 12-contrast sign-flip $p=0.07884$. Section 5.3 gives both references' 98.079% and 99.5575% intervals. The [integer audit](receipts/astra63_bounds.stdout) finds 40/152 individual tables above 0.01% for $I_5/\mathrm{TC}$ even though both pooled medians fall below it.

[Section 8.4](PAPER.md#84-exploratory-replication-in-a-third-architecture) uses **binary `MidSubspaceNorms`, NoPos0 and rank-Gaussianized Copula-PT**. Nonnegative $L_2$ norms of fixed feature blocks are unchanged by coordinate sign choices. The table shows divergence in nats against the mean of 199 draws.

| Model | Pretrained KL5 vs mean | Pretrained $z$ ($p$) | Untrained KL5 vs mean | Untrained $z$ ($p$) |
| --- | ---: | ---: | ---: | ---: |
| Qwen2.5-0.5B · layer 12 | 0.00225 vs 0.00003 | +56.35 (0.005) | 0.00001 vs 0.00005 | −0.52 (0.625) |
| SmolLM2-360M · layer 16 | 0.00074 vs 0.00003 | +15.58 (0.005) | 0.00002 vs 0.00014 | −0.59 (0.755) |

The two pretrained signed scores give $z=+8.47$ and $+4.87$ with $p=0.005$ each. The separate ternary SmolLM2 top-five comparison gives $z_K=+9.42$ pretrained and $-0.86$ untrained. Both observed ternary top-five fits missed tolerance. Appendix C.5 reports the discrepancies and all tested probes.

### One position per article

The [v1.0.1 primary audit](results/llm_v101_clean_dedup.json) uses the [WikiText-103 raw training split](https://huggingface.co/datasets/Salesforce/wikitext). The parser requires blank lines around top-level headings and preserves internal equals signs, as in `= E = MC ² ( Mariah Carey album ) =`. It takes the first eligible paragraph of at least 160 characters. Before splitting, it removes repeats of either the normalized title (trimmed and lowercased) or the trimmed opening paragraph. Of 28,471 eligible records, 241 repeated a title and none of the remaining paragraphs repeated, leaving **28,230 strictly distinct eligible opening paragraphs**.

For each tokenizer we retain paragraphs that reach zero-based position 32 and sample that position alone. Conservative 33-token-prefix deduplication retains the first occurrence in corpus order. The three tokenizers share **28,205 articles**. For the primary split, each model follows the same seeded permutation of the full corpus (seed 20261215), restricted to its retained rows. Pretrained and untrained weights use the same split.

| Model | Layer | Retained | Train | Evaluation |
| --- | ---: | ---: | ---: | ---: |
| GPT-2 | 6 | 28,212 | 14,106 | 14,106 |
| Qwen2.5-0.5B | 12 | 28,218 | 14,109 | 14,109 |
| SmolLM2-360M | 16 | 28,217 | 14,108 | 14,109 |

[Section 8.5](PAPER.md#85-article-level-audit-and-token-frequency-conditioning) reports all controls. Training fixes the feature map, thresholds, tilts and token-frequency quintiles. The four headline pretrained probes use exact conditional Fisher probabilities $p_F$. The Mantel–Haenszel (MH) probabilities use a normal approximation. $E_g$ applies the pooled training tilt in each bin and $E_s$ uses separate training tilts. Calibration assumes independent articles with a common law within each tested population.

| Pretrained probe | $p_F$ | Pooled $E$ | Token MH $z$ | MH $p$ | Token $E_g$ | Token $E_s$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| GPT-2 PCs | 5.8015150036936765e-06 | 34262.04844270069 | -1.0313075575830188 | 0.3023966153727544 | 1.1681359622155487 | 1.2079163713470624 |
| Qwen norms | 8.167610977884427e-09 | 12597893.127773067 | -1.868499341626752 | 0.061692501812120534 | 0.002225007345666794 | 44.79194257165796 |
| SmolLM2 norms | 5.467357356338697e-08 | 4736275.911306459 | -2.5125524329009483 | 0.011986129199961984 | 3.98986176840895 | 2.0320748022718194 |
| SmolLM2 PCs | 8.989912539504736e-12 | 2649855626.4689794 | 0.757981901473279 | 0.4484618175424465 | 0.6650175773213491 | 0.32437021066892396 |

Strict deduplication preserves the three main findings. The four headline probes yield large pooled e-values. Token-frequency conditioning attenuates all four under the global tilt (Confound #8), and Qwen norms retain evidence under separate tilts. In the primary split, all four $E_g$ fall below 20 and two remain above one. For Qwen norms, the highest-frequency bin contributes 5.172 to $\log E_s=3.802$. The other bins together contribute a negative log ratio. This concentration suggests heterogeneity across bins. It does not identify a causal mechanism. Two untrained PC probes also exceed the pooled threshold of 20. The comparisons are exploratory.

**Paired split sensitivity.** For seeds 20261215 through 20261225 we refit the four headline pretrained probes on matched splits of the 28,205 common articles (14,102 training and 14,103 evaluation). Token-frequency conditioning gave $E_g < E_{\rm pooled}$ in **44/44** comparisons. Pooled $E\ge20$ in **40/44**, compared with $E_g\ge20$ in **4/44**. For Qwen norms, separate tilts gave $E_s\ge20$ in **7/11** splits. Only **1/11** splits had all four $E_g<1$. These overlapping resplits measure sensitivity to the split rather than independent population replication.

**Correction from v1.0.0.** The previous heading regex admitted 486 table lines as headings. The extraction included 248 duplicate articles among 28,954 paragraph records. These audit counts describe the old extraction. Changing the heading boundaries also changes paragraph selection. The v1.0.0 JSON remains unchanged in [the results archive](results). In v1.0.1, `gamma_train` and `gamma_eval` use even-minus-odd parity (`+PARITY_SIGNS`), matching `gamma_lc`.

The [generator](python/run_llm_v101_clean.py) records the corpus order in [the row manifest](receipts/ordered_row_hashes_28230.txt). Each line gives the zero-based index, the first 16 hexadecimal digits of SHA-256 over the title, newline and paragraph, and the title. The JSON includes the full SHA-256 digest of the ordered list of these prefixes.

To repeat extraction, install NumPy, SciPy, PyTorch, datasets and transformers, then run `python3 python/run_llm_v101_clean.py` with access to the corpus and model weights. The archived driver writes its cache and receipts under `~/openai-math-lab/wave2_hidden_order/v101_clean/`. Set `out_dir` in a working copy to an unused directory to preserve previous outputs.

### Optional raw-data runs

[The study driver](python/brain_study.py) needs NumPy, SciPy, h5py, openpyxl, requests and PyTorch. Its `main` and `worm` modes fetch the Cambridge archive and Cook workbook, respectively, and check their sizes and hashes. Use a separate output directory to preserve the published files. The EEG run is computationally intensive. A CUDA installation is needed for the example below, and `--device cpu` is also supported.

```sh
out="$(mktemp -d)"
python3 -B python/brain_study.py worm --device cpu --cache "$out/cache" --out "$out/results"
python3 -B python/brain_study.py main --device cuda --batch 256 --cache "$out/cache" --out "$out/results"
mkdir -p "$out/python"
cp python/verify_chennu_exact_ipf.py "$out/python/"
python3 -O -E -B "$out/python/verify_chennu_exact_ipf.py"
```

To reproduce the archived Cambridge bounds, use the original `main.npz` (SHA-256 `dc8b8a6751a8d196c3cb909249b0211bc887bf64baa5a9c45e9de790e38d9584`). The archive is omitted from the bundle. With `A100_RESULTS` set to its absolute parent directory, the following commands use temporary input links and check the archive digest before reading it.

```sh
root="$PWD"
replay="$(mktemp -d)"
mkdir "$replay/results"
ln -s "$A100_RESULTS/main.npz" "$replay/results/main.npz"
ln -s "$root"/results/*.json "$replay/results/"
(
  cd "$replay"
  export A100_RESULTS="$replay/results"
  echo "dc8b8a6751a8d196c3cb909249b0211bc887bf64baa5a9c45e9de790e38d9584  main.npz" > Inputs.sha256
  (cd results && shasum -a 256 main.json oinfo_head2head.json order_ladder.json eegmmidb_n100_exact.json) >> Inputs.sha256
  python3 -O -E -B "$root"/python/*63/exact.py
  python3 -O -E -B "$root"/python/*63/bounds.py
  python3 -O -E -B "$root"/python/*64/verify.py
  "${NUMPY_PYTHON:-python3}" -O -E -B "$root"/python/*63/audit.py
)
```

The [White comparison](python/celegans_vs_gromov_delta.py) needs only the Python standard library and the [whole-animal graph](https://openworm.org/ConnectomeToolbox/White_whole_data/). The following commands verify the exact input and compare all three graph panels against the archived output.

```sh
out="$(mktemp -d)"
curl --fail --location https://raw.githubusercontent.com/openworm/ConnectomeToolbox/main/cect/data/aconnectome_white_1986_whole.csv -o "$out/white.csv"
echo "c8aac78756b71f6337629951e5f4211448e85d148f6db9b367b2cd0450bb403a  $out/white.csv" | shasum -a 256 -c -
WHITE_CSV="$out/white.csv" python3 -O -E -B python/celegans_vs_gromov_delta.py > "$out/white.stdout"
cmp "$out/white.stdout" receipts/celegans_vs_gromov_delta.stdout
```

No raw participant signals, hidden activations, pretrained weights or full surrogate arrays are included. Several cohort and model analyses are supplied as summary records only. The package alone cannot regenerate all empirical ranks.

## Citation and reuse

Published companions include [Paper 1](https://doi.org/10.5281/zenodo.25205987) ([updated release](https://zenodo.org/records/25212836)), [Paper 2](https://doi.org/10.5281/zenodo.25212221), [Paper 3](https://doi.org/10.5281/zenodo.25212492) and [Paper 4 on the five-party pentagram law](https://doi.org/10.5281/zenodo.25213404).

Use [CITATION.cff](CITATION.cff) for the software and its preferred paper citation. [Zenodo metadata](.zenodo.json) describes the software deposit. The software is licensed under MIT and the paper under CC BY 4.0. Cite the original data and model providers when reusing their work. Their own terms apply.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
