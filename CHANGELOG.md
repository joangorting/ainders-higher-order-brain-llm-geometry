# Changelog

## v1.0.1 · 15 December 2026

**Correction from v1.0.0.** The previous heading regex admitted 486 table lines as headings. The extraction included 248 duplicate articles among 28,954 paragraph records. These audit counts describe the old extraction. Changing the heading boundaries also changes paragraph selection. The v1.0.0 JSON remains unchanged in [the results archive](results). In v1.0.1, `gamma_train` and `gamma_eval` use even-minus-odd parity (`+PARITY_SIGNS`), matching `gamma_lc`.

The [generator](python/run_llm_v101_clean.py) records the corpus order in [the row manifest](receipts/ordered_row_hashes_28230.txt). Each line gives the zero-based index, the first 16 hexadecimal digits of SHA-256 over the title, newline and paragraph, and the title. The JSON includes the full SHA-256 digest of the ordered list of these prefixes.

The corrected parser requires blank lines around top-level headings and preserves internal equals signs. Deduplication by normalized title and opening paragraph leaves 28,230 distinct eligible paragraphs. After 33-token-prefix deduplication, 28,205 articles remain common to all three tokenizers.

Strict deduplication preserves the three main findings. The four headline probes yield large pooled e-values. Token-frequency conditioning attenuates all four under the global tilt (Confound #8), and Qwen norms retain evidence under separate tilts. In the primary split, all four $E_g$ fall below 20 and two remain above one. For Qwen norms, the highest-frequency bin contributes 5.172 to $\log E_s=3.802$. The other bins together contribute a negative log ratio. This concentration suggests heterogeneity across bins. It does not identify a causal mechanism.

**Paired split sensitivity.** For seeds 20261215 through 20261225 we refit GPT-2 PCs, Qwen norms, SmolLM2 norms and SmolLM2 PCs on matched splits of the 28,205 common articles (14,102 training and 14,103 evaluation). Token-frequency conditioning gave $E_g < E_{\rm pooled}$ in **44/44** comparisons. Pooled $E\ge20$ in **40/44**, compared with $E_g\ge20$ in **4/44**. For Qwen norms, separate tilts gave $E_s\ge20$ in **7/11** splits. Only **1/11** splits had all four $E_g<1$. These overlapping resplits measure sensitivity to the split rather than independent population replication.

[Section 8.5](PAPER.md#85-article-level-audit-and-token-frequency-conditioning) reports the [clean primary split](results/llm_v101_clean_dedup.json), including the untrained controls. The historical SmolLM2 PC global product under norm deciles rounds to 22.96. The [verifier](python/verify_empirical_receipts.py) now checks 20 empirical receipts, including all 358 retained clean strata. The 92 Lean v4.34.1 files and 111 theorem declarations are unchanged.
