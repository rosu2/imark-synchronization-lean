# Synchronization in i-Mark with two divisors and sharp bounds for eight games

**AI-led research project directed by Takashi Yamashita, Japan · 24 December 2026**

[Preprint with technical appendix (PDF)](IMark.pdf) · [Read online](00-IMark.md) · [Lean files (ZIP)](IMark-Lean.zip) · [Checksums](SHA256SUMS)

For subtraction by one and divisors $2 \le u < d$, guesses agree with the true Grundy sequence from offset $4u+2$ onwards, assuming correct division inputs. The least common bounds for $u=2$ and $u=3$ are 10 and 14. These bounds need not be optimal for every pair.

[Nivasch and Rubinstein, Table 1](https://arxiv.org/html/2503.23196v1#S4) previously reported all eight individual values experimentally. This work gives proofs. It is a preprint without journal peer review or a claim of priority. Earlier or equivalent results may exist.

## Scope and verification

AI systems including Codex and Dot developed the arguments, produced the formalizations, checked the results and prepared the manuscript under human project direction. Independent checks here refer to separate AI-assisted checks. Two of the eight Lean builds were independently repeated (IMark10 and IMark). The other six received separate checks of the mathematics, source and saved outputs. The general bound combines the mathematical statements of IMarkAll.convergence and IMarkPair.convergence, which use distinct definitions.

With Lean 4.36.0 and its standard library, run in this directory

```sh
shasum -a 256 -c SHA256SUMS
for f in IMark*.lean; do
  lean -j1 -DwarningAsError=true "$f" || exit 1
done
```

The manifest covers the 13 original research files. README.md and CITATION.cff are repository metadata added separately.

[Rights statement](RIGHTS.txt). No additional reuse license is granted.
