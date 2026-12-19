# Disjoint dual line triples for binary simplex codes (Pankov's Problem 13)

Zenodo (permanent record of the note): [doi.org/10.5281/zenodo.25424141](https://doi.org/10.5281/zenodo.25424141)

Note: [PDF](paper/Fong-Pankov-Problem-13.pdf). Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026.

**Source.** M. Pankov, arXiv:2612.19707, Problem 13.

`P026.main_theorem`: for every k ≥ 4 there are binary simplex codes S, S′ of dimension k on the same 2^k − 1 coordinates with S ∩ S′ = {0} whose dual designs share no line, answering the question as posed. **Scope:** the codes are arbitrary simplex codes; the question was asked while discussing a particular recursive construction, which is not used here.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P026.lean` against a pinned Mathlib, confirms that it contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P026.main_theorem` uses only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proof with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/pankov-simplex-codes
cd pankov-simplex-codes
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorem is machine-checked.
