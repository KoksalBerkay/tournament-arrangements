# Pivot rounding for tournament arrangements

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007)

For every tournament and every set of nonnegative real pair weights, some linear order has at most the tournament's weighted arrangement cost. An exact pivot-averaging formula for row Hamming distances also yields a single distribution on orders that controls every pair distance in expectation. For real skew-symmetric matrices with entries in [−1, 1], this gives entrywise Gram domination by a convex combination of Gram matrices of linear orders.

These results answer Conjectures 6.1 and 6.4 of [Pelsmajer, Schaefer, and Štefankovič](https://doi.org/10.1007/s00453-009-9343-y). The [manuscript](paper/Denktas%20-%20Pivot%20rounding%20for%20tournament%20arrangements.pdf) proves both results using the pivot partition from KwikSort.

[Zenodo preprint · DOI 10.5281/zenodo.25349310](https://doi.org/10.5281/zenodo.25349310)

## Lean verification

Use [Elan](https://github.com/leanprover/elan). The repository pins Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository root, fetch the Mathlib build cache and check the proofs and axiom dependencies.

~~~sh
lake exe cache get
./check.sh
~~~

| Declaration in `TournamentArrangement` | Statement |
| --- | --- |
| `averaging_identity` | Exact pivot-averaging identity |
| `exists_linear_arrangement_le` | Weighted rounding to a linear arrangement |
| `tournament_linear_threshold_equivalence` | Equality at every weighted decision threshold |
| `algorithmica_conjecture_6_1` | Graph decision equivalence for the original two-step path cost |
| `gram_tournament_mem_belowHull` | Simultaneous Gram domination for tournaments |
| `algorithmica_conjecture_6_4` | Bounded real skew-matrix theorem with permutation-matrix conjugation |

[AXIOMS.txt](AXIOMS.txt) records the output of [the axiom audit](lean/Audit.lean). The audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## Manuscript and citation

Compile the source with `latexmk -pdf -cd paper/tournament-arrangements.tex`. Use [CITATION.cff](CITATION.cff) for citation details. The manuscript and accompanying package are licensed under [CC BY 4.0](LICENSE).
