# Irrationality of √2

[SqrtTwo.lean](SqrtTwo.lean) proves that no rational number casts to
`Real.sqrt 2`. It derives the parity of the numerator and denominator
from their squares and contradicts the fraction's coprimality.

Run `lake build SqrtTwo` from the repository root. The following command
reruns Lean and prints the axiom report.

```sh
lake env lean -DwarningAsError=true projects/sqrt-two/SqrtTwo.lean
```

The proof was checked with Lean 4.19.0 and Mathlib v4.19.0. The compiler exited
with status 0 and printed:

```text
'ElementarySqrtTwo.sqrt_two_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
```
