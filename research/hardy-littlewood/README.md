# Hardy–Littlewood research notes at shift two

These working notes study the twin-prime case of the first Hardy–Littlewood conjecture. The main question left open is whether the signed prime–prime contribution is `o(X)` on the sharp frequency block around `X^(1/5)`. The full conjecture remains open in this work.

## Where to start

- The Lean declarations at the beginning of the file cover divisor identities, cofactor parametrizations, sieve comparisons, and modular reciprocity. The `#print axioms` commands record the dependencies of selected results. [Lean source](HardyTwinTruncation.lean)
- The signed-cancellation argument studies a family of composites whose medium-prime products just exceed `X^0.06`. It records the restrictions on the prime factors and the range where the estimate holds. [Signed cancellation](HardyTwinTruncation.lean#L2842)
- The next argument applies upper and lower sieves in both coordinates and tracks the errors as the factor ranges widen. [Two sieve gaps](HardyTwinTruncation.lean#L2997)
- The final section treats frequency intervals with sharp endpoints. It explains how changing the auxiliary sieve cutoff isolates the prime–prime term and why the conclusion for that cutoff leaves a separate question at the original cutoff. [Sharp intervals](HardyTwinTruncation.lean#L3074) · [Alternative cutoff](HardyTwinTruncation.lean#L3159)

The asymptotic estimates are written as Lean comments and remain subject to mathematical review. The Lean check applies to the declarations.

## Reproduce the Lean check

Use Lean `v4.33.1` and a built checkout of [Formal Conjectures at commit `9097e2f`](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From the root of that checkout, pass the absolute path of this branch's Lean file to Lake.

```sh
lake env lean -j 1 /absolute/path/to/open-math-agents/research/hardy-littlewood/HardyTwinTruncation.lean
```
