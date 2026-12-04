# A Lean-verified bound of 4.425 for Erdős Problem 708

**Charles Backman** · [Paper (PDF)](paper/erdos708_4425.pdf) · [LaTeX source](paper/erdos708_4425.tex) · [Lean 4 root module](lean-world1/Erdos708W1.lean)

For any set $A$ of $n$ distinct integers in $[2,M]$ and any interval $I$ of $M$ consecutive signed integers, there is a subset $T$ of distinct positions in $I$ whose product is divisible by the product of $A$, with

$$
|T| \le \left\lfloor\frac{177n}{40}\right\rfloor + \pi(9n).
$$

Here $\pi(x)$ counts primes at most $x$. Taking the worst case gives $g(n) \le (4.425 + o(1))n$, improving Hanchu Huang's December 3, 2026 bound of $4.45$ and John Tripodo's Lean-verified bound of $6$. The conjectured asymptotic coefficient is $2$. [Erdős Problem #708](https://www.erdosproblems.com/708)

## What Lean 4 checks

The theorem `Erdos708W1.erdos708_world1_unconditional` has type `Erdos708W1.CoveringStatement`. The proof combines a weighted interval-hinge inequality with a rounding argument that selects distinct positions. The finite kernel replay checks 1,663 ordinary rows, 6,179 anchor rectangles, 32 anchor overflows, and 17 ordinary tail slabs (7,891 cells total), plus 32 additional contractions covering the infinite anchor tails. The largest combined charge is $997{,}553{,}330 / 10^9$ in $(37/40, 19/20]$.

- [Theorem statement](lean-world1/Erdos708W1/Defs.lean)
- [Final replay proof](lean-world1/Erdos708W1/Replay/All.lean)
- [Compressed certificate (JSON)](certificate/phase20_177_40.json)
- [Build & axiom audit report](certificate/phase20b3_report.md)

The Lean 4.19.0 project contains 555 Lean source files, builds with **zero errors and zero warnings**, contains **no `sorry`, `admit`, custom `axiom`, or `native_decide`**, and depends strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Reproduce the Lean 4 theorem

Install Git and `elan` (with `elan` executables on your `PATH`). From the repository root:

**POSIX shell**

```sh
cd lean-world1
lean --version
lake exe cache get
lake build
printf '%s\n' 'import Erdos708W1' '#check Erdos708W1.erdos708_world1_unconditional' '#print axioms Erdos708W1.erdos708_world1_unconditional' | lake env lean --stdin
```

**PowerShell**

```powershell
Set-Location lean-world1
lean --version
lake exe cache get
lake build
@('import Erdos708W1', '#check Erdos708W1.erdos708_world1_unconditional', '#print axioms Erdos708W1.erdos708_world1_unconditional') | lake env lean --stdin
```

Expected final output:

```text
Erdos708W1.erdos708_world1_unconditional : Erdos708W1.CoveringStatement
'Erdos708W1.erdos708_world1_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Exact-rational Python follow-up (`c = 4.229` & restricted sub-3 hinges)

The `python-followup/` directory contains standalone exact rational (`gmpy2`) verification scripts for subsequent work not yet formalized in Lean:

- **Universal exact-rational replay (`c = 4229/1000 = 4.229`):** Gives $g(n) \le \lfloor 4229n/1000 \rfloor + \pi(9n)$ across 14,051 ordinary payment boxes, peak charge $999{,}999{,}990 / 10^9$ ([exact output](python-followup/phase26_universal.txt)).
- **Restricted sub-3 hinges** ([report](python-followup/phase26_report.md)): For a sufficiently small light weight cap $d > 0$, proves the interval hinge at **$c = 23/8 = 2.875$** for unbounded simultaneous unit-weight exceptional primes, at **$c = 3$** for unbounded simultaneous positive exceptional weights $\ge 23/25$, and at **$c = 74/25 = 2.96$** for up to three arbitrary positive exceptional primes per source.

Reproduce the restricted exact-rational checks (requires Python 3 + `gmpy2`):

```sh
cd python-followup
python -B phase26_verify.py track-two
```

## License and attribution

This work is licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)** ([LICENSE](LICENSE)). The analytic argument and parts of the exposition adapt Hanchu Huang's December 3, 2026 preprint *"A coefficient of 4.45 for the Erdős–Surányi interval product problem"* ([hexagon:2612.00319v1](https://hexagonmath.org/2612.00319v1)) and its computational supplement ([doi:10.5281/zenodo.24784007](https://doi.org/10.5281/zenodo.24784007)) under CC BY 4.0.
