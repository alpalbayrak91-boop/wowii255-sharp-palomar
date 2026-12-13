# Written on the Wall II — Conjecture 255 (Sharp Fixed Total Domination Bound)

Standalone Lean 4 / Mathlib formalization of `WrittenOnTheWallII.GraphConjecture255.conjecture255.variants.fixed_total_domination_sharp` from `FormalConjectures/WrittenOnTheWallII/GraphConjecture255.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (commit `eef6dee9d889a551dba1d506a43599ff56dd5291`).

## Statement

For every integer `t >= 2` and every real `c > t / (t - 1)`, there exists a finite connected simple graph `G` with total domination number `gamma_t(G) = t` such that

`t * maxEdgeNeighborhood(G) < c * |center(G)|`.

This shows that the constant `t / (t - 1)` in `conjecture255.variants.fixed_total_domination` is sharp for every `t >= 2`.

## Proof Overview (`Solution.lean`)

- **Case `t = 2`**: The complete graph `K_2` (`⊤ : SimpleGraph (Fin 2)`) is connected with `totalDominationNumber = 2`, `maxEdgeNeighborhood <= 2`, and `center.ncard = 2`, giving `2 * maxEdgeNeighborhood(K_2) <= 4 < c * 2` for every `c > 2`.
- **Case `t >= 3`** (`k = t - 1 >= 2`): We construct the explicit finite graph family `sharpGraph k m` on `Vert k m` (`1 + k + k * m^2` vertices: one `root`, `k` hubs `hub i`, and `k` grids `grid i p q` of size `m x m`).
  - `root` is adjacent to every `hub i`; each `hub i` is adjacent to all `grid i p q` in its sector; distinct grid vertices are adjacent iff they share row `p` or column `q` (across any sectors).
  - Every vertex has eccentricity `2`, so `sharpGraph k m` is connected and `center = Set.univ` (`center.ncard = 1 + k + k * m^2`).
  - By a two-case pigeonhole argument on `root ∈ D` vs `root ∉ D`, `totalDominationNumber = k + 1 = t` for `k < m`.
  - For `2 * k <= m`, `maxEdgeNeighborhood <= m^2 + 2 * k * m + k + 2`.
  - Choosing `m = max m₀ (2 * k + 2)` with `m₀ > (k + 1)(3k + 2) / (c * k - (k + 1))` yields `(t * maxEdgeNeighborhood G : ℝ) < c * G.center.ncard`.

## Repository Structure

| File | Description |
| --- | --- |
| `Defs.lean` | Verbatim definitions `SimpleGraph.IsTotalDominating`, `SimpleGraph.IsTotalNDominatingSet`, `SimpleGraph.totalDominationNumber`, and `maxEdgeNeighborhood` from `formal-conjectures` |
| `Challenge.lean` | Verbatim target theorem signature (`sorry` body) |
| `Solution.lean` | Complete Lean 4 proof (0 `sorry`, standard axioms only) |
| `comparator.json` | Palomar Comparator configuration (`propext`, `Quot.sound`, `Classical.choice`) |
| `formalization.yaml` | Palomar v0.4 metadata |

## Verification

```bash
lake build Defs Challenge Solution
lake comparator
```

Verified on Lean `v4.37.0-rc1` (`mathlib` rev `6ebcce37335bcb6bca64596e5d57bb3035648030`) with zero `sorry`, standard axioms (`[propext, Classical.choice, Quot.sound]`), and 3-kernel `lake comparator` acceptance (`Lean default`, `nanoda_bin`, `con-ron`).
