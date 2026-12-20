module

@[expose] public section

/-!
# Preface

Organizational entry for `polish-space/src/polish-space-book/preface.md`.

## Terminology and notation

The preface mostly fixes global notation rather than proving mathematical
claims. The corresponding Lean objects are usually mathlib primitives or syntax.

| Book notation | Lean counterpart |
| --- | --- |
| `A \IncludedIn B` | predicate `Set.Subset A B` |
| `A \StrictlyIncludedIn B` | proper subset order on sets |
| `\PowerSet{A}` | `Set alpha` for a type carrier; `Set.powerset A` or `{s : Set alpha // s ⊆ A}` on `Set alpha`; `ZFSet.powerset A` in ZFC models |
| `\SetDifference{A}{B}` | `A \ B`, with definition `Set.diff A B` |
| `A \disjointUnion B` | tagged sums `Sum alpha beta` |
| `\ExternalDisjointUnion_{i\in I} A_i` | indexed `Sigma`/topological sum |
| `A \internalDisjointUnion B` | `Set.union A B` plus disjointness |
| `\InternalDisjointUnion_{i\in I} A_i` | `Set.iUnion A` plus disjointness |
| `\NN`, `\ZZ`, `\QQ`, `\R` | `Nat`, `Int`, `Rat`, `Real` |
| `\RestrictedSet{P}{\le t}` and variants | `setOf`, `Set.Iic`, `Set.Ici`, `Set.Iio`, `Set.Ioi` |
| `\Ball{x}{r}`, `\MetricBall{d}{x}{r}`, `\AmbientBall{X}{x}{r}` | `Metric.ball x r` |
| `\Closure{A}` | `closure A` |
| `\Diameter{A}` | `Metric.diam A` for bounded sets; `Metric.ediam A` for the extended diameter |
| ordinals | `Ordinal` |
| `\PartialFunctionMap{f}{X}{Y}` | usually a domain predicate/subtype, or `Part` when partiality is the object |
| `\RelationComposition{S}{R}` | `Relation.Comp R S` |
| function composition | `Function.comp g f` |
| `\InjectionMap{f}{X}{Y}` | `Function.Injective f` |
| `\SurjectionMap{f}{X}{Y}` | `Function.Surjective f` |
| `\funcspace{B}{A}` | function types `B -> A` |
| `\seqPower{A}{n}` | functions `Fin n -> A` |
| `\restrict{f}{A}` | `Set.restrict A f` |
-/

namespace PolishSpaceBook

end PolishSpaceBook
