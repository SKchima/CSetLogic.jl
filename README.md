# CSetLogic.jl

Write first-order logic formulas over C-sets in mathematical notation and evaluate them on [Catlab.jl](https://github.com/AlgebraicJulia/Catlab.jl) `ACSet`s with topos subobject grounding.

`CSetLogic.jl` connects syntactic first-order properties with categorical subobject semantics:

- **Readable formula syntax:** Write quantified sentences over schema objects (`V`, `E`, or any object in `Ob(C)`) and generating morphisms (`src`, `tgt`, `inv`, `refl`, ...) using `parse_formula`.
- **Categorical evaluation:** Test model satisfaction directly on any finite C-set or lift truth into the internal Heyting algebra of subobjects `Sub(M)`.

## Quick Example

```julia
using Catlab.Graphs
using CSetLogic

# Directed 2-cycle: 1 ⇄ 2
G = Graph(2)
add_edges!(G, [1, 2], [2, 1])

# "Every vertex has at least one outgoing edge"
ϕ = parse_formula("∀v:V ∃e:E (src(e) = v)")

satisfies(G, ϕ)       # true
sub = grounding(G, ϕ) # Subobject(G) inside Sub(G)

# Works on any Catlab C-set schema (e.g., SymmetricGraph, ReflexiveGraph)
SG = SymmetricGraph(2)
add_edge!(SG, 1, 2)
satisfies(SG, parse_formula("∀e:E (src(inv(e)) = tgt(e))")) # true
```

## Formula Language

| Construct           | Syntax                                           | Example                         |
| :------------------ | :----------------------------------------------- | :------------------------------ |
| **Quantifiers**     | `∀x:Ob`, `∃x:Ob` (for any object `Ob` of `C`)    | `∀v:V ∃e:E ...`                 |
| **Terms**           | Variables `x`, morphism applications `f(t)`      | `src(e1)`, `src(inv(e))`, `v1`  |
| **Atomic equality** | `(t₁ = t₂)`                                      | `(src(e) = v)`                  |
| **Connectives**     | `¬ϕ`, `(ϕ ∧ ψ)`, `(ϕ ∨ ψ)`, `(ϕ ⟹ ψ)`, `(ϕ ⟺ ψ)` | `((src(e) = u) ∧ (tgt(e) = v))` |

- Atomic equalities and binary connectives require enclosing parentheses (`(t₁ = t₂)`, `(ϕ ∧ ψ)`), while `∧` and `∨` may be chained inside a single pair of parentheses (`(ϕ₁ ∧ ϕ₂ ∧ ϕ₃)`).
- `satisfies` and `grounding` evaluate closed structural formulas over the objects and morphisms of any `ACSet`.

## Core API

- `parse_formula(str; default_sort = :V) -> Formula` — Parse a Unicode formula string into a syntax tree, assigning `default_sort` to unbound variables in open subformulas.
- `Variable`, `HomApp`, `Equals`, `Not`, `And`, `Or`, `Implies`, `Iff`, `Forall`, `Exists` — AST constructors for building and inspecting formulas programmatically.
- `satisfies(M::ACSet, ϕ::Formula) -> Bool` — Check whether C-set `M` satisfies closed sentence `ϕ`.
- `grounding(M::ACSet, ϕ::Formula) -> Subobject` — Compute the truth subobject of `ϕ` in the Heyting algebra `Sub(M)`.
- `quantifier_prefix(ϕ)`, `to_string(ϕ)` — Extract leading quantifiers and serialize ASTs.
