# CSetLogic.jl

```@docs
CSetLogic
```

## Quick Example

```julia
using Catlab.Graphs
using CSetLogic

G = Graph(2)
add_edges!(G, [1, 2], [2, 1])

ϕ = parse_formula("∀v:V ∃e:E (src(e) = v)")

satisfies(G, ϕ)       # true
sub = grounding(G, ϕ) # Subobject(G) inside Sub(G)
```

## API Reference

```@autodocs
Modules = [CSetLogic.Formulas, CSetLogic.Parsers, CSetLogic.Grounding]
Private = false
```
