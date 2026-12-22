""" First-order formula satisfaction and categorical subobject grounding over Catlab C-sets.

Evaluates closed structural formulas over `Ob(C)` and `Hom(C)` on any `ACSet` by
interpreting variables of sort `c ∈ Ob(C)` over `parts(M, c)` and generating morphisms
`f ∈ Hom(C)` via `subpart(M, x, f)`.
"""
module Grounding

export grounding, satisfies

using Catlab
using Catlab.CategoricalAlgebra

using ..Formulas

# ---------------------------------------------------------------------------
# Schema Extraction & Formula Validation
# ---------------------------------------------------------------------------

function _extract_schema(M::ACSet)
  S = acset_schema(M)
  hom_types = Dict{Symbol,Tuple{Symbol,Symbol}}(f => (d, c) for (f, d, c) in homs(S))
  return (ob(S), hom_types)
end

function _infer_term_sort(
  τ::Term,
  hom_types::Dict{Symbol,Tuple{Symbol,Symbol}},
  env::Dict{Symbol,Symbol},
)::Symbol
  if τ isa Variable
    if !haskey(env, τ.name)
      error("Unbound variable: :$(τ.name)")
    end
    return env[τ.name]
  elseif τ isa HomApp
    if !haskey(hom_types, τ.hom)
      error("Unsupported morphism :$(τ.hom)")
    end
    dom_sort, codom_sort = hom_types[τ.hom]
    arg_sort = _infer_term_sort(τ.arg, hom_types, env)
    if arg_sort != dom_sort
      error("Morphism :$(τ.hom) expects argument of sort :$dom_sort, got :$arg_sort")
    end
    return codom_sort
  else
    error("Unsupported term $(typeof(τ))")
  end
end

function _validate_formula(
  ψ::Formula,
  obs::Vector{Symbol},
  hom_types::Dict{Symbol,Tuple{Symbol,Symbol}},
  env::Dict{Symbol,Symbol},
)::Nothing
  if ψ isa Union{Forall,Exists}
    name, sort = ψ.variable.name, ψ.variable.sort
    if !(sort in obs)
      error("Unknown sort :$sort")
    end
    prev_sort = get(env, name, nothing)
    env[name] = sort
    _validate_formula(ψ.body, obs, hom_types, env)
    if prev_sort === nothing
      delete!(env, name)
    else
      env[name] = prev_sort
    end
  elseif ψ isa Not
    _validate_formula(ψ.body, obs, hom_types, env)
  elseif ψ isa Union{And,Or,Implies,Iff}
    _validate_formula(ψ.left, obs, hom_types, env)
    _validate_formula(ψ.right, obs, hom_types, env)
  elseif ψ isa Equals
    left_sort = _infer_term_sort(ψ.left, hom_types, env)
    right_sort = _infer_term_sort(ψ.right, hom_types, env)
    if left_sort != right_sort
      error("Cannot compare terms of different sorts :$left_sort and :$right_sort")
    end
  else
    error("Unsupported formula $(typeof(ψ))")
  end
  return nothing
end

# ---------------------------------------------------------------------------
# Direct C-Set Evaluation
# ---------------------------------------------------------------------------

struct EvalContext{T<:ACSet}
  model::T
  env::Dict{Symbol,Int}
end

function _eval_term(ctx::EvalContext, τ::Term)::Int
  if τ isa Variable
    return ctx.env[τ.name]
  elseif τ isa HomApp
    return subpart(ctx.model, _eval_term(ctx, τ.arg), τ.hom)::Int
  else
    error("Unsupported term $(typeof(τ))")
  end
end

function _eval_quantifier(ctx::EvalContext, q::Union{Forall,Exists})::Bool
  name, sort = q.variable.name, q.variable.sort
  prev_val = get(ctx.env, name, nothing)
  result = q isa Forall
  for elem in parts(ctx.model, sort)
    ctx.env[name] = elem
    ok = _eval_formula(ctx, q.body)
    if q isa Exists && ok
      result = true
      break
    elseif q isa Forall && !ok
      result = false
      break
    end
  end
  if prev_val === nothing
    delete!(ctx.env, name)
  else
    ctx.env[name] = prev_val
  end
  return result
end

function _eval_formula(ctx::EvalContext, ψ::Formula)::Bool
  if ψ isa Equals
    return _eval_term(ctx, ψ.left) == _eval_term(ctx, ψ.right)
  elseif ψ isa Not
    return !_eval_formula(ctx, ψ.body)
  elseif ψ isa And
    return _eval_formula(ctx, ψ.left) && _eval_formula(ctx, ψ.right)
  elseif ψ isa Or
    return _eval_formula(ctx, ψ.left) || _eval_formula(ctx, ψ.right)
  elseif ψ isa Implies
    return !_eval_formula(ctx, ψ.left) || _eval_formula(ctx, ψ.right)
  elseif ψ isa Iff
    return _eval_formula(ctx, ψ.left) == _eval_formula(ctx, ψ.right)
  elseif ψ isa Union{Forall,Exists}
    return _eval_quantifier(ctx, ψ)
  else
    error("Unsupported formula $(typeof(ψ))")
  end
end

# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------

"""
    satisfies(M::ACSet, ϕ::Formula) -> Bool

Check whether `M` satisfies closed first-order formula `ϕ` over the objects and
morphisms of its schema. Validates `ϕ` against the schema of `M` before evaluation,
throwing an error on unbound variables, unknown sorts or morphisms (including `AttrType`
and `Attr`), or cross-sort equalities.
"""
function satisfies(M::ACSet, ϕ::Formula)::Bool
  obs, hom_types = _extract_schema(M)
  _validate_formula(ϕ, obs, hom_types, Dict{Symbol,Symbol}())
  ctx = EvalContext(M, Dict{Symbol,Int}())
  return _eval_formula(ctx, ϕ)
end

"""
    grounding(M::ACSet, ϕ::Formula) -> Subobject

Evaluate closed first-order formula `ϕ` on model C-set `M` inside the Heyting algebra
`Sub(M)` via the canonical homomorphism `2 → Sub(M)` (`⊤ ↦ ⊤_M`, `⊥ ↦ ⊥_M`), using
[`satisfies`](@ref). On the empty C-set, `Sub(M)` is the degenerate one-element Heyting
algebra (`⊥ = ⊤`).
"""
function grounding(M::ACSet, ϕ::Formula)::Subobject
  if satisfies(M, ϕ)
    obs = ob(acset_schema(M))
    return Subobject(M, NamedTuple(c => parts(M, c) for c in obs))
  end
  return Subobject(M)
end

end
