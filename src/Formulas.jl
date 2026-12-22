""" Abstract syntax trees and serialization for first-order logic over C-sets.
"""
module Formulas

export Variable, Term, HomApp, Formula, Quantifier,
  Forall, Exists, Not, Equals, And, Or, Implies, Iff,
  quantifier_prefix, to_string

"""
    Term

Abstract base type for first-order terms ([`Variable`](@ref), [`HomApp`](@ref)).
"""
abstract type Term end

"""
    Variable(name::Symbol, sort::Symbol)

Typed logical variable `name : sort` over an object `sort ∈ Ob(C)`.
Used both as an atomic variable term and as the bound variable in [`Quantifier`](@ref)s.
"""
struct Variable <: Term
  name::Symbol
  sort::Symbol
end

"""
    HomApp(hom::Symbol, arg::Term)

Generating morphism application term `hom(arg)` for `hom ∈ Hom(C)`.
"""
struct HomApp <: Term
  hom::Symbol
  arg::Term
end

"""
    Formula

Abstract base type for first-order formulas.
"""
abstract type Formula end

"""
    Quantifier <: Formula

Abstract base type for quantified formulas ([`Forall`](@ref), [`Exists`](@ref)).
"""
abstract type Quantifier <: Formula end

"""
    Forall(variable::Variable, body::Formula)

Universal quantification `∀x:S ϕ`.
"""
struct Forall <: Quantifier
  variable::Variable
  body::Formula
end

"""
    Exists(variable::Variable, body::Formula)

Existential quantification `∃x:S ϕ`.
"""
struct Exists <: Quantifier
  variable::Variable
  body::Formula
end

"""
    Not(body::Formula)

Logical negation `¬ϕ`.
"""
struct Not <: Formula
  body::Formula
end

"""
    Equals(left::Term, right::Term)

Term equality `t₁ = t₂`.
"""
struct Equals <: Formula
  left::Term
  right::Term
end

"""
    And(left::Formula, right::Formula)

Logical conjunction `ϕ ∧ ψ`.
"""
struct And <: Formula
  left::Formula
  right::Formula
end

"""
    Or(left::Formula, right::Formula)

Logical disjunction `ϕ ∨ ψ`.
"""
struct Or <: Formula
  left::Formula
  right::Formula
end

"""
    Implies(left::Formula, right::Formula)

Logical implication `ϕ ⟹ ψ`.
"""
struct Implies <: Formula
  left::Formula
  right::Formula
end

"""
    Iff(left::Formula, right::Formula)

Logical biconditional `ϕ ⟺ ψ`.
"""
struct Iff <: Formula
  left::Formula
  right::Formula
end

const BinaryConnective = Union{And,Or,Implies,Iff}

"""
    quantifier_prefix(ϕ::Formula) -> Tuple{Vector{Tuple{Symbol,Variable}}, Formula}

Peel leading quantifiers from `ϕ` from outer to inner scope, returning an ordered
prefix `[(:forall | :exists, var), ...]` and the remaining body formula (which is
the quantifier-free matrix when `ϕ` is in prenex normal form).
"""
function quantifier_prefix(ϕ::Formula)::Tuple{Vector{Tuple{Symbol,Variable}},Formula}
  prefix = Tuple{Symbol,Variable}[]
  while ϕ isa Union{Forall,Exists}
    kind = ϕ isa Forall ? :forall : :exists
    push!(prefix, (kind, ϕ.variable))
    ϕ = ϕ.body
  end
  return (prefix, ϕ)
end

_quantifier_symbol(::Forall) = '∀'
_quantifier_symbol(::Exists) = '∃'

_binary_op(::And) = " ∧ "
_binary_op(::Or) = " ∨ "
_binary_op(::Implies) = " ⟹ "
_binary_op(::Iff) = " ⟺ "

"""
    to_string(node::Union{Formula,Term}) -> String

Serialize a [`Formula`](@ref) or [`Term`](@ref) AST back to its canonical Unicode string syntax.
"""
function to_string(node::Term)::String
  if node isa Variable
    return string(node.name)
  elseif node isa HomApp
    return "$(node.hom)($(to_string(node.arg)))"
  else
    error("Unsupported term node: $(typeof(node))")
  end
end

function to_string(node::Formula)::String
  if node isa Union{Forall,Exists}
    q = _quantifier_symbol(node)
    return "$q$(node.variable.name):$(node.variable.sort) $(to_string(node.body))"
  elseif node isa Not
    return "¬$(to_string(node.body))"
  elseif node isa Equals
    return "($(to_string(node.left)) = $(to_string(node.right)))"
  elseif node isa BinaryConnective
    return "($(to_string(node.left))$(_binary_op(node))$(to_string(node.right)))"
  else
    error("Unsupported formula node: $(typeof(node))")
  end
end

end
