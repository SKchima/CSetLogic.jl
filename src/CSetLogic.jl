""" First-order logic syntax, parser, and categorical subobject grounding over Catlab C-sets.
"""
module CSetLogic

include("Formulas.jl")
include("Parsers.jl")
include("Grounding.jl")

using .Formulas
using .Parsers
using .Grounding

export Variable, Term, HomApp, Formula, Quantifier,
  Forall, Exists, Not, Equals, And, Or, Implies, Iff,
  quantifier_prefix, to_string,
  parse_formula,
  grounding, satisfies

end
