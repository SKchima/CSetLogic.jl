""" Two-pass lexer and recursive-descent parser for first-order formulas.
"""
module Parsers

export parse_formula

using ..Formulas

abstract type Token end

struct ForallToken <: Token end
struct ExistsToken <: Token end
struct NotToken <: Token end
struct AndToken <: Token end
struct OrToken <: Token end
struct ImpliesToken <: Token end
struct IffToken <: Token end
struct EqualsToken <: Token end
struct LParenToken <: Token end
struct RParenToken <: Token end
struct ColonToken <: Token end
struct EOFToken <: Token end

struct IdentToken <: Token
  name::Symbol
end

# ---------------------------------------------------------------------------
# Pass 1: Lexer
# ---------------------------------------------------------------------------

const CHAR_TOKENS = Dict{Char,Token}(
  '∀' => ForallToken(),
  '∃' => ExistsToken(),
  '¬' => NotToken(),
  '∧' => AndToken(),
  '∨' => OrToken(),
  '⟹' => ImpliesToken(),
  '⟺' => IffToken(),
  '=' => EqualsToken(),
  '(' => LParenToken(),
  ')' => RParenToken(),
  ':' => ColonToken(),
)

""" Tokenize a Unicode first-order formula string into a `Vector{Token}`.
"""
function lexer(input::AbstractString)::Vector{Token}
  tokens = Token[]
  i = firstindex(input)
  last = lastindex(input)

  while i <= last
    c = input[i]
    if isspace(c)
      i = nextind(input, i)
    elseif haskey(CHAR_TOKENS, c)
      push!(tokens, CHAR_TOKENS[c])
      i = nextind(input, i)
    elseif isletter(c)
      start = i
      while i <= last && (isletter(input[i]) || isdigit(input[i]) || input[i] == '_')
        i = nextind(input, i)
      end
      name = Symbol(input[start:prevind(input, i)])
      push!(tokens, IdentToken(name))
    else
      error("Invalid character '$c'")
    end
  end

  return tokens
end

# ---------------------------------------------------------------------------
# Pass 2: Recursive-Descent Parser
# ---------------------------------------------------------------------------

mutable struct ParserState
  tokens::Vector{Token}
  pos::Int
  env::Dict{Symbol,Symbol}
  default_sort::Symbol
end

function _peek(p::ParserState)::Token
  if p.pos <= length(p.tokens)
    return p.tokens[p.pos]
  end
  return EOFToken()
end

function _advance!(p::ParserState)::Token
  tok = _peek(p)
  p.pos += 1
  return tok
end

function _expect!(p::ParserState, ::Type{T})::T where {T<:Token}
  tok = _advance!(p)
  if !(tok isa T)
    error("Expected $T, got $tok")
  end
  return tok
end

function _parse_term!(p::ParserState)::Term
  name = _expect!(p, IdentToken).name
  if _peek(p) isa LParenToken
    _advance!(p)
    arg = _parse_term!(p)
    _expect!(p, RParenToken)
    return HomApp(name, arg)
  end
  return Variable(name, get(p.env, name, p.default_sort))
end

function _parse_quantifier!(p::ParserState, quant_tok::Union{ForallToken,ExistsToken})::Formula
  name = _expect!(p, IdentToken).name
  _expect!(p, ColonToken)
  sort = _expect!(p, IdentToken).name
  var = Variable(name, sort)

  prev_sort = get(p.env, name, nothing)
  p.env[name] = sort
  body = _parse_formula!(p)
  if prev_sort === nothing
    delete!(p.env, name)
  else
    p.env[name] = prev_sort
  end

  if quant_tok isa ForallToken
    return Forall(var, body)
  else
    return Exists(var, body)
  end
end

function _parse_paren!(p::ParserState)::Formula
  if _peek(p) isa IdentToken
    left = _parse_term!(p)
    _expect!(p, EqualsToken)
    right = _parse_term!(p)
    _expect!(p, RParenToken)
    return Equals(left, right)
  end

  expr = _parse_formula!(p)
  if _peek(p) isa RParenToken
    _advance!(p)
    return expr
  end

  op = _advance!(p)
  if op isa AndToken || op isa OrToken
    node_type = op isa AndToken ? And : Or
    expr = node_type(expr, _parse_formula!(p))
    while _peek(p) == op
      _advance!(p)
      expr = node_type(expr, _parse_formula!(p))
    end
  elseif op isa ImpliesToken
    expr = Implies(expr, _parse_formula!(p))
  elseif op isa IffToken
    expr = Iff(expr, _parse_formula!(p))
  else
    error("Unexpected operator: $op")
  end

  _expect!(p, RParenToken)
  return expr
end

function _parse_formula!(p::ParserState)::Formula
  tok = _advance!(p)

  if tok isa NotToken
    return Not(_parse_formula!(p))
  elseif tok isa ForallToken || tok isa ExistsToken
    return _parse_quantifier!(p, tok)
  elseif tok isa LParenToken
    return _parse_paren!(p)
  elseif tok isa EOFToken
    error("Unexpected end of input")
  else
    error("Unexpected token: $tok")
  end
end

""" Parse a sequence of `Token`s produced by `lexer` into a [`Formula`](@ref) AST,
assigning `default_sort` to unbound variables.
"""
function parser(tokens::Vector{Token}; default_sort::Symbol = :V)::Formula
  p = ParserState(tokens, 1, Dict{Symbol,Symbol}(), default_sort)
  formula = _parse_formula!(p)
  _expect!(p, EOFToken)
  return formula
end

# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------

"""
    parse_formula(input::AbstractString; default_sort::Symbol = :V) -> Formula

Tokenize and parse a Unicode first-order formula string into a [`Formula`](@ref) AST.
Unbound free variables in open subformulas receive `default_sort`.

Supported syntax:
- Terms: variables `x` and morphism applications `f(t)`
- Atomic equality: `(t₁ = t₂)`
- Negation and quantifiers: `¬ϕ`, `∀x:S ϕ`, `∃x:S ϕ`
- Binary connectives (parenthesized): `(ϕ ∧ ψ)` and `(ϕ ∨ ψ)` (chainable), `(ϕ ⟹ ψ)`, `(ϕ ⟺ ψ)`
"""
function parse_formula(input::AbstractString; default_sort::Symbol = :V)::Formula
  return parser(lexer(input); default_sort=default_sort)
end

end
