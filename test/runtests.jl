using Test
using CSetLogic

@testset "Public API Surface" begin
  expected = Set([
    :CSetLogic,
    :Variable,
    :Term,
    :HomApp,
    :Formula,
    :Quantifier,
    :Forall,
    :Exists,
    :Not,
    :Equals,
    :And,
    :Or,
    :Implies,
    :Iff,
    :quantifier_prefix,
    :to_string,
    :parse_formula,
    :grounding,
    :satisfies,
  ])
  @test Set(names(CSetLogic)) == expected
end

@testset "Formulas" begin
  include("Formulas.jl")
end

@testset "Parsers" begin
  include("Parsers.jl")
end

@testset "Grounding" begin
  include("Grounding.jl")
end
