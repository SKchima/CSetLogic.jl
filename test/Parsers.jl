module TestParsers

using Test
using CSetLogic

@testset "Formula Parsing and AbstractString Support" begin
  input = "∃v1:V ∃v2:V ∃e1:E ((src(e1) = v1) ∧ (tgt(e1) = v2))"
  ϕ = parse_formula(input)
  @test ϕ isa Exists
  @test ϕ.variable == Variable(:v1, :V)
  @test ϕ.body isa Exists
  @test ϕ.body.body isa Exists
  @test ϕ.body.body.body isa And
  @test ϕ.body.body.body.left == Equals(HomApp(:src, Variable(:e1, :E)), Variable(:v1, :V))
  @test ϕ.body.body.body.right == Equals(HomApp(:tgt, Variable(:e1, :E)), Variable(:v2, :V))

  # SubString input with surrounding whitespace and custom default_sort
  @test parse_formula(strip("  (v1 = v2)  ")) == Equals(Variable(:v1, :V), Variable(:v2, :V))
  @test parse_formula("(p1 = p2)"; default_sort=:Place) ==
    Equals(Variable(:p1, :Place), Variable(:p2, :Place))

  # Redundant grouping parentheses
  @test parse_formula("((v1 = v2))") == Equals(Variable(:v1, :V), Variable(:v2, :V))
  @test parse_formula("(∀v:V (v = v))") == Forall(Variable(:v, :V), Equals(Variable(:v, :V), Variable(:v, :V)))
  @test parse_formula("(¬(v1 = v2))") == Not(Equals(Variable(:v1, :V), Variable(:v2, :V)))

  # Biconditional and dense input without optional whitespace
  @test parse_formula("((v1 = v2) ⟺ (v2 = v1))") ==
    Iff(Equals(Variable(:v1, :V), Variable(:v2, :V)), Equals(Variable(:v2, :V), Variable(:v1, :V)))
  @test parse_formula("∀v:V∃e:E¬(src(e)=v)") ==
    Forall(Variable(:v, :V), Exists(Variable(:e, :E), Not(Equals(HomApp(:src, Variable(:e, :E)), Variable(:v, :V)))))

  # Identifiers with underscores, digits, and Unicode letters
  @test parse_formula("∀v_1:V_sort (α_1 = v_1)") ==
    Forall(Variable(:v_1, :V_sort), Equals(Variable(:α_1, :V), Variable(:v_1, :V_sort)))
end

@testset "Lexical Sort Resolution, Shadowing, and C-Set Morphisms" begin
  ϕ_edge = parse_formula("∃e1:E ∃e2:E (e1 = e2)")
  @test ϕ_edge == Exists(
    Variable(:e1, :E),
    Exists(Variable(:e2, :E), Equals(Variable(:e1, :E), Variable(:e2, :E))),
  )

  # Nested shadowing restores outer sort after inner quantifier scope ends
  ϕ_shadow = parse_formula("∀x:E ((∃x:V (x = x)) ∧ (x = x))")
  @test ϕ_shadow.body isa And
  @test ϕ_shadow.body.left.body == Equals(Variable(:x, :V), Variable(:x, :V))
  @test ϕ_shadow.body.right == Equals(Variable(:x, :E), Variable(:x, :E))

  # Quantifier scope does not leak into sibling branches
  ϕ_sibling = parse_formula("((∀x:E (x = x)) ∧ (x = x))")
  @test ϕ_sibling.left.body == Equals(Variable(:x, :E), Variable(:x, :E))
  @test ϕ_sibling.right == Equals(Variable(:x, :V), Variable(:x, :V))

  # Composed C-set morphism application terms f(g(x)) and arbitrary sorts
  ϕ_comp = parse_formula("∀e:E (src(inv(e)) = tgt(e))")
  @test ϕ_comp.body == Equals(HomApp(:src, HomApp(:inv, Variable(:e, :E))), HomApp(:tgt, Variable(:e, :E)))
  @test to_string(ϕ_comp) == "∀e:E (src(inv(e)) = tgt(e))"

  ϕ_cset = parse_formula("∀p:Place ∃t:Transition (in(t) = p)")
  @test ϕ_cset.variable == Variable(:p, :Place)
  @test ϕ_cset.body.body == Equals(HomApp(:in, Variable(:t, :Transition)), Variable(:p, :Place))
end

@testset "Non-Prenex Quantifiers After Negation and Binary Connectives" begin
  v = Variable(:v, :V)
  e = Variable(:e, :E)

  @test parse_formula("¬∃v:V (v = v)") == Not(Exists(v, Equals(v, v)))
  @test parse_formula("¬∀e:E (src(e) = tgt(e))") ==
    Not(Forall(e, Equals(HomApp(:src, e), HomApp(:tgt, e))))
  @test parse_formula("∀v:V ¬∃e:E (src(e) = v)") ==
    Forall(v, Not(Exists(e, Equals(HomApp(:src, e), v))))

  ϕ_rhs = parse_formula("∀v:V ((v = v) ⟹ ∃e:E (src(e) = v))")
  @test ϕ_rhs == Forall(v, Implies(Equals(v, v), Exists(e, Equals(HomApp(:src, e), v))))
  @test to_string(ϕ_rhs) == "∀v:V ((v = v) ⟹ ∃e:E (src(e) = v))"

  @test parse_formula("(∀v:V (v = v) ∧ ∃e:E (e = e))") ==
    And(Forall(v, Equals(v, v)), Exists(e, Equals(e, e)))

  ϕ_mixed = parse_formula("(¬∃v:V (v = v) ∨ ∀e:E (src(e) = tgt(e)))")
  @test ϕ_mixed ==
    Or(Not(Exists(v, Equals(v, v))), Forall(e, Equals(HomApp(:src, e), HomApp(:tgt, e))))
  @test to_string(ϕ_mixed) == "(¬∃v:V (v = v) ∨ ∀e:E (src(e) = tgt(e)))"
end

@testset "Round-Trip Serialization and Chained Operators" begin
  for input in (
    "∃v1:V ∀e1:E ((src(e1) = v1) ⟹ (tgt(e1) = v1))",
    "∀v1:V ∀v2:V ((v1 = v2) ⟺ (v2 = v1))",
    "∀e1:E ∀e2:E ((v1 = v2) ⟹ (((v2 = v3) ∨ (v1 = v3)) ⟺ ((v1 = v2) ∧ (e1 = e2))))",
    "¬(v1 = v2)",
  )
    ϕ = parse_formula(input)
    @test to_string(ϕ) == input
    @test parse_formula(to_string(ϕ)) == ϕ
  end

  # N-ary chained conjunctions and disjunctions inside parentheses (left-associative)
  ϕ_chain_and = parse_formula("((v1 = v2) ∧ (v2 = v3) ∧ (v3 = v1))")
  @test ϕ_chain_and isa And
  @test ϕ_chain_and.left isa And
  @test ϕ_chain_and.right == Equals(Variable(:v3, :V), Variable(:v1, :V))

  ϕ_chain_or = parse_formula("((v1 = v2) ∨ (v2 = v3) ∨ (v3 = v1))")
  @test ϕ_chain_or isa Or
  @test ϕ_chain_or.left isa Or
  @test ϕ_chain_or.right == Equals(Variable(:v3, :V), Variable(:v1, :V))

  # Multiline formula string
  ϕ_multi = parse_formula("""
  ∀v:V (
    (v = v) ∧ ¬¬(v = v)
  )
  """)
  @test ϕ_multi isa Forall
end

@testset "Two-Pass Lexer and Parser Internals" begin
  P = CSetLogic.Parsers

  tokens = P.lexer("∀v:V ∃e:E (src(e) = v)")
  @test tokens == [
    P.ForallToken(),
    P.IdentToken(:v),
    P.ColonToken(),
    P.IdentToken(:V),
    P.ExistsToken(),
    P.IdentToken(:e),
    P.ColonToken(),
    P.IdentToken(:E),
    P.LParenToken(),
    P.IdentToken(:src),
    P.LParenToken(),
    P.IdentToken(:e),
    P.RParenToken(),
    P.EqualsToken(),
    P.IdentToken(:v),
    P.RParenToken(),
  ]
  @test P.parser(tokens) == parse_formula("∀v:V ∃e:E (src(e) = v)")
  @test P.parser(P.lexer("(p1 = p2)"); default_sort=:Place) ==
    Equals(Variable(:p1, :Place), Variable(:p2, :Place))

  @test_throws ErrorException P.parser(P.Token[])
  @test_throws ErrorException P.parser(P.Token[P.ForallToken()])
end

@testset "Parser Error Handling" begin
  # Empty and whitespace-only inputs
  @test_throws ErrorException parse_formula("")
  @test_throws ErrorException parse_formula("   ")
  @test_throws ErrorException parse_formula("\n\t ")

  # Invalid characters and malformed identifiers
  @test_throws ErrorException parse_formula("v1 @ v2")
  @test_throws ErrorException parse_formula("(v1 @ v2)")
  @test_throws ErrorException parse_formula("(v1 = v2) @")
  @test_throws ErrorException parse_formula("(1v = v)")
  @test_throws ErrorException parse_formula("(_v = v)")
  @test_throws ErrorException parse_formula("(v1 != v2)")
  @test_throws ErrorException parse_formula("((v1 = v2) -> (v2 = v1))")

  # Missing required parentheses and bare terms at formula level
  @test_throws ErrorException parse_formula("v1 = v2")
  @test_throws ErrorException parse_formula("(v1 = v2) ∧ (v2 = v3)")
  @test_throws ErrorException parse_formula("(v1 = v2) ⟹ (v2 = v3)")
  @test_throws ErrorException parse_formula("src(e1)")
  @test_throws ErrorException parse_formula("v1")
  @test_throws ErrorException parse_formula("(v1)")

  # Malformed terms and equalities
  @test_throws ErrorException parse_formula("(src v1 = v1)")
  @test_throws ErrorException parse_formula("(src() = v1)")
  @test_throws ErrorException parse_formula("(src(()) = v1)")
  @test_throws ErrorException parse_formula("(src(e1 v1) = v1)")
  @test_throws ErrorException parse_formula("(src(e1, e2) = v1)")
  @test_throws ErrorException parse_formula("(v1 =)")
  @test_throws ErrorException parse_formula("(= v1)")
  @test_throws ErrorException parse_formula("(v1 = v2 = v3)")
  @test_throws ErrorException parse_formula("(v1 = (v2 = v3))")
  @test_throws ErrorException parse_formula("(v1 = v2")
  @test_throws ErrorException parse_formula("(v1 ∀ v2)")

  # Malformed negations and quantifiers
  @test_throws ErrorException parse_formula("¬")
  @test_throws ErrorException parse_formula("¬v1")
  @test_throws ErrorException parse_formula("¬)")
  @test_throws ErrorException parse_formula("∀")
  @test_throws ErrorException parse_formula("∃")
  @test_throws ErrorException parse_formula("∀v:V")
  @test_throws ErrorException parse_formula("∃e:E")
  @test_throws ErrorException parse_formula("∀v:V ∀")
  @test_throws ErrorException parse_formula("∀ :V (v = v)")
  @test_throws ErrorException parse_formula("∀v V (v = v)")
  @test_throws ErrorException parse_formula("∀v: (v = v)")
  @test_throws ErrorException parse_formula("∀(v):V (v = v)")

  # Malformed binary connectives and chaining rules
  @test_throws ErrorException parse_formula("((v1 = v2) = (v3 = v4))")
  @test_throws ErrorException parse_formula("((v1 = v2) ∧)")
  @test_throws ErrorException parse_formula("((v1 = v2) ∧ (v2 = v3) ∧)")
  @test_throws ErrorException parse_formula("((v1 = v2) (v2 = v3))")
  @test_throws ErrorException parse_formula("(∧ (v1 = v2))")
  @test_throws ErrorException parse_formula("((v1 = v2) ∧ (v2 = v1) ∨ (v1 = v1))")
  @test_throws ErrorException parse_formula("((v1 = v2) ∨ (v2 = v1) ∧ (v1 = v1))")
  @test_throws ErrorException parse_formula("((v1 = v2) ⟹ (v2 = v3) ⟹ (v3 = v1))")
  @test_throws ErrorException parse_formula("((v1 = v2) ⟺ (v2 = v3) ⟺ (v3 = v1))")
  @test_throws ErrorException parse_formula("((v1 = v2) ∧ (v2 = v3)")

  # Unbalanced parentheses and trailing tokens
  @test_throws ErrorException parse_formula("(")
  @test_throws ErrorException parse_formula("()")
  @test_throws ErrorException parse_formula(")")
  @test_throws ErrorException parse_formula("((v1 = v2)))")
  @test_throws ErrorException parse_formula("(((v1 = v2))")
  @test_throws ErrorException parse_formula("(v1 = v2) v3")
  @test_throws ErrorException parse_formula("(v1 = v2) (v2 = v3)")
end

end
