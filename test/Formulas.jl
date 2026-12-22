module TestFormulas

using Test
using CSetLogic

@testset "C-Set Terms and AST" begin
  v1 = Variable(:v1, :V)
  e1 = Variable(:e1, :E)
  s1 = HomApp(:src, e1)
  t1 = HomApp(:tgt, e1)
  nested_app = HomApp(:src, HomApp(:inv, e1))

  @test v1.name == :v1 && v1.sort == :V
  @test e1.name == :e1 && e1.sort == :E

  @test v1 isa Term
  @test e1 isa Term
  @test s1 isa Term
  @test t1 isa Term
  @test nested_app isa Term
  @test !(v1 isa Formula)
  @test !(s1 isa Formula)

  eq = Equals(v1, s1)
  @test eq isa Formula
  @test !(eq isa Term)
  @test Forall <: Quantifier <: Formula
  @test Exists <: Quantifier <: Formula
  @test Forall(v1, eq) isa Quantifier
  @test Exists(e1, eq) isa Quantifier

  # AST node types are plain, non-parametric concrete structs
  @test all(
    isconcretetype,
    (Variable, HomApp, Forall, Exists, Not, Equals, And, Or, Implies, Iff),
  )

  @test_throws MethodError Equals(eq, v1)
  @test_throws MethodError Equals(v1, eq)
  @test_throws MethodError And(v1, eq)
  @test_throws MethodError Or(eq, e1)
  @test_throws MethodError Not(v1)
  @test_throws MethodError Forall(Variable(:v, :V), v1)
end

@testset "Quantifier Prefix and Serialization" begin
  v1 = Variable(:v1, :V)
  v2 = Variable(:v2, :V)
  v3 = Variable(:v3, :V)
  e1 = Variable(:e1, :E)
  e2 = Variable(:e2, :E)

  mat = Equals(HomApp(:src, e1), v1)
  q_form = Forall(v1, Exists(e1, mat))
  prefix, extracted_mat = quantifier_prefix(q_form)
  @test prefix == [(:forall, v1), (:exists, e1)]
  @test extracted_mat == mat

  # Quantifier-free and non-prenex formulas stop at the first non-quantifier node
  @test quantifier_prefix(mat) == (Tuple{Symbol,Variable}[], mat)
  non_prenex = Forall(v1, Not(Exists(e1, mat)))
  @test quantifier_prefix(non_prenex) == ([(:forall, v1)], Not(Exists(e1, mat)))

  @test to_string(v1) == "v1"
  @test to_string(HomApp(:src, HomApp(:inv, e1))) == "src(inv(e1))"
  @test to_string(Not(Equals(v1, v2))) == "¬(v1 = v2)"
  @test to_string(q_form) == "∀v1:V ∃e1:E (src(e1) = v1)"

  f_iff = Forall(v1, Forall(v2, Iff(Equals(v1, v2), Equals(v2, v1))))
  @test to_string(f_iff) == "∀v1:V ∀v2:V ((v1 = v2) ⟺ (v2 = v1))"

  f_imp = Implies(
    Equals(v1, v2),
    Iff(Or(Equals(v2, v3), Equals(v1, v3)), And(Equals(v1, v2), Equals(e1, e2))),
  )
  @test to_string(f_imp) ==
        "((v1 = v2) ⟹ (((v2 = v3) ∨ (v1 = v3)) ⟺ ((v1 = v2) ∧ (e1 = e2))))"

  struct DummyUnsupportedTerm <: Term end
  @test_throws ErrorException to_string(DummyUnsupportedTerm())
  struct DummyUnsupportedFormula <: Formula end
  @test_throws ErrorException to_string(DummyUnsupportedFormula())
end

end
