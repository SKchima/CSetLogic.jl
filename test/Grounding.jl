module TestGrounding

using Test
using Catlab
using Catlab.CategoricalAlgebra
using Catlab.Graphs
using CSetLogic

@present SchBipartite(FreeSchema) begin
  P::Ob
  T::Ob
  A::Ob
  p::Hom(A, P)
  t::Hom(A, T)
end
@acset_type BipartiteCSet(SchBipartite)

@present SchDiscrete(FreeSchema) begin
  X::Ob
end
@acset_type DiscreteCSet(SchDiscrete)

@present SchDDS(FreeSchema) begin
  X::Ob
  next::Hom(X, X)
end
@acset_type DynamicalSystem(SchDDS)

@present SchAttributed(FreeSchema) begin
  V::Ob
  Label::AttrType
  label::Attr(V, Label)
end
@acset_type AttributedCSet(SchAttributed)

@testset "Subobject Grounding and Satisfiability on Graph" begin
  C2 = Graph(2)
  add_edges!(C2, [1, 2], [2, 1])

  ϕ_true = parse_formula("∃v:V (v = v)")
  ϕ_false = parse_formula("∀v1:V ∀v2:V (v1 = v2)")

  sub_true = grounding(C2, ϕ_true)
  @test nv(dom(hom(sub_true))) == nv(C2)
  @test ne(dom(hom(sub_true))) == ne(C2)
  @test satisfies(C2, ϕ_true)

  sub_false = grounding(C2, ϕ_false)
  @test nv(dom(hom(sub_false))) == 0
  @test ne(dom(hom(sub_false))) == 0
  @test !satisfies(C2, ϕ_false)

  # Self-loop graph handling (single vertex incidence for e)
  G_loop = Graph(2)
  add_edge!(G_loop, 1, 1)
  @test satisfies(G_loop, parse_formula("∃e:E (src(e) = tgt(e))"))
  @test !satisfies(C2, parse_formula("∃e:E (src(e) = tgt(e))"))

  # Quantified edge equality parsed directly from parse_formula
  @test satisfies(G_loop, parse_formula("∃e1:E ∃e2:E (e1 = e2)"))
  @test !satisfies(C2, parse_formula("∀e1:E ∀e2:E (e1 = e2)"))

  # Empty and edgeless graphs
  G_edgeless = Graph(2)
  @test satisfies(G_edgeless, parse_formula("∀e:E (src(e) = tgt(e))"))
  @test !satisfies(G_edgeless, parse_formula("∀v:V ∃e:E (src(e) = v)"))
  @test satisfies(Graph(0), parse_formula("∀v:V (v = v)"))
  @test !satisfies(Graph(0), parse_formula("∃v:V (v = v)"))
  @test satisfies(Graph(0), parse_formula("¬∃v:V (v = v)"))
  @test satisfies(Graph(0), parse_formula("∀v:V ∃e:E (src(e) = v)"))
  @test nv(dom(hom(grounding(Graph(0), parse_formula("∀v:V (v = v)"))))) == 0
end

@testset "General C-Sets (SymmetricGraph, ReflexiveGraph, Custom, DDS)" begin
  # SymmetricGraph: involution inv : E -> E satisfying inv(inv(e)) = e and src(inv(e)) = tgt(e)
  SG = SymmetricGraph(2)
  add_edge!(SG, 1, 2)
  sub_sg_true = grounding(SG, parse_formula("∀e:E (inv(inv(e)) = e)"))
  @test nparts(dom(hom(sub_sg_true)), :V) == nparts(SG, :V)
  @test nparts(dom(hom(sub_sg_true)), :E) == nparts(SG, :E)
  sub_sg_false = grounding(SG, parse_formula("∃e:E (inv(e) = e)"))
  @test nparts(dom(hom(sub_sg_false)), :V) == 0
  @test nparts(dom(hom(sub_sg_false)), :E) == 0
  @test satisfies(SG, parse_formula("∀e:E (inv(inv(e)) = e)"))
  @test satisfies(SG, parse_formula("∀e:E (src(inv(e)) = tgt(e))"))
  @test satisfies(SG, parse_formula("∀e:E ¬(inv(e) = e)"))
  @test satisfies(SG, parse_formula("∀v:V ∃e:E (src(e) = v)"))
  @test satisfies(SymmetricGraph(0), parse_formula("∀e:E (inv(e) = e)"))
  @test !satisfies(SymmetricGraph(0), parse_formula("∃e:E (e = e)"))

  # ReflexiveGraph: refl : V -> E satisfying src(refl(v)) = v and tgt(refl(v)) = v
  RG = ReflexiveGraph(2)
  add_edge!(RG, 1, 2)
  @test satisfies(RG, parse_formula("∀v:V ((src(refl(v)) = v) ∧ (tgt(refl(v)) = v))"))
  @test satisfies(RG, parse_formula("∀v:V ∃e:E ((src(e) = v) ∧ (tgt(e) = v))"))
  @test satisfies(RG, parse_formula("∃e:E ¬(src(e) = tgt(e))"))
  @test !satisfies(ReflexiveGraph(2), parse_formula("∃e:E ¬(src(e) = tgt(e))"))

  # Custom user-defined C-set schema (BipartiteCSet)
  B = @acset BipartiteCSet begin
    P = 2
    T = 1
    A = 2
    p = [1, 2]
    t = [1, 1]
  end
  @test satisfies(B, parse_formula("∀x:P ∃a:A (p(a) = x)"))
  @test satisfies(B, parse_formula("∀y:T ∃a:A (t(a) = y)"))
  @test satisfies(B, parse_formula("∃y:T ∀a:A (t(a) = y)"))
  @test !satisfies(B, parse_formula("∃x:P ∀a:A (p(a) = x)"))

  # Discrete schema with no generating morphisms
  D = @acset DiscreteCSet begin
    X = 2
  end
  @test satisfies(D, parse_formula("∃x:X (x = x)"))
  @test !satisfies(D, parse_formula("∀x1:X ∀x2:X (x1 = x2)"))

  # Free endomorphism schema (infinite hom-sets in C, finite model M)
  dds = @acset DynamicalSystem begin
    X = 3
    next = [2, 3, 1]
  end
  @test satisfies(dds, parse_formula("∀x:X (next(next(next(x))) = x)"))
  @test satisfies(dds, parse_formula("∀x:X ¬(next(x) = x)"))
end

@testset "Connectives, Shadowing, and Error Handling" begin
  C2 = Graph(2)
  add_edges!(C2, [1, 2], [2, 1])

  # Negation, conjunction, disjunction, implication, and biconditional truth tables
  @test satisfies(C2, parse_formula("∀e:E ¬(src(e) = tgt(e))"))
  @test !satisfies(C2, parse_formula("¬∃v:V (v = v)"))

  @test satisfies(C2, parse_formula("(∃v:V (v = v) ∧ ∀e:E ¬(src(e) = tgt(e)))"))
  @test !satisfies(C2, parse_formula("(∃v:V (v = v) ∧ ∃e:E (src(e) = tgt(e)))"))

  @test satisfies(C2, parse_formula("(∃e:E (src(e) = tgt(e)) ∨ ∃v:V (v = v))"))
  @test !satisfies(C2, parse_formula("(∃e:E (src(e) = tgt(e)) ∨ ∀v1:V ∀v2:V (v1 = v2))"))

  @test satisfies(C2, parse_formula("(∃e:E (src(e) = tgt(e)) ⟹ ∃v:V (v = v))"))
  @test satisfies(C2, parse_formula("∀e:E ((src(e) = tgt(e)) ⟹ (src(e) = tgt(e)))"))
  @test satisfies(C2, parse_formula("(∃v:V (v = v) ⟹ ∀e:E ¬(src(e) = tgt(e)))"))
  @test !satisfies(C2, parse_formula("(∃v:V (v = v) ⟹ ∃e:E (src(e) = tgt(e)))"))

  @test satisfies(C2, parse_formula("∀v1:V ∀v2:V ((v1 = v2) ⟺ ¬¬(v1 = v2))"))
  @test !satisfies(C2, parse_formula("(∃v:V (v = v) ⟺ ∃e:E (src(e) = tgt(e)))"))

  # Variable shadowing restores the exact outer binding after inner quantifier scope
  G_loop = Graph(2)
  add_edge!(G_loop, 1, 1)
  @test !satisfies(
    G_loop,
    parse_formula("∀v:V ((∃v:V ∃e:E (src(e) = v)) ⟹ ∃e:E (src(e) = v))"),
  )
  @test satisfies(C2, parse_formula("∀e:E ((∃e:V (e = e)) ∧ ¬(src(e) = tgt(e)))"))

  # Unbound free variable throws descriptive ErrorException (even under vacuous quantification)
  @test_throws ErrorException grounding(C2, parse_formula("∀v:V (v = unbound_v)"))
  @test_throws ErrorException grounding(C2, parse_formula("∀e:E (src(unbound_e) = tgt(e))"))
  @test_throws ErrorException satisfies(Graph(0), parse_formula("(v1 = v2)"))
  @test_throws ErrorException satisfies(Graph(0), parse_formula("∀v:V (v = unbound_v)"))
  @test_throws ErrorException satisfies(Graph(2), parse_formula("∀e:E (e = unbound_e)"))

  # Invalid sorts, cross-sort equality, unsupported AST nodes, unsupported morphisms, and attributed C-sets
  @test_throws ErrorException grounding(
    C2,
    Exists(Variable(:x, :BadSort), Equals(Variable(:x, :BadSort), Variable(:x, :BadSort))),
  )
  @test_throws ErrorException grounding(
    C2,
    Forall(Variable(:x, :BadSort), Equals(Variable(:x, :BadSort), Variable(:x, :BadSort))),
  )
  @test_throws ErrorException satisfies(Graph(0), parse_formula("∃x:BadSort (x = x)"))
  @test_throws ErrorException satisfies(Graph(0), parse_formula("∀v:V ∃x:BadSort (v = v)"))
  @test_throws ErrorException grounding(C2, parse_formula("∀v:V ∀e:E (v = e)"))
  @test_throws ErrorException satisfies(Graph(0), parse_formula("∀v:V ∀e:E (v = e)"))
  struct UnsupportedGroundTerm <: Term end
  @test_throws ErrorException grounding(
    C2,
    Forall(Variable(:v, :V), Equals(UnsupportedGroundTerm(), Variable(:v, :V))),
  )
  struct UnsupportedGroundFormula <: Formula end
  @test_throws ErrorException grounding(C2, UnsupportedGroundFormula())
  @test_throws ErrorException grounding(C2, parse_formula("∃e:E (inv(e) = e)"))
  @test_throws ErrorException satisfies(Graph(0), parse_formula("∀e:E (inv(e) = e)"))
  @test_throws ErrorException satisfies(Graph(2), parse_formula("∀e:E (inv(e) = e)"))
  @test_throws ErrorException grounding(C2, parse_formula("∀v:V (src(v) = v)"))
  @test_throws ErrorException satisfies(Graph(0), parse_formula("∀v:V (src(v) = v)"))

  # Structural formulas over Ob and Hom evaluate on attributed ACSets, while AttrType/Attr are rejected
  A = @acset AttributedCSet{String} begin
    V = 2
    label = ["a", "b"]
  end
  @test satisfies(A, parse_formula("∃v:V (v = v)"))
  @test !satisfies(A, parse_formula("∀v1:V ∀v2:V (v1 = v2)"))
  @test nparts(dom(hom(grounding(A, parse_formula("∃v:V (v = v)")))), :V) == 2
  @test nparts(dom(hom(grounding(A, parse_formula("∀v1:V ∀v2:V (v1 = v2)")))), :V) == 0
  @test_throws ErrorException satisfies(A, parse_formula("∃l:Label (l = l)"))
  @test_throws ErrorException satisfies(A, parse_formula("∀v1:V ∀v2:V (label(v1) = label(v2))"))
end

end
