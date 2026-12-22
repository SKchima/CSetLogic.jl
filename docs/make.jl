using Documenter
using CSetLogic

makedocs(
  sitename = "CSetLogic.jl",
  modules = [
    CSetLogic,
    CSetLogic.Formulas,
    CSetLogic.Parsers,
    CSetLogic.Grounding,
  ],
  remotes = nothing,
  checkdocs = :exports,
  format = Documenter.HTML(),
  pages = [
    "Home" => "index.md",
  ],
)
