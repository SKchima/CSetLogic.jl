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
  checkdocs = :exports,
  format = Documenter.HTML(
    canonical = "https://SKchima.github.io/CSetLogic.jl",
    edit_link = "main",
  ),
  pages = [
    "Home" => "index.md",
  ],
)

deploydocs(
  repo = "github.com/SKchima/CSetLogic.jl.git",
  devbranch = "main",
  push_preview = true,
)
