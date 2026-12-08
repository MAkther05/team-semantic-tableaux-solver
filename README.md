# Team Semantic Tableaux Solver

A Haskell implementation of the labelled semantic tableau method for propositional logic with team semantics. Given a formula, the program decides whether it is valid and, if it is not, constructs a counter model.

Team semantics evaluates formulas over sets of assignments instead of single assignments, which lets the logic express dependencies between variables (e.g. "raining is independent of my use of an umbrella"). The tableau method follows Sano and Virtema, [*Axiomatizing Propositional Dependence Logics*](https://doi.org/10.4230/LIPIcs.CSL.2015.292) (CSL 2015).

## Running

Requires [Stack](https://docs.haskellstack.org/).

    stack build
    stack run