import CyclicRamsey.K9DPSpec

namespace CyclicRamsey

/-- DIMACS line of one clause: canonical signed ints joined by spaces + " 0\n". -/
def k9ClauseDimacs (c : K9Clause) : String :=
  let lits := c.map fun l => toString (k9LitInt l)
  String.intercalate " " lits ++ " 0\n"

/-- Full canonical DIMACS text of the generated CNF. -/
def k9Cnf2cDimacs : String :=
  let header := s!"p cnf {k9NumVars} {k9Cnf2c.length}\n"
  header ++ String.join (k9Cnf2c.map k9ClauseDimacs)

end CyclicRamsey

def main : IO Unit := IO.print CyclicRamsey.k9Cnf2cDimacs
