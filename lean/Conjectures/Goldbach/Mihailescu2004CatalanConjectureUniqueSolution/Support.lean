import Mathlib

namespace CatalanProofSupport

/-- The type of an existing instance candidate, retaining all its parameters. -/
abbrev instanceType.{u} {A : Sort u} (_ : A) : Sort u := A

end CatalanProofSupport
