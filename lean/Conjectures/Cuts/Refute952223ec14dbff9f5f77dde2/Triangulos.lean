import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Pares
import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Interpretacion
import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Exclusion1

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Triangulos.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

namespace Particion592.Cronologia

theorem sinRegistroPrimero (r : Registro primero) : False :=
  Caso1.imposible r.modelo

theorem noTrianguloPrimero {A B C : Vertice} (a : Azul primero A B) (b : Azul primero A C)
    (c : Azul primero B C) : False :=
  sin_triangulo sinRegistroPrimero a b c

end Particion592.Cronologia
