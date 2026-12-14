import Conjectures.Goldbach.Anon05Sign.AsABase

open GaussDisk
open scoped Classical
noncomputable section
namespace Ac05

def M (z : GaussianInt) : ℂ := if Squarefree z then As05.Lf z else 0

def W (z : GaussianInt) : ℂ := if Squarefree z then As05.Uf z else 0

end Ac05
