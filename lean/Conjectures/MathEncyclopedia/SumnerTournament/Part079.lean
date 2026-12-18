import Conjectures.MathEncyclopedia.SumnerTournament.Part078

section
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical


open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem thirdGap (N b p u : ℤ)
    (large : 5*b ≤ 2*N) (top : 0 ≤ u) (lt : u < p) (sm : p+2 ≤ b) :
    2*(N+u)*(p-u)+4*(b-p)*b+(b-(p-u))^2 < (N-1-u)*(N-u) := by
  have a := mul_nonneg (show 0 ≤ 2*N-5*b by omega) (show 0 ≤ 2*N+5*b-2-4*p by omega)
  have c := mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ b-p-2 by omega)
  have d := mul_nonneg (show 0 ≤ b-3 by omega) (show 0 ≤ 3*b-1 by omega)
  linarith only [a,c,d,sq_nonneg (b-2*u),top,show 1 ≤ p by omega,sm]
end SumnerCut
end
