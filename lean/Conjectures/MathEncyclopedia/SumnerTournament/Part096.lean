import Conjectures.MathEncyclopedia.SumnerTournament.Part095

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

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

namespace SumnerCut

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem outerGap (M S r t : ℤ)
    (ms : M ≤ S) (mx : 2*S ≤ 3*M)
    (pos : 0 ≤ r) (lo : 4*r+10 ≤ S)
    (et : 0 ≤ t) (cap : 2*t+3*r+3 ≤ S) :
    2*(M+S+r)*t+2*(M-2*r)*(S-2*r-t)+(M-t)^2 < (M+S-r-1)*(M+S-r) := by
  have a := mul_nonneg (show 0 ≤ S-3*r-3-2*t by omega)
    (show 0 ≤ 4*S+12*r-4*M+S-3*r-3+2*t by omega)
  have b := mul_nonneg (show 0 ≤ S by omega) (show 0 ≤ 4*M-2*S by omega)
  have c := mul_nonneg (show 0 ≤ S-10 by omega) (show 0 ≤ S+8 by omega)
  have d := mul_nonneg pos (show 0 ≤ 14*S-4*M-r by omega)
  linarith only [a,b,c,d,ms,pos]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem innerGap (M S r t : ℤ)
    (ms : M ≤ S) (mx : 2*S ≤ 3*M)
    (pos : 0 ≤ r) (lo : 4*r+10 ≤ S)
    (_et : 0 ≤ t) (cap : 2*t+3*r+3 ≤ S) :
    2*((M+S+r)*(2*r+t)+(M-2*r)*(S-2*r-t)+(4*r+2)*max 0 (t-2*r)) <
      (M+S+r)*(M+S+r-1) := by
  have a := mul_nonneg (show 0 ≤ S-3*r-3-2*t by omega)
    (show 0 ≤ S+3*r by omega)
  have b := mul_nonneg (show 0 ≤ S-3*r-3-2*t by omega)
    (show 0 ≤ S+7*r+2 by omega)
  have c := mul_nonneg (show 0 < M by omega).le (show 0 ≤ M-1-r by omega)
  have d := mul_nonneg pos (show 0 ≤ 3*M-2*S by omega)
  have f := mul_nonneg pos (show 0 ≤ M+S-r by omega)
  have g := mul_nonneg (show 0 ≤ M by omega) (show 0 ≤ M-1 by omega)
  rcases le_total (t-2*r) 0 with h|h
  · rw [max_eq_left h]
    linarith only [a,f,g,pos,lo]
  rw [max_eq_right h]
  linarith only [b,c,d,pos,sq_nonneg r]
end SumnerCut
end
