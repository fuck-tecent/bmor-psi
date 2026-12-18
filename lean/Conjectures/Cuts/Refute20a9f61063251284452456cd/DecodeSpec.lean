import Conjectures.Cuts.Refute20a9f61063251284452456cd.Scale
import Conjectures.Cuts.Refute20a9f61063251284452456cd.Core

noncomputable section
namespace Shift20.Dir
open Finset

structure Decode (m K X H R : ℕ) (A B : Finset ℕ) : Prop where
  size : Supported (approx m H R A B) X
  value : ∀ t : ℝ, eval K (approx m H R A B) t =
    Energy.model m (eval K (piece m H A) t) (eval K (piece m H B) t) (eval K (rest R (A∪B)) t)
  gap : ∀ t : ℝ, eval K (ones X - approx m H R A B) t =
    Shift18.F X t - eval K (approx m H R A B) t
  res : ∀ t : ℝ, eval K (approx m H R A B * rest R (A∪B)) t =
    eval K (approx m H R A B) t * eval K (rest R (A∪B)) t
  aux : ∀ t : ℝ, eval K (approx m H R A B * piece m H A) t =
    eval K (approx m H R A B) t * eval K (piece m H A) t
  corr : ∀ t s : ℝ, eval K (pair m H A B s) t =
    (eval K (piece m H A) t)^m * (eval K (piece m H B) t)^m * (eval K (piece m H B) (t+s))^m

end Shift20.Dir
