import Conjectures.Goldbach.Ogp12FactorWeighted.FwAdmit
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPSelector

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

open scoped Classical

structure FwChoice (X θ σ α β G F L : ℝ) (c : ℕ) (W : Finset (ℤ × ℤ)) (d : ℕ → ℕ) : Prop where
  dirs : W ⊆ fwGoodW X α β G
  dvd : ∀ q ∈ fwGoodQ X θ σ G c, d q ∣ q
  width : ∀ q ∈ fwGoodQ X θ σ G c, ∀ v ∈ W, F ^ 100 * d q * (rad v:ℝ) ≤ X ^ (1/2:ℝ)
  factors : ∀ Q ⊆ fwGoodQ X θ σ G c, ∀ v ∈ W,
    d = id ∨ FwFactors X (Real.sqrt (rad v)) (L^100) G Q c d

variable {X θ σ α β δ G F L : ℝ} {c : ℕ} {W : Finset (ℤ × ℤ)} {d : ℕ → ℕ}

lemma fw_choice (e : FwEnv X α δ G F L) (s : FwSlack θ σ α β δ) (c : ℕ) :
    ∃ W₁ W₂ : Finset (ℤ × ℤ), ∃ d : ℕ → ℕ,
      W₁ ∪ W₂ = fwGoodW X α β G ∧ Disjoint W₁ W₂ ∧
      FwChoice X θ σ α β G F L c W₁ id ∧ FwChoice X θ σ α β G F L c W₂ d := by
  let P := fun w => (rad w:ℝ) ≤ fwSplit X θ δ
  let U := fwGoodW X α β G
  obtain ⟨d,hd⟩ := fwSelector (θ := θ) (σ := σ) e.size e.fine e.large e.loss c
  refine ⟨U.filter P, U.filter fun w => ¬P w,d,filter_union_filter_not_eq _ _,
    (Finset.disjoint_left.mpr fun _ h k => (mem_filter.mp k).2 (mem_filter.mp h).2),?_,?_⟩
  · refine ⟨filter_subset _ _,fun _ _ => dvd_refl _,?_,fun _ _ _ _ => Or.inl rfl⟩
    intro q hq v hv
    exact s.direct e.size e.scale (by positivity : 0 ≤ (q:ℝ))
      (fw_good_bounds e.size hq).2 (Nat.cast_nonneg _) (mem_filter.mp hv).2
  · refine ⟨filter_subset _ _,fun q hq => (hd q hq).2.1,?_,?_⟩
    · intro q hq v hv
      have hv' : v ∈ fwDirections X α β := (mem_filter.mp (mem_filter.mp hv).1).1
      exact s.factored e.size e.scale (Nat.cast_nonneg _) (hd q hq).2.2.1 (Nat.cast_nonneg _)
        (mem_filter.mp hv').2.2.2.2.le
    · intro Q hQ v hv
      have hl : fwSplit X θ δ ≤ Real.sqrt (rad v) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        exact (lt_of_not_ge (mem_filter.mp hv).2).le
      right
      refine ⟨fun q h => ⟨(fw_good_bounds e.size (hQ h)).1,fw_good_le e.size s.reg (hQ h)⟩,
        fun q h => (mem_filter.mp (fw_good_unit e.size (hQ h))).2,
        fun q h => (hd q (hQ h)).2.1,fun q h => (hd q (hQ h)).2.2.2.2.1,
        fun q h => (hd q (hQ h)).2.2.2.2.2.1,fun q h => (hd q (hQ h)).2.2.2.2.2.2,
        ?_,fun q h => (mem_filter.mp (hQ h)).2.1⟩
      intro q hq
      rw [Nat.mul_div_cancel' (hd q (hQ hq)).2.1]
      exact s.fit_bound e.size (fw_good_bounds e.size (hQ hq)).2 (hd q (hQ hq)).2.2.2.1
        (by positivity) hl


end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
