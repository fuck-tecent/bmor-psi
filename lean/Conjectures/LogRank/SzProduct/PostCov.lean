import Conjectures.LogRank.SzProduct.Post

namespace SZC.Post
open Finset Matrix
noncomputable section

variable {X Y Z D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype D]

omit [Fintype D] in
def covariance (w : Z → ℝ) (ρ : Z → Y → ℝ) (v : Y → D → ℝ) (pred : Z → D → ℝ) :
    Matrix D D ℝ :=
  ∑ z, w z • ∑ j, ρ z j • vecMulVec (v j - pred z) (v j - pred z)

lemma cov_form (w : Z → ℝ) (ρ : Z → Y → ℝ) (v : Y → D → ℝ) (pred : Z → D → ℝ)
    (u : D → ℝ) :
    u ⬝ᵥ (covariance w ρ v pred *ᵥ u) =
      ∑ z, w z * ∑ j, ρ z j * (u ⬝ᵥ v j - u ⬝ᵥ pred z)^2 := by
  have hr (x : D → ℝ) : u ⬝ᵥ (vecMulVec x x *ᵥ u) = (u ⬝ᵥ x)^2 := by
    rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul,
      dotProduct_comm x u, sq]
  simp only [covariance, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, hr, dotProduct_sub]

theorem cov_recover (S : Matrix X Y ℝ) (d : ℕ) (p : X → ℝ) (q : Y → ℝ)
    (w : Z → ℝ) (ρ : Z → Y → ℝ) (s : X → D → ℝ) (v : Y → D → ℝ)
    (pred : Z → D → ℝ) (G : Finset X) (I : ℝ)
    (hs : ∀ i j, S i j ^ 2 = 1) (hd : 0 < d) (hr : S.rank ≤ d)
    (hp : Law p) (hq : Full q) (hw : Law w) (hρ : ∀ z, Law (ρ z))
    (hG : 1/2 ≤ ∑ i ∈ G, p i) (hI : ∑ z, w z * KL (ρ z) q ≤ I)
    (hsv : ∀ i j, S i j = s i ⬝ᵥ v j)
    (he : ∀ i ∈ G, s i ⬝ᵥ (covariance w ρ v pred *ᵥ s i) ≤
      ((d:ℝ)+1)/(16*(d:ℝ))^2) :
    HasRect S p q (Real.exp (-(4*I+7))) := by
  refine recover S d p q w ρ (fun z i => s i ⬝ᵥ pred z) G I
    hs hd hr hp hq hw hρ hG hI ?_
  intro i hi
  simpa only [cov_form, hsv] using he i hi

end
end SZC.Post
