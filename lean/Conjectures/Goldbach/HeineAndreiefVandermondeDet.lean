import Mathlib

namespace HeineAndreiefAux

open Matrix Equiv

lemma expand {N M : ℕ} (w : Fin M → ℂ) (f g : Fin N → Fin M → ℂ) :
    Matrix.det (Matrix.of (fun i j : Fin N => ∑ m : Fin M, w m * f i m * g j m)) =
      ∑ x : Fin N → Fin M, (∏ k, w (x k)) * (∏ k, g k (x k)) *
        Matrix.det (Matrix.of (fun i k : Fin N => f i (x k))) := by
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Matrix.of_apply]
  ring

lemma colperm {N M : ℕ} (f : Fin N → Fin M → ℂ) (x : Fin N → Fin M) (τ : Perm (Fin N)) :
    Matrix.det (Matrix.of (fun i k : Fin N => f i (x (τ k)))) =
      ((Perm.sign τ : ℤ) : ℂ) * Matrix.det (Matrix.of (fun i k : Fin N => f i (x k))) :=
  Matrix.det_permute' τ (Matrix.of (fun i k : Fin N => f i (x k)))

lemma gdet {N M : ℕ} (g : Fin N → Fin M → ℂ) (x : Fin N → Fin M) :
    Matrix.det (Matrix.of (fun j k : Fin N => g j (x k))) =
      ∑ τ : Perm (Fin N), ((Perm.sign τ : ℤ) : ℂ) * ∏ i, g i (x (τ i)) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem part1 (N M : ℕ) (w : Fin M → ℂ) (f g : Fin N → Fin M → ℂ) :
    (Nat.factorial N : ℂ) * Matrix.det (Matrix.of (fun i j : Fin N => ∑ m : Fin M, w m * f i m * g j m)) =
      ∑ x : Fin N → Fin M, (∏ k, w (x k)) * Matrix.det (Matrix.of (fun i k : Fin N => f i (x k))) *
        Matrix.det (Matrix.of (fun j k : Fin N => g j (x k))) := by
  rw [expand]
  have hfact : (Nat.factorial N : ℂ) = ∑ _τ : Perm (Fin N), (1 : ℂ) := by
    simp [Fintype.card_perm]
  have hre : ∀ τ : Perm (Fin N),
      ∑ x : Fin N → Fin M, (∏ k, w (x k)) * (∏ k, g k (x k)) *
        Matrix.det (Matrix.of (fun i k : Fin N => f i (x k))) =
      ∑ x : Fin N → Fin M, (∏ k, w (x (τ k))) * (∏ k, g k (x (τ k))) *
        Matrix.det (Matrix.of (fun i k : Fin N => f i (x (τ k)))) := by
    intro τ
    refine (Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl (Fin M))) _ _ (fun x => ?_)).symm
    rfl
  rw [hfact, Finset.sum_mul]
  conv_lhs => enter [2, τ]; rw [one_mul, hre τ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [gdet g x, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [colperm f x τ, Equiv.prod_comp τ (fun k => w (x k))]
  ring

theorem part2 (N M : ℕ) (w ξ : Fin M → ℂ) :
    (Nat.factorial N : ℂ) * Matrix.det (Matrix.of (fun i j : Fin N => Finset.sum Finset.univ (fun m : Fin M => w m * (ξ m) ^ ((i : ℕ) + (j : ℕ))))) = Finset.sum Finset.univ (fun x : Fin N → Fin M => (Finset.prod Finset.univ (fun k : Fin N => w (x k))) * Finset.prod Finset.univ (fun k : Fin N => Finset.prod (Finset.Ioi k) (fun l : Fin N => (ξ (x l) - ξ (x k)) ^ 2))) := by
  have h := part1 N M w (fun i m => ξ m ^ (i : ℕ)) (fun j m => ξ m ^ (j : ℕ))
  have e1 : (Matrix.of (fun i j : Fin N => Finset.sum Finset.univ (fun m : Fin M => w m * (ξ m) ^ ((i : ℕ) + (j : ℕ))))) =
      Matrix.of (fun i j : Fin N => ∑ m : Fin M, w m * (fun i m => ξ m ^ (i : ℕ)) i m * (fun j m => ξ m ^ (j : ℕ)) j m) := by
    ext i j
    simp only [Matrix.of_apply, pow_add, mul_assoc]
  have hv : ∀ x : Fin N → Fin M, Matrix.det (Matrix.of (fun i k : Fin N => ξ (x k) ^ (i : ℕ))) =
      ∏ k, ∏ l ∈ Finset.Ioi k, (ξ (x l) - ξ (x k)) := by
    intro x
    have := Matrix.det_vandermonde (fun k => ξ (x k))
    rw [← Matrix.det_transpose]
    exact this
  rw [e1, h]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hv x, mul_assoc, ← sq]
  simp only [← Finset.prod_pow]

end HeineAndreiefAux

theorem Conjectures.Goldbach.HeineAndreiefVandermondeDet : ((∀ (N M : ℕ) (w : Fin M → ℂ) (f g : Fin N → Fin M → ℂ), (Nat.factorial N : ℂ) * Matrix.det (Matrix.of (fun i j : Fin N => Finset.sum Finset.univ (fun m : Fin M => w m * f i m * g j m))) = Finset.sum Finset.univ (fun x : Fin N → Fin M => (Finset.prod Finset.univ (fun k : Fin N => w (x k))) * Matrix.det (Matrix.of (fun i k : Fin N => f i (x k))) * Matrix.det (Matrix.of (fun j k : Fin N => g j (x k))))) ∧ (∀ (N M : ℕ) (w ξ : Fin M → ℂ), (Nat.factorial N : ℂ) * Matrix.det (Matrix.of (fun i j : Fin N => Finset.sum Finset.univ (fun m : Fin M => w m * (ξ m) ^ ((i : ℕ) + (j : ℕ))))) = Finset.sum Finset.univ (fun x : Fin N → Fin M => (Finset.prod Finset.univ (fun k : Fin N => w (x k))) * Finset.prod Finset.univ (fun k : Fin N => Finset.prod (Finset.Ioi k) (fun l : Fin N => (ξ (x l) - ξ (x k)) ^ 2))))) := by
  exact ⟨HeineAndreiefAux.part1, HeineAndreiefAux.part2⟩
