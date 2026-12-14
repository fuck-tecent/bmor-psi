import Mathlib

open Finset

private theorem count_le_mass {α : Type} (S : Finset α) (f : α → ℝ) (h : ℝ) (hh : 0 < h)
    (hn : ∀ x ∈ S, 0 ≤ f x) :
    ((S.filter (fun x => h ≤ f x)).card : ℝ) ≤ (∑ x ∈ S, f x)/h := by
  apply (le_div_iff₀ hh).mpr
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => hn x hx)

theorem Conjectures.Goldbach.SynthGm24B30over13AlmostAllShortGoldbachDensity : (letI := Classical.propDecidable;
∀ (X : ℕ) (ε A C C_pp : ℝ),
  16 ≤ X → 0 < ε → 0 < A → 0 ≤ C → 0 ≤ C_pp →
  let H : ℕ := Nat.floor ((X : ℝ) ^ (((2 : ℝ) / 15) + ε));
  1 ≤ H →
  let psi_diff : ℕ → ℝ := fun n =>
    ∑ m ∈ Finset.Ioc n (n + H), ArithmeticFunction.vonMangoldt m;
  let theta_diff : ℕ → ℝ := fun n =>
    ∑ m ∈ (Finset.Ioc n (n + H)).filter Nat.Prime, ArithmeticFunction.vonMangoldt m;
  (∑ n ∈ Finset.Ioc X (2 * X), (psi_diff n - (H : ℝ)) ^ 2) ≤
    C * (X : ℝ) * ((H : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) →
  (∑ n ∈ Finset.Ioc X (2 * X), (psi_diff n - theta_diff n)) ≤
    C_pp * (H : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2)) →
  (((Finset.Ioc X (2 * X)).filter (fun n : ℕ =>
    theta_diff n < ((1 : ℝ) / 2) * (H : ℝ))).card : ℝ) ≤
    16 * C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) +
      4 * C_pp * ((X : ℝ) ^ ((1 : ℝ) / 2))) := by

  classical
  intro X ε A C Cpp hX hε hA hC hCpp H hH ψ θ hvariance hloss
  let I := Ioc X (2*X)
  let f := fun n => (ψ n - (H : ℝ))^2
  let g := fun n => ψ n - θ n
  let t := (H : ℝ)/4
  have ht : 0 < t := by dsimp [t]; positivity
  have hg (n : ℕ) : 0 ≤ g n := by
    apply sub_nonneg.mpr
    dsimp only [θ,ψ]
    exact sum_le_sum_of_subset_of_nonneg (by
      intro m hm
      simp only [mem_filter] at hm
      exact hm.1) (fun m hm _ => ArithmeticFunction.vonMangoldt_nonneg (n := m))
  let B := I.filter (fun n => t^2 ≤ f n)
  let D := I.filter (fun n => t ≤ g n)
  have hsub :
      @Finset.filter ℕ (fun n => θ n < (1/2 : ℝ)*H) (fun _ => Classical.propDecidable _) I ⊆ B ∪ D := by
    intro n hn
    simp only [mem_filter] at hn
    rcases le_or_gt (t^2) (f n) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hn.1,h⟩)
    · have h1 : -t < ψ n - (H : ℝ) := by
        by_contra! h1
        dsimp only [f] at h
        nlinarith [mul_nonneg (show 0 ≤ -(ψ n - (H : ℝ)) - t by linarith)
          (show 0 ≤ -(ψ n - (H : ℝ)) + t by linarith)]
      apply mem_union_right
      apply mem_filter.mpr
      refine ⟨hn.1,?_⟩
      dsimp [t,g] at h1 ⊢
      linarith [hn.2]
  have hb := count_le_mass I f (t^2) (by positivity) (fun n _ => sq_nonneg _)
  have hd := count_le_mass I g t ht (fun n _ => hg n)
  have hv : (∑ n ∈ I, f n) ≤ C * (X : ℝ) * (H : ℝ)^2 * (Real.log (X : ℝ))^(-A) := hvariance
  have hll : (∑ n ∈ I, g n) ≤ Cpp * (H : ℝ) * (X : ℝ)^((1 : ℝ)/2) := hloss
  have hHR : (0 : ℝ) < H := by positivity
  have hb' : (B.card : ℝ) ≤ 16*C*(X : ℝ)*(Real.log (X : ℝ))^(-A) := by
    calc
      _ ≤ (C * (X : ℝ) * (H : ℝ)^2 * (Real.log (X : ℝ))^(-A)) / t^2 :=
        hb.trans (div_le_div_of_nonneg_right hv (sq_nonneg _))
      _ = _ := by dsimp [t]; field_simp <;> ring
  have hd' : (D.card : ℝ) ≤ 4*Cpp*(X : ℝ)^((1 : ℝ)/2) := by
    calc
      _ ≤ (Cpp * (H : ℝ) * (X : ℝ)^((1 : ℝ)/2)) / t :=
        hd.trans (div_le_div_of_nonneg_right hll ht.le)
      _ = _ := by dsimp [t]; field_simp <;> ring
  have hc := (card_le_card hsub).trans (card_union_le B D)
  exact (by exact_mod_cast hc : _ ≤ (B.card : ℝ) + D.card).trans (add_le_add hb' hd')
