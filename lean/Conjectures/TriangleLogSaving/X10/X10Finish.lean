import Conjectures.TriangleLogSaving.X10.X10Perturb
open Filter
open scoped BigOperators Topology
namespace X10
noncomputable section

theorem assemble
    (lower : ∀ᶠ r : ℕ in atTop, ∃ E, Lifted (2^(10*r)) (2*r) (2^(2*r)/2^30) E)
    (upper : ∀ r : ℕ, 40 ≤ r → ∀ P Q : MatrixFin (10*r),
      (∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/((2:ℝ)^(10*r))^2) →
      (∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 2/((2:ℝ)^(10*r))^2) →
      (∀ k, ∀ j ≤ 2049*2^(2*r), mom (10*r) P k j = mom (10*r) Q k j) →
      |tri (10*r) P-tri (10*r) Q| ≤ 1/(2:ℝ)^(2*r)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      (∀ s, wordGood (10*r) (2*r) s → c*2^(2*r) ≤ (s:ℝ)) ∧
      ∃ s, wordGood (10*r) (2*r) s ∧ (s:ℝ) ≤ C*2^(2*r) := by
  obtain ⟨r',hr'⟩ := eventually_atTop.mp lower
  refine ⟨1/(2:ℝ)^30,2049,by positivity,by norm_num,max 40 r', by omega,?_⟩
  intro r hr
  obtain ⟨E,hE⟩ := hr' r (by omega)
  have hr40 : 40 ≤ r := by omega
  constructor
  · intro s hg
    have hh : (2:ℕ)^(2*r)/2^30 < s := by
      by_contra! hs
      exact (not_good_of_lifted (10*r) (2*r) _ s E hE hs) ((good_transfer _ _ _).mp hg)
    have hnat : (2:ℕ)^(2*r) < s*2^30 := (Nat.div_lt_iff_lt_mul (by decide : 0 < (2:ℕ)^30)).mp hh
    have hreal : (2:ℝ)^(2*r) < (s:ℝ)*2^30 := by exact_mod_cast hnat
    have hh' := (div_lt_iff₀ (by positivity : (0:ℝ)<2^30)).mpr hreal
    rw [one_div, inv_mul_eq_div]
    exact hh'.le
  · refine ⟨2049*2^(2*r), (good_transfer _ _ _).mpr ?_, ?_⟩
    · intro P Q hp hq hm
      exact upper r hr40 P Q hp.1 hq.1 hm
    · push_cast
      rfl

theorem exact_frozen
    (lower : ∀ᶠ r : ℕ in atTop, ∃ E, Lifted (2^(10*r)) (2*r) (2^(2*r)/2^30) E)
    (upper : ∀ r : ℕ, 40 ≤ r → ∀ P Q : MatrixFin (10*r),
      (∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/((2:ℝ)^(10*r))^2) →
      (∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 2/((2:ℝ)^(10*r))^2) →
      (∀ k, ∀ j ≤ 2049*2^(2*r), mom (10*r) P k j = mom (10*r) Q k j) →
      |tri (10*r) P-tri (10*r) Q| ≤ 1/(2:ℝ)^(2*r)) :
    open scoped Classical in
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
    let d := 10*r
    let val := fun x : Fin d → Bool => ∑ i : Fin d, if x i = true then (2:ℕ)^i.val else 0
    let ok := fun P : (Fin d → Bool) → (Fin d → Bool) → ℝ =>
     (∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/((2:ℝ)^d)^2) ∧
     (∀ x, (∑ y, P x y) = 1/(2:ℝ)^d ∧ (∑ y, P y x) = 1/(2:ℝ)^d) ∧
     ∀ A B : Finset (Fin d), A.card+B.card ≤ 2*r → ∀ u v : Fin d → Bool,
     (∑ x, ∑ y, if (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, y j = v j) then P x y else 0) =
      1/(2:ℝ)^(A.card+B.card)
    let F := fun P : (Fin d → Bool) → (Fin d → Bool) → ℝ =>
     ∑ x, ∑ y, if val x + val y < 2^d then P x y else 0
    let moment := fun (P : (Fin d → Bool) → (Fin d → Bool) → ℝ) (k : ℤ) (j : ℕ) =>
     ∑ x, ∑ y, if (val x:ℤ)-val y=k then P x y * (((val x:ℝ)+val y)/(2*2^d))^j else 0
    let good := fun s : ℕ => ∀ P Q, ok P → ok Q →
     (∀ k, ∀ j ≤ s, moment P k j = moment Q k j) → |F P-F Q| ≤ 1/(2:ℝ)^(2*r)
    (∀ s, good s → c*2^(2*r) ≤ (s:ℝ)) ∧ ∃ s, good s ∧ (s:ℝ) ≤ C*2^(2*r) :=
  assemble lower upper

end
end X10

