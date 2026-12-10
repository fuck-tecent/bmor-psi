import Mathlib
open Real Finset
namespace SharpRamanujan
noncomputable def rms (X:ℕ) (S:Finset ℕ) (f:ℕ→ℝ):ℝ := sqrt ((∑ n ∈ S,(f n)^2)/(X:ℝ))
lemma rms_add (X:ℕ) (S:Finset ℕ) (f g:ℕ→ℝ) :
    rms X S (fun n=>f n+g n)≤rms X S f+rms X S g := by
  let v := fun (k:ℕ→ℝ)=> (WithLp.toLp 2 (fun n:S=>k n) : EuclideanSpace ℝ S)
  have he (k:ℕ→ℝ) : rms X S k=‖v k‖/sqrt (X:ℝ) := by
    rw [rms,sqrt_div (sum_nonneg fun n _=>sq_nonneg _),EuclideanSpace.norm_eq]
    simp only [v,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs]
    rw [Finset.sum_coe_sort S (fun n:ℕ=>(k n)^2)]
  have hadd : v (fun n=>f n+g n)=v f+v g := by ext; rfl
  rw [he,he,he,hadd,←add_div]
  exact div_le_div_of_nonneg_right (norm_add_le ..) (sqrt_nonneg _)
lemma floor_power {X:ℕ} (hX:0<X) {ε:ℝ} (he:0<ε) (he':ε<1/4) :
    ((⌊sqrt (X:ℝ)⌋₊:ℕ):ℝ)^(-(1/2-2*ε)) ≤ 2*(X:ℝ)^(-1/4+ε) := by
  let T := ⌊sqrt (X:ℝ)⌋₊
  let p := 1/2-2*ε
  have hp : 0≤p := by dsimp only [p];linarith
  have hT : 0<T := Nat.floor_pos.mpr (one_le_sqrt.mpr (by exact_mod_cast hX))
  have htr : (1:ℝ)≤T := by exact_mod_cast hT
  have htr0 : 0<(T:ℝ) := by linarith
  have hx0 : (0:ℝ)<X := by exact_mod_cast hX
  have hs : sqrt (X:ℝ)≤2*(T:ℝ) := by linarith [Nat.lt_floor_add_one (sqrt (X:ℝ))]
  have H : (sqrt (X:ℝ))^p ≤ 2*(T:ℝ)^p := calc
    _ ≤ (2*(T:ℝ))^p := rpow_le_rpow (sqrt_nonneg _) hs hp
    _ = (2:ℝ)^p*(T:ℝ)^p := mul_rpow (by norm_num) htr0.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show p≤1 by dsimp [p];linarith)
  have hneg : (T:ℝ)^(-p) ≤ 2*(sqrt (X:ℝ))^(-p) := by
    rw [rpow_neg htr0.le,rpow_neg (sqrt_nonneg _),←one_div,←div_eq_mul_inv]
    exact (div_le_div_iff₀ (rpow_pos_of_pos htr0 _) (rpow_pos_of_pos (sqrt_pos.mpr hx0) _)).mpr (by simpa using H)
  apply hneg.trans_eq
  rw [sqrt_eq_rpow,←rpow_mul hx0.le]
  congr 2 <;> dsimp [p] <;> ring
end SharpRamanujan