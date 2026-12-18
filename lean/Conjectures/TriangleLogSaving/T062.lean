import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Set

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.T062 : (∀ (a b m B ε0 ε1 r : ℝ) (Z Z' U U' : ℝ → ℝ),
  a < b → 0 < m → 0 ≤ B → 0 ≤ ε0 → 0 ≤ ε1 → 0 < r →
  (∀ x ∈ Set.Icc a b, HasDerivAt Z (Z' x) x ∧ HasDerivAt U (U' x) x) →
  (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |Z' x - Z' y| ≤ B * |x - y|) →
  (∀ x ∈ Set.Icc a b, |U x| ≤ ε0 ∧ |U' x| ≤ ε1) →
  (∀ γ Δ : ℝ,
    a ≤ γ - r → γ + r ≤ b → Z γ = 0 → m ≤ |Z' γ| →
    (∀ x ∈ Set.Icc (γ - r) (γ + r), m / 2 ≤ |Z' x| ∧ 0 < Z' x * Z' γ) →
    |Δ| < r → Z (γ + Δ) + U (γ + Δ) = 0 →
    |Δ| ≤ 2 * ε0 / m ∧
    |Δ + U γ / Z' γ| ≤ 2 * B * ε0 ^ 2 / (m ^ 3) + 2 * ε0 * ε1 / (m ^ 2)) ∧
  (∀ γ1 γ2 Δ1 Δ2 : ℝ,
    a ≤ γ1 - r → γ1 + r ≤ b → a ≤ γ2 - r → γ2 + r ≤ b →
    Z γ1 = 0 → Z γ2 = 0 → m ≤ |Z' γ1| → m ≤ |Z' γ2| →
    Z' γ1 * Z' γ2 < 0 → 0 < U γ1 * U γ2 →
    (∀ x ∈ Set.Icc (γ1 - r) (γ1 + r), m / 2 ≤ |Z' x| ∧ 0 < Z' x * Z' γ1) →
    (∀ x ∈ Set.Icc (γ2 - r) (γ2 + r), m / 2 ≤ |Z' x| ∧ 0 < Z' x * Z' γ2) →
    |Δ1| < r → |Δ2| < r →
    Z (γ1 + Δ1) + U (γ1 + Δ1) = 0 → Z (γ2 + Δ2) + U (γ2 + Δ2) = 0 →
    2 * B * ε0 ^ 2 / (m ^ 3) + 2 * ε0 * ε1 / (m ^ 2) < |U γ1 / Z' γ1| →
    2 * B * ε0 ^ 2 / (m ^ 3) + 2 * ε0 * ε1 / (m ^ 2) < |U γ2 / Z' γ2| →
    Δ1 * Δ2 < 0)) := by
  intro a b m B u v r Z D U V ab pm pb pu pv pr hd lip small
  let R := 2*B*u^2/m^3 + 2*u*v/m^2
  have main (y d : ℝ) (l : a ≤ y-r) (h : y+r ≤ b) (zy : Z y = 0) (my : m ≤ |D y|)
      (good : ∀ x ∈ Icc (y-r) (y+r), m/2 ≤ |D x| ∧ 0 < D x * D y)
      (dr : |d| < r) (zero : Z (y+d) + U (y+d) = 0) :
      |d| ≤ 2*u/m ∧ |d+U y/D y| ≤ R := by
    let X := fun t : ℝ => y+t*d
    have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : X t ∈ Icc (y-r) (y+r) := by
      have z : |t*d| ≤ r := by
        rw [abs_mul,abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans dr.le
      rw [abs_le] at z
      unfold X
      constructor <;> linarith
    have inc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : X t ∈ Icc a b :=
      Icc_subset_Icc l h (mem t ht)
    have dx (t : ℝ) : HasDerivAt X d t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const d).const_add y
    have dz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt (Z ∘ X) (D (X t)*d) t := (hd _ (inc t ht)).1.comp t (dx t)
    obtain ⟨t,ht,et⟩ := exists_hasDerivAt_eq_slope (Z ∘ X) (fun s => D (X s)*d)
      (by norm_num : (0:ℝ)<1) (fun s hs => (dz s hs).continuousAt.continuousWithinAt)
      (fun s hs => dz s (Ioo_subset_Icc_self hs))
    have z0 : X 0 = y := by simp [X]
    have z1 : X 1 = y+d := by simp [X]
    simp only [Function.comp_apply,z0,z1,zy,sub_zero,div_one] at et
    have bd : |d| ≤ 2*u/m := by
      have s := (small (y+d) (z1 ▸ inc 1 (right_mem_Icc.mpr zero_le_one))).1
      have q := mul_le_mul_of_nonneg_right (good _ (mem t (Ioo_subset_Icc_self ht))).1 (abs_nonneg d)
      rw [← abs_mul,et,show Z (y+d) = -U (y+d) by linarith,abs_neg] at q
      rw [le_div_iff₀ pm]
      linarith
    refine ⟨bd,?_⟩
    let F := fun t => Z (X t)+U (X t)-D y*(t*d)
    let G := fun t => D (X t)*d + V (X t)*d - D y*d
    let P := fun t : ℝ => B*d^2*t^2/2 + v*|d| *t
    let Q := fun t => B*d^2*t + v*|d|
    have df (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt F (G s) s := by
      have du := (hd _ (inc s hs)).2.comp s (dx s)
      convert ((dz s hs).add du).sub (((hasDerivAt_id' s).mul_const d).const_mul (D y)) using 1
      · rfl
      unfold G
      ring
    have dp (s : ℝ) : HasDerivAt P (Q s) s := by
      convert ((((hasDerivAt_id' s).pow 2).const_mul (B*d^2)).div_const 2).add
        ((hasDerivAt_id' s).const_mul (v*|d|)) using 1
      unfold Q
      ring
    have eq (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |G s| ≤ Q s := by
      have ly := lip _ (inc s hs) y ⟨by linarith,by linarith⟩
      rw [show X s-y = s*d by unfold X;ring,abs_mul,abs_of_nonneg hs.1] at ly
      rw [show G s = (D (X s)-D y)*d+V (X s)*d by unfold G;ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_right ly (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (small _ (inc s hs)).2 (abs_nonneg _))).trans_eq ?_
      unfold Q
      rw [← sq_abs d]
      ring
    have grow (f g : ℝ → ℝ) (der : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g s) s)
        (nn : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g s) : f 0 ≤ f 1 := by
      obtain ⟨s,hs,es⟩ := exists_hasDerivAt_eq_slope f g (by norm_num : (0:ℝ)<1)
        (fun x hx => (der x hx).continuousAt.continuousWithinAt)
        (fun x hx => der x (Ioo_subset_Icc_self hx))
      rw [sub_zero,div_one] at es
      exact sub_nonneg.mp (es ▸ nn s (Ioo_subset_Icc_self hs))
    have q1 := grow (fun t => P t + F t) (fun t => Q t + G t) (fun s hs => (dp s).add (df s hs))
      (fun s hs => by linarith only [(abs_le.mp (eq s hs)).1])
    have q2 := grow (fun t => P t - F t) (fun t => Q t - G t) (fun s hs => (dp s).sub (df s hs))
      (fun s hs => by linarith only [(abs_le.mp (eq s hs)).2])
    simp only [F,P,z0,z1,zero,zy,zero_mul,one_mul,mul_zero,mul_one,one_pow,
      zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_add,add_zero,sub_zero] at q1 q2
    have r1 : |D y*d + U y| ≤ B*d^2/2 + v*|d| := by
      rw [abs_le];constructor <;> linarith only [q1,q2]
    have h2 := pow_le_pow_left₀ (abs_nonneg d) bd 2
    rw [sq_abs] at h2
    have bn := mul_le_mul_of_nonneg_left h2 pb
    have vn := mul_le_mul_of_nonneg_left bd pv
    have dy : D y ≠ 0 := abs_pos.mp (pm.trans_le my)
    rw [show d+U y/D y = (D y*d+U y)/D y by field_simp,abs_div]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) pm my).trans ?_
    rw [div_le_iff₀ pm]
    calc
      _ ≤ B*(2*u/m)^2/2+v*(2*u/m) := by linarith only [r1,bn,vn]
      _ = R*m := by unfold R;field_simp
  refine ⟨main,?_⟩
  intro y z d e l1 h1 l2 h2 zy zz my mz neg pos gy gz dr er ex ez t1 t2
  have s1 := (main y d l1 h1 zy my gy dr ex).2.trans_lt t1
  have s2 := (main z e l2 h2 zz mz gz er ez).2.trans_lt t2
  have q : U y/D y * (U z/D z) < 0 := by
    rw [div_mul_div_comm]
    exact div_neg_of_pos_of_neg pos neg
  rw [abs_lt] at s1 s2
  rcases mul_neg_iff.mp q with h|h
  · rw [abs_of_pos h.1] at s1
    rw [abs_of_neg h.2] at s2
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · rw [abs_of_neg h.1] at s1
    rw [abs_of_pos h.2] at s2
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
