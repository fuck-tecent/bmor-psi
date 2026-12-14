import Conjectures.Goldbach.Ogp12FactorWeighted.FwSheets
import Conjectures.Goldbach.Ogp12FactorWeighted.FwGCover

/- Apply the difference estimate to the dense norm class and use all
   resonant directions for the bound on the distance to the centre.
   The final lifting follows Ogp12FiWeighted.CaptureGeometry. -/

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

open scoped Classical

variable {X θ R Y T D U E H F Z V ρ : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ}
  {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ}

def Suitable (R B Z D U : ℝ) (q : ℕ) :=
  ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ m ∣ q ∧
    324 * D * Difference.loss B R Z m ≤ B^4 ∧ 18 * Difference.loss B R Z m * R ≤ B^4 * U

structure AmplifiedRange (R Y D U E Z H V ρ : ℝ) : Prop where
  positive : 0 < Z
  wide : 50 * R * Z < Y
  error : 36 * Z * D ≤ E * Real.sqrt Y
  radius : 36 * Z * D * H ≤ ρ * R * Real.sqrt Y
  low : LowOrders Y U Z H V

lemma amplified_charge (b : AmplifiedRange R Y D U E Z H V ρ) (hr : 0 < R) (hd : 0 < D)
    {m d u h r x : ℝ} (hm : 0 < m) (hu : h ≤ u) (hh : 0 < h) (hhr : h ≤ r) (hr' : r ≤ R)
    (hr₀ : R / 2 ≤ r) (hx : 0 ≤ x) (he : u ≤ d * h) (hdU : d * R ≤ U) (hk : m * d ≤ 18 * Y)
    (hx' : m * d * (x * r) ≤ 18 * Real.sqrt Y * D) (hm' : Y / Z < m * h) :
    u ≤ U ∧ u * x ≤ E * h ∧ u ≤ 18 * Z * h ^ 2 ∧ (h ≤ H → x ≤ ρ) := by
  have hz := b.positive
  have hy := lt_trans (by positivity : 0 < 50 * R * Z) b.wide
  have hy' := Real.sqrt_pos.mpr hy
  have hyq := Real.sq_sqrt hy.le
  have hrp : 0 < r := by linarith
  have hmz := (div_lt_iff₀ hz).mp hm'
  have hd' : d ≤ 18 * Z * h := (mul_le_mul_iff_right₀ hm).mp (by linarith only [hk, hmz])
  have hdh : u ≤ 18 * Z * h ^ 2 := he.trans (by rw [sq, ← mul_assoc]; gcongr)
  have hh' := hhr.trans hr'
  have hx₁ : u * x * (R * Real.sqrt Y) ≤ 36 * Z * D * h ^ 2 := by
    apply (mul_le_mul_iff_right₀ hy').mp
    calc
      _ = Y * u * x * R := by linear_combination u * x * R * hyq
      _ ≤ m * h * Z * (d * h) * x * (2 * r) := by
        have hu' : 0 ≤ u := by linarith
        have hd₀ : 0 < d := pos_of_mul_pos_left ((hh.trans_le hu).trans_le he) hh.le
        gcongr; linarith
      _ = (m * d * (x * r)) * (2 * Z * h ^ 2) := by ring
      _ ≤ 18 * Real.sqrt Y * D * (2 * Z * h ^ 2) := by gcongr
      _ = _ := by ring
  have hd : 0 ≤ d := (pos_of_mul_pos_left ((hh.trans_le hu).trans_le he) hh.le).le
  refine ⟨he.trans ((mul_le_mul_of_nonneg_left hh' hd).trans hdU), ?_, hdh, ?_⟩
  · apply (mul_le_mul_iff_left₀ (by positivity : 0 < R * Real.sqrt Y)).mp
    linarith only [hx₁, mul_le_mul_of_nonneg_right b.error (mul_nonneg hh.le hr.le),
      mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 36 * Z * D * h)]
  · intro hh₀
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < R * Real.sqrt Y)).mp
    apply (mul_le_mul_iff_left₀ hh).mp
    linarith only [hx₁, mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x * (R * Real.sqrt Y)),
      mul_le_mul_of_nonneg_left hh₀ (by positivity : 0 ≤ 36 * Z * D * h), mul_le_mul_of_nonneg_right b.radius hh.le]

theorem fw_capture (p : FwBlock X θ R Y T D Q c W f) (b : AmplifiedRange R Y D U E Z H V ρ)
    (hgood : ∀ q ∈ Q, Suitable R (Real.sqrt Y) Z D U q) :
    FwCaptured Y D U E Z V ρ Q c W (fun t => t ∈ boxUnit) := by
  intro q hq t
  by_cases hsmall : SparseSheet q (c q) Y D Z W t
  · exact Or.inl hsmall
  right
  unfold SparseSheet at hsmall
  push Not at hsmall
  obtain ⟨i,_,hi⟩ := hsmall
  let M := resonant q (c q) W D t i
  let A := wings q W D t
  have hq' := p.pos q hq
  have hz := b.positive
  have hr := p.radius
  have hy := lt_trans (by positivity : 0 < 50 * R * Z) b.wide
  obtain ⟨⟨hr₀,hr'⟩,hqcop,_⟩ := p.moduli q hq
  obtain ⟨k,hk,hks,hkq,htn,hor⟩ := hgood q hq
  have hh : Y < M.card * (q : ℝ) * Z := (div_lt_iff₀ hz).mp hi
  have hn : 0 < (M.card : ℝ) := pos_of_mul_pos_left (pos_of_mul_pos_left
    (hy.trans hh) hz.le) (Nat.cast_nonneg _)
  have hs (w : ℤ × ℤ) (hw : w ∈ M) :
      w ∈ W ∧ admissible q (c q) w i ∧ NearInteger D (lineArg q w t) := mem_filter.mp hw
  have ht : M ⊆ A := fun w hw => mem_filter.mpr ⟨(hs w hw).1,(hs w hw).2.2⟩
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  have hwi := (hs w hw).2.1
  obtain ⟨hu,hv⟩ := unit_of_product hqcop hwi
  have hcircle : Difference.Circle (M.image turn) k (rad w) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    have hm : Nat.ModEq q (rad u) (rad w) :=
      Nat.ModEq.cancel_right_of_coprime hv.symm ((hs u hu).2.1.trans hwi.symm)
    rw [Difference.norm, ← rad_int,rad_turn,Int.natCast_modEq_iff]
    exact hm.of_dvd hkq
  obtain ⟨hp,hb⟩ := fw_turned_frame p (show A ⊆ W from filter_subset _ _)
  have hcard := card_image_of_injective A turn_injective
  have he (v : ℤ × ℤ) (hv : v ∈ A.image turn) : NearInteger D (phaseDot v (q • t)) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact wings_near hz
  have hmass : Real.sqrt Y ^ 2 < (M.image turn).card * R * Z := by
    rw [Real.sq_sqrt hy.le,card_image_of_injective _ turn_injective]
    exact hh.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' hn.le) hz.le)
  obtain ⟨d,hd,s,hs',hc,hx,hU⟩ := Difference.covering hp hb (Real.sqrt_pos.mpr hy) hr hz
    (Finset.image_mono turn ht) (by rw [Real.sq_sqrt hy.le];exact b.wide) hmass hk hks
    (hu.of_dvd_right hkq) hcircle p.width he htn hor
  rw [hcard,Real.sq_sqrt hy.le] at hc
  rw [hcard] at hx
  have ha' : 0 < A.card := card_pos.mpr ⟨w,ht hw⟩
  apply lift_grouping hq' hd hs'
  intro j hj h heq hm'
  let a := centreLift q s j
  obtain ⟨hu, he'⟩ := lift_order hq' hd hs' j
  rw [heq] at he'
  have hle : orderPoint a ≤ d * h := he' ▸ Nat.mul_le_mul_right h (Nat.le_of_dvd hd (order_min hs'))
  have hhr : h ≤ q := Nat.le_of_dvd hq' (heq ▸ Nat.gcd_dvd_right _ _)
  have hhu : h ≤ orderPoint a := Nat.le_of_dvd hu (heq ▸ Nat.gcd_dvd_left _ _)
  have hh : 0 < h := heq ▸ Nat.gcd_pos_of_pos_right _ hq'
  rw [← lift_displacement hq' t s j] at hx
  obtain ⟨hu', hd', hsmall, hnear⟩ := amplified_charge b hr p.width
    (by exact_mod_cast (show 0 < A.card by omega) : 0 < (A.card : ℝ)) (Nat.cast_le.mpr hhu)
    (Nat.cast_pos.mpr hh) (Nat.cast_le.mpr hhr) hr' hr₀ (displacement_pos _ _) (by exact_mod_cast hle)
    hU hc hx hm'
  exact exceptional_of_lift b.low hq' (mem_filter.mp hj).2
    ⟨hu, (order_spec (Nat.mul_pos hd hq') (order_translate hq' hs' j)).2.1, hu', hd'⟩ heq (Or.inl hsmall) hnear

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
