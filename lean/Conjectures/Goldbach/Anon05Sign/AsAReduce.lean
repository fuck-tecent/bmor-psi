import Conjectures.Goldbach.Anon05Sign.AsABase
import Conjectures.Goldbach.Ogp05DiskAll.Boundary

open GaussDisk GaussianChen Finset Filter Real
open scoped Classical
noncomputable section
namespace As05


def S (X : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Icc (-(X : ℤ)) (X : ℤ))).filter
    (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))

def Z (w : ℤ × ℤ) : GaussianInt := ⟨w.1,w.2⟩

def l (z : GaussianInt) : ℤ :=
  (-1 : ℤ) ^ (UniqueFactorizationMonoid.factors z).card

def count (X : ℕ) (s t : ℤ) :=
  ((S X).filter fun w => l (Z w) = s ∧ l (Z w + 1) = t).card

lemma Z_inj : Function.Injective Z := by
  intro u v h
  exact Prod.ext (congrArg (fun x : GaussianInt => x.re) h)
    (congrArg (fun x : GaussianInt => x.im) h)

lemma in_S {X : ℕ} {w : ℤ × ℤ} :
    w ∈ S X ↔ Z w ∈ disk X ∧ Z w ≠ 0 ∧ Z w + 1 ≠ 0 := by
  have hzero : Z (0,0) = 0 := rfl
  have hneg : Z (-1,0) = -1 := rfl
  have h1 : Z w ≠ 0 ↔ w ≠ (0,0) := by rw [← hzero, Z_inj.ne_iff]
  have h2 : Z w + 1 ≠ 0 ↔ w ≠ (-1,0) := by
    rw [Ne, add_eq_zero_iff_eq_neg, ← hneg, Z_inj.eq_iff]
  have h3 : N (Z w) ≤ X ↔ w.1^2 + w.2^2 ≤ (X : ℤ) := by
    rw [N_nat, Nat.cast_le]
    rw [← Int.ofNat_le, gnorm_eq_int]
    rfl
  rw [S, mem_filter, mem_product, mem_Icc, mem_Icc, mem_disk, h1, h2, h3]
  refine ⟨And.right, fun hh => ⟨?_, hh⟩⟩
  have e := hh.1
  have hsq (x : ℤ) : x ≤ x^2 ∧ -x ≤ x^2 := by
    by_cases h : x = 0
    · simp [h]
    rcases (lt_or_gt_of_ne h) with hlt | hgt
    · have : x ≤ -1 := by omega
      constructor <;> nlinarith
    · have : 1 ≤ x := by omega
      constructor <;> nlinarith
  have hx := hsq w.1
  have hy := hsq w.2
  have := sq_nonneg w.1
  have := sq_nonneg w.2
  omega

lemma S_lower {X : ℕ} (hX : 10000 ≤ X) : (X : ℝ) ≤ (S X).card := by
  have hc : (disk X).card ≤ (S X).card + 2 := by
    have hsub : disk X ⊆ ((S X).image Z ∪ {0,-1}) := by
      intro z hz
      by_cases h : z = 0 ∨ z = -1
      · exact mem_union_right _ (by simpa using h)
      have h₁ : z ≠ 0 ∧ z ≠ -1 := not_or.mp h
      refine mem_union_left _ (mem_image.mpr ⟨(z.re,z.im), in_S.mpr ?_, rfl⟩)
      change z ∈ disk X ∧ z ≠ 0 ∧ z + 1 ≠ 0
      exact ⟨hz, h₁.1, mt add_eq_zero_iff_eq_neg.mp h₁.2⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add card_image_le (by simp)
  have hh : ((disk X).card : ℝ) ≤ (S X).card + 2 := by exact_mod_cast hc
  have hx : (10000 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) ≤ X := by positivity
  have hs : 100 ≤ √(X : ℝ) := by nlinarith [Real.sq_sqrt hx0, sqrt_nonneg (X : ℝ)]
  have hp := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hx0
  nlinarith [(abs_le.mp (disk_count hx0)).1, Real.sq_sqrt hx0,
    mul_le_mul_of_nonneg_right hs (sqrt_nonneg (X : ℝ))]

lemma S_sum (X : ℕ) (f : GaussianInt → ℂ) (hz : f 0 = 0) (hm : f (-1) = 0) :
    (∑ z ∈ disk X, f z) = ∑ w ∈ S X, f (Z w) := by
  rw [← sum_image (f := f) (Z_inj.injOn (s := ↑(S X)))]
  symm
  refine sum_subset ?_ ?_
  · intro z h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    exact (in_S.mp hw).1
  · intro z h hn
    by_cases he : z = 0 ∨ z = -1
    · rcases he with (rfl|rfl) <;> assumption
    have h₁ := not_or.mp he
    exfalso
    refine hn (mem_image.mpr ⟨(z.re,z.im), in_S.mpr ?_, rfl⟩)
    change z ∈ disk X ∧ z ≠ 0 ∧ z + 1 ≠ 0
    exact ⟨h, h₁.1, mt add_eq_zero_iff_eq_neg.mp h₁.2⟩



lemma Lf_cast {z : GaussianInt} (hz : z ≠ 0) : Lf z = (l z : ℂ) := by
  simp [Lf, hz, l]

lemma sign_ite (z : GaussianInt) (s : ℤ) (hs : |s| = 1) :
    1 + (s : ℂ) * (l z : ℂ) = if l z = s then 2 else 0 := by
  have ha : l z = 1 ∨ l z = -1 := neg_one_pow_eq_or _ _
  have hb : s = 1 ∨ s = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hs
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> norm_num [ha,hb]

def pairExpr (s t : ℤ) (z : GaussianInt) : ℂ :=
  s * (Lf z * Uf (z+1)) + t * (Uf z * Lf (z+1)) +
    (s:ℂ) * t * (Lf z * Lf (z+1))

lemma sign_pair (z : GaussianInt) (hz : z ≠ 0) (hz' : z+1 ≠ 0)
    (s t : ℤ) (hs : |s| = 1) (ht : |t| = 1) :
    pairExpr s t z = (if l z = s ∧ l (z+1) = t then (4:ℂ) else 0) - 1 := by
  rw [pairExpr, Lf_cast hz, Lf_cast hz', Uf, ite_eq_right hz', Uf, ite_eq_right hz]
  calc
    _ = (1 + (s : ℂ) * (l z : ℂ)) * (1 + (t : ℂ) * (l (z+1) : ℂ)) - 1 := by ring
    _ = _ := by
      rw [sign_ite z s hs, sign_ite (z+1) t ht]
      by_cases h1 : l z = s <;> by_cases h2 : l (z+1) = t <;> norm_num [h1,h2]

theorem sign_identity (X : ℕ) (s t : ℤ) (hs : |s| = 1) (ht : |t| = 1) :
    4 * (count X s t : ℂ) - (S X).card =
      (s:ℂ) * corr X Lf Uf 1 1 0 + (t:ℂ) * corr X Uf Lf 1 1 0 +
        (s:ℂ) * t * corr X Lf Lf 1 1 0 := by
  have h0 : pairExpr s t 0 = 0 := by simp [pairExpr,Lf,Uf]
  have hm : pairExpr s t (-1) = 0 := by simp [pairExpr,Lf,Uf]
  have he : coset X 1 0 = disk X := by simp [coset]
  symm
  calc
    _ = ∑ z ∈ disk X, pairExpr s t z := by
      simp only [corr, he, pairExpr, Finset.mul_sum, sum_add_distrib]
    _ = ∑ w ∈ S X, pairExpr s t (Z w) := S_sum X _ h0 hm
    _ = ∑ w ∈ S X, ((if l (Z w) = s ∧ l (Z w + 1) = t then (4:ℂ) else 0) - 1) := by
      apply sum_congr rfl
      intro w hw
      exact sign_pair _ (in_S.mp hw).2.1 (in_S.mp hw).2.2 s t hs ht
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      simp [count,mul_comm]



lemma corr_shift {X : ℝ} (hX : 1 ≤ X) :
    ‖corr X Uf Lf 1 1 0 - corr X Lf Uf (-1) 1 0‖ ≤ 200 * √X := by
  let F : GaussianInt → ℂ := fun z => Lf z * Uf (z + -1)
  have hf : ∀ z, ‖F z‖ ≤ 1 := by
    intro z
    dsimp [F]
    rw [norm_mul]
    simpa using mul_le_mul (Lf_B.2.1 z) (Uf_B.2.1 (z + -1)) (norm_nonneg _) zero_le_one
  have h1 : 1 ≤ √X := by simpa using sqrt_le_sqrt hX
  have hh : ‖GaussDisk.ι 1‖ ≤ 1 := by simp
  have hs := disk_translate (zero_le_one.trans hX) le_rfl h1 hh zero_le_one hf
  have he : coset X 1 0 = disk X := by simp [coset]
  have hF (z : GaussianInt) : F (1+z) = Uf z * Lf (z+1) := by
    simp [F,add_comm 1 z,mul_comm]
  simpa only [corr,he,hF,mul_one,F] using hs

lemma sign_norm (s : ℤ) (hs : |s| = 1) : ‖(s : ℂ)‖ = 1 := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hs with rfl | rfl <;> simp

lemma abs_error {X : ℕ} (s t : ℤ) (hs : |s| = 1) (ht : |t| = 1)
    {B : ℝ} (hX : 1 ≤ (X:ℝ)) (h₁ : ‖corr X Lf Lf 1 1 0‖ ≤ B)
    (h₂ : ‖corr X Lf Uf 1 1 0‖ ≤ B) (h₃ : ‖corr X Lf Uf (-1) 1 0‖ ≤ B) :
    |4 * (count X s t : ℝ) - (S X).card| ≤ 3 * B + 200 * √(X:ℝ) := by
  have h4 := norm_le_norm_sub_add (corr X Uf Lf 1 1 0) (corr X Lf Uf (-1) 1 0)
  have h5 := h4.trans (add_le_add (corr_shift hX) h₃)
  have he : |4 * (count X s t : ℝ) - (S X).card| =
      ‖4 * (count X s t : ℂ) - (S X).card‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rw [he, sign_identity X s t hs ht]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, sign_norm s hs, sign_norm t ht]
  linarith

lemma log_bound (γ : ℝ) :
    ∀ᶠ X : ℕ in atTop, (Real.log X)^γ ≤ √(X : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop γ (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hx
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs,one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) (1/2:ℝ)),Real.sqrt_eq_rpow] using hx

lemma fraction_bound {x m a C L : ℝ} (hx : 0 < x) (hm : x ≤ m) (hC : 0 < C)
    (hL : 0 < L) (hl : L ≤ √x) (he : |4*a-m| ≤ 3 * (C * x / L) + 200 * √x) :
    |a/m - 1/4| ≤ (3*C+200)/L := by
  have hm' := hx.trans_le hm
  have h1 : √x * L ≤ x := by
    simpa only [Real.mul_self_sqrt hx.le] using mul_le_mul_of_nonneg_left hl (sqrt_nonneg x)
  have h2 : |4*a-m| * L ≤ (3*C + 200) * x := by
    refine (mul_le_mul_of_nonneg_right he hL.le).trans ?_
    rw [add_mul, mul_assoc 3, div_mul_cancel₀ _ hL.ne']
    linarith
  have h3 : a/m - 1/4 = (4*a - m)/(4*m) := by field_simp
  rw [h3, abs_div, abs_of_pos (by positivity : 0 < 4*m)]
  apply (div_le_div_iff₀ (by positivity) hL).mpr
  exact h2.trans (mul_le_mul_of_nonneg_left (by linarith : x ≤ 4*m) (by positivity))

theorem reduce (C γ : ℝ) (hC : 0 < C) (hγ : 0 < γ) (N : ℕ)
    (hc : ∀ X : ℕ, N ≤ X →
      ‖corr X Lf Lf 1 1 0‖ ≤ C * X / Real.log X ^ γ ∧
      ‖corr X Lf Uf 1 1 0‖ ≤ C * X / Real.log X ^ γ ∧
      ‖corr X Lf Uf (-1) 1 0‖ ≤ C * X / Real.log X ^ γ) : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let _U := fun X : ℕ => Real.log (Real.log X)
    let Z := fun z : ℤ × ℤ => (⟨z.1,z.2⟩ : GaussianInt)
    let l := fun z : GaussianInt => (-1 : ℤ)^(UniqueFactorizationMonoid.factors z).card
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let T := S X
    ∀ s t : ℤ, |s| = 1 → |t| = 1 → |((T.filter (fun z => l (Z z) = s ∧ l (Z z+1) = t)).card : ℝ)/T.card - 1/4| ≤ C / (Real.log X)^γ) := by
  dsimp only
  obtain ⟨n, hn⟩ := eventually_atTop.1 (log_bound γ)
  refine ⟨3*C+200, γ, by positivity, hγ, max (max n N) 10000, ?_⟩
  intro X hx s t hs ht
  have hX : 10000 ≤ X := by omega
  have hx' : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hp := Real.log_pos hx'
  obtain ⟨h₁,h₂,h₃⟩ := hc X (by omega)
  change |(count X s t : ℝ)/(S X).card - 1/4| ≤ _
  exact fraction_bound (by positivity) (S_lower hX) hC
    (by positivity) (hn X (by omega)) (abs_error s t hs ht hx'.le h₁ h₂ h₃)

end As05
