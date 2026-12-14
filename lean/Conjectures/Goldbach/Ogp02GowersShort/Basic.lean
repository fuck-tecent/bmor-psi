import Mathlib

noncomputable section
namespace OGPWindow
open Finset
open scoped Classical

def B (f : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b

def extZero (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n

theorem ext_pos {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ) : extZero f n = f n :=
  ite_eq_right hn.ne'

theorem B.ext_bound {f : ℕ → ℂ} (hf : B f) (n : ℕ) : ‖extZero f n‖ ≤ 1 := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [extZero]
  · rw [ext_pos hn]
    exact hf.1 n hn

theorem B.ext_mul {f : ℕ → ℂ} (hf : B f) (a b : ℕ) (hab : Nat.Coprime a b) :
    extZero f (a*b) = extZero f a * extZero f b := by
  obtain rfl | ha := Nat.eq_zero_or_pos a
  · simp [extZero]
  obtain rfl | hb := Nat.eq_zero_or_pos b
  · simp [extZero]
  rw [ext_pos (Nat.mul_pos ha hb), ext_pos ha, ext_pos hb, hf.2 a b ha hb hab]

def verts (s : ℕ) := (univ : Finset (Fin s)).powerset

abbrev Cube (s : ℕ) := ℤ × (Fin s → ℤ)

def pt {s : ℕ} (x : Cube s) (S : Finset (Fin s)) : ℤ := x.1 + ∑ i ∈ S, x.2 i

def cubes (s X : ℕ) : Finset (Cube s) :=
  let I := Icc (1 : ℤ) (X : ℤ)
  let J := Icc (-(X : ℤ)) (X : ℤ)
  (I ×ˢ (Fintype.piFinset (fun _ : Fin s => J))).filter (fun x => ∀ S ∈ verts s, pt x S ∈ I)

def weight (f : ℕ → ℂ) {s : ℕ} (x : Cube s) (S : Finset (Fin s)) : ℂ :=
  if Even S.card then f (pt x S).toNat else star (f (pt x S).toNat)

def total (s X : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ x ∈ cubes s X, ∏ S ∈ verts s, weight f x S

def U (s X : ℕ) (f : ℕ → ℂ) : ℝ :=
  (‖total s X f‖ / (cubes s X).card) ^ (1/(2:ℝ)^s : ℝ)

theorem verts_mem {s : ℕ} (S : Finset (Fin s)) : S ∈ verts s :=
  mem_powerset.mpr (subset_univ _)

theorem cubes_iff {s X : ℕ} {x : Cube s} :
    x ∈ cubes s X ↔ ∀ S, 1 ≤ pt x S ∧ pt x S ≤ (X : ℤ) := by
  constructor
  · intro hx S
    exact mem_Icc.mp ((mem_filter.mp hx).2 S (verts_mem S))
  · intro h
    have hx := h ∅
    simp only [pt, sum_empty, add_zero] at hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr hx, Fintype.mem_piFinset.mpr ?_⟩,
      fun S _ => mem_Icc.mpr (h S)⟩
    intro i
    have hi := h {i}
    simp only [pt, sum_singleton] at hi
    exact mem_Icc.mpr (by omega)

theorem cubes_nonempty (s : ℕ) {X : ℕ} (hX : 1 ≤ X) : (cubes s X).Nonempty := by
  refine ⟨(1, fun _ => 0), cubes_iff.mpr ?_⟩
  intro S
  simp only [pt, sum_const_zero, add_zero]
  omega

theorem cube_pos {s X : ℕ} {x : Cube s} (hx : x ∈ cubes s X) (S : Finset (Fin s)) :
    0 < (pt x S).toNat := by
  have := (cubes_iff.mp hx S).1
  omega

theorem cube_le {s X : ℕ} {x : Cube s} (hx : x ∈ cubes s X) (S : Finset (Fin s)) :
    (pt x S).toNat ≤ X := by
  have := (cubes_iff.mp hx S).2
  omega

theorem U_congr {s X : ℕ} {f g : ℕ → ℂ} (h : ∀ n, 0 < n → n ≤ X → f n = g n) :
    U s X f = U s X g := by
  have ht : total s X f = total s X g := by
    refine sum_congr rfl fun x hx => prod_congr rfl fun S _ => ?_
    unfold weight
    rw [h _ (cube_pos hx S) (cube_le hx S)]
  rw [U, U, ht]

theorem U_ext (s X : ℕ) (f : ℕ → ℂ) : U s X (extZero f) = U s X f :=
  U_congr fun _ hn _ => ext_pos hn _

theorem U_nonneg (s X : ℕ) (f : ℕ → ℂ) : 0 ≤ U s X f :=
  Real.rpow_nonneg (by positivity) _

theorem weight_le {s X : ℕ} {f : ℕ → ℂ} (hf : B f) {x : Cube s} (hx : x ∈ cubes s X)
    (S : Finset (Fin s)) : ‖weight f x S‖ ≤ 1 := by
  have h := hf.1 _ (cube_pos hx S)
  unfold weight
  split
  · exact h
  · rwa [norm_star]

theorem total_le {s X : ℕ} {f : ℕ → ℂ} (hf : B f) :
    ‖total s X f‖ ≤ ((cubes s X).card : ℝ) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x ∈ cubes s X, (1:ℝ) := by
      refine sum_le_sum fun x hx => ?_
      rw [norm_prod]
      exact prod_le_one₀ (fun S _ => norm_nonneg _) (fun S _ => weight_le hf hx S)
    _ = _ := by simp

theorem U_le_one {s X : ℕ} {f : ℕ → ℂ} (hX : 1 ≤ X) (hf : B f) :
    U s X f ≤ 1 := by
  have hcard : (0:ℝ) < (cubes s X).card := by
    exact_mod_cast card_pos.mpr (cubes_nonempty s hX)
  apply Real.rpow_le_one (by positivity) _ (by positivity)
  exact (div_le_one hcard).mpr (total_le hf)

def primesTo (N : ℕ) := (Icc 2 N).filter Nat.Prime

def penalty (f : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) : ℝ :=
  (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)

def costs (X T : ℝ) (f : ℕ → ℂ) : Set ℝ :=
  {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ primesTo ⌊X/2⌋₊, penalty f χ t p}

def m (X T : ℝ) (f : ℕ → ℂ) : ℝ := sInf (costs X T f)

def m₀ (X : ℕ) (f : ℕ → ℂ) : ℝ := m X (Real.log X) f

theorem log_one {X : ℝ} (hX : 16 ≤ X) : 1 ≤ Real.log X := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem loglog_nonneg {X : ℝ} (hX : 16 ≤ X) : 0 ≤ Real.log (Real.log X) :=
  Real.log_nonneg (log_one hX)

theorem mod_one {X : ℝ} (hX : 16 ≤ X) :
    (1:ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) :=
  Real.one_le_rpow (log_one (by nlinarith)) (by norm_num)

theorem costs_nonempty {X T : ℝ} (hX : 16 ≤ X) (hT : 0 ≤ T) (f : ℕ → ℂ) :
    (costs X T f).Nonempty :=
  ⟨_, 1, le_rfl, by simpa using mod_one hX, 1, 0, by simpa using hT, rfl⟩

theorem penalty_range {f : ℕ → ℂ} (hf : B f) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {p : ℕ} (hp : 0 < p) :
    0 ≤ penalty f χ t p ∧ penalty f χ t p ≤ 2 * (1 / (p : ℝ)) := by
  have ex : ‖Complex.exp (-Complex.I * t * Real.log p)‖ = 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  have ha : |(f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, ex, mul_one, norm_mul, norm_star]
    simpa using mul_le_mul (hf.1 p hp) (χ.norm_le_one p) (norm_nonneg _) zero_le_one
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  unfold penalty
  rw [← mul_div_assoc, mul_one]
  exact ⟨div_nonneg (by linarith) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

theorem costs_lower {f : ℕ → ℂ} (hf : B f) {X T r : ℝ} (hr : r ∈ costs X T f) :
    0 ≤ r := by
  obtain ⟨q,_,_,χ,t,_,rfl⟩ := hr
  exact sum_nonneg fun p hp => (penalty_range hf χ t (mem_filter.mp hp).2.pos).1

theorem m_nonneg {f : ℕ → ℂ} (hf : B f) {X T : ℝ} (hX : 16 ≤ X) (hT : 0 ≤ T) :
    0 ≤ m X T f :=
  le_csInf (costs_nonempty hX hT f) (fun _ hr => costs_lower hf hr)

theorem m₀_nonneg {f : ℕ → ℂ} {X : ℕ} (hX : 16 ≤ X) (hf : B f) :
    0 ≤ m₀ X f := by
  have hx : (16 : ℝ) ≤ X := by exact_mod_cast hX
  exact m_nonneg hf hx (Real.log_nonneg (by linarith))

theorem m_le {f : ℕ → ℂ} (hf : B f) {X T : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hQ : (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ)) (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : |t| ≤ T) :
    m X T f ≤ ∑ p ∈ primesTo ⌊X/2⌋₊, penalty f χ t p :=
  csInf_le ⟨0,fun _ hr => costs_lower hf hr⟩ ⟨q,hq,hQ,χ,t,ht,rfl⟩

theorem m_ext (X T : ℝ) (f : ℕ → ℂ) : m X T (extZero f) = m X T f := by
  have h : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ),
      ∑ p ∈ primesTo ⌊X/2⌋₊, penalty (extZero f) χ t p =
      ∑ p ∈ primesTo ⌊X/2⌋₊, penalty f χ t p := by
    intro q χ t
    refine sum_congr rfl fun p hp => ?_
    unfold penalty
    rw [ext_pos (mem_filter.mp hp).2.pos]
  unfold m costs
  simp only [h]

theorem m_trivial {f : ℕ → ℂ} (hf : B f) {X T : ℝ} (hX : 16 ≤ X) (hT : 0 ≤ T) :
    m X T f ≤ 2 * ∑ p ∈ primesTo ⌊X/2⌋₊, 1 / (p : ℝ) := by
  apply (m_le hf (q := 1) le_rfl (by simpa using mod_one hX) 1
    (t := 0) (by simpa using hT)).trans
  rw [mul_sum]
  exact sum_le_sum fun _ hp => (penalty_range hf _ _ (mem_filter.mp hp).2.pos).2

theorem m_short_le {X : ℕ} {f : ℕ → ℂ} (hX : 16 ≤ X) (hf : B f)
    {Y : ℝ} (hY : 1 ≤ Y) (hy : Y ≤ Real.log X ^ (1/125 : ℝ) / 4)
    {q : ℕ} (hq : 0 < q) (hqY : (q:ℝ) ≤ 2*Y) (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : |t| ≤ Y^10) :
    m₀ X f ≤ ∑ p ∈ primesTo X, penalty (extZero f) χ t p := by
  have hx : (16:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := by linarith
  have hlog := log_one hx
  have hy' : 4*Y ≤ Real.log X ^ (1/125 : ℝ) := by linarith
  have hq' : (q : ℝ) ≤ Real.log (2*(X:ℝ)^2) ^ (1/125 : ℝ) :=
    (show (q:ℝ) ≤ Real.log X ^ (1/125:ℝ) by linarith).trans
      (Real.rpow_le_rpow (by linarith) (Real.log_le_log hx0 (by nlinarith)) (by norm_num))
  have ht' : |t| ≤ Real.log X := by
    have hh := pow_le_pow_left₀ (show 0 ≤ Y by linarith)
      (show Y ≤ Real.log X ^ (1/125:ℝ) by linarith) 125
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log X)] at hh
    norm_num at hh
    exact ht.trans ((pow_le_pow_right₀ hY (by decide : 10 ≤ 125)).trans hh)
  have hsub : primesTo ⌊(X:ℝ)/2⌋₊ ⊆ primesTo X := by
    apply filter_subset_filter
    apply Icc_subset_Icc le_rfl
    exact (Nat.floor_mono (by linarith : (X:ℝ)/2 ≤ X)).trans_eq (Nat.floor_natCast X)
  apply (m_le hf hq hq' χ ht').trans
  calc
    _ ≤ ∑ p ∈ primesTo X, penalty f χ t p :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ hp _ => (penalty_range hf χ t (mem_filter.mp hp).2.pos).1
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      unfold penalty
      rw [ext_pos (mem_filter.mp hp).2.pos]

end OGPWindow
