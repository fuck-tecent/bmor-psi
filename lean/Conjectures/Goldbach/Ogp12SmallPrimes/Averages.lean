import Conjectures.Goldbach.Ogp12SmallPrimes.Windows

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter
open scoped Classical
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (unitModuli smallCut beta beta_bounds log_large)
noncomputable section

def turn (w : Point) : Point := (-w.2, w.1)

def shift (q : ℕ) (w : Point) (k : ℤ) (z : Point) := z + (k * (q : ℤ)) • turn w

def lineOp (q : ℕ) (w : Point) (p : ℤ → ℂ) (f : Point → ℂ) (z : Point) :=
  ∑' k, p k * f (shift q w k z)

open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (radForm discQ mem_discQ IsReduced
  radForm_int quadForm vec2)

private lemma unit_reduced : IsReduced 1 1 1 := by
  constructor <;> simp

def rad (z : Point) := radForm 1 z

def disc (Y : ℝ) := discQ 1 Y

lemma mem_disc {Y : ℝ} {z : Point} : z ∈ disc Y ↔ rad z ≤ ⌊Y⌋₊ := mem_discQ unit_reduced

lemma rad_int (z : Point) : (rad z : ℤ) = z.1 ^ 2 + z.2 ^ 2 := by
  rw [rad, radForm_int unit_reduced]
  simp [quadForm, vec2, dotProduct, Fin.sum_univ_two, sq]

def Form.dual (F : Form) (w : Point) : Point :=
  (F.first * w.1 + F.cross * w.2, F.cross * w.1 + F.last * w.2)

def Fits (b : ℕ) (X : ℝ) (d q : ℕ) (p : ℤ → ℂ) : Prop :=
  (Function.support p).Finite ∧ (∑' k, p k) = 1 ∧
    ∀ k, p k ≠ 0 → b * ((k : ℝ) * q * d) ^ 2 ≤ X

def averaged (b : ℕ) (F : Form) (X : ℝ) (w : Point) (q c : ℕ) (p : ℤ → ℂ) :=
  lineOp q (F.dual w) p (masked b F X (F.size w) q c)

def energy (b : ℕ) (F : Form) (X : ℝ) (w : Point) (q c : ℕ) (p : ℤ → ℂ) :=
  ∑' z, ‖averaged b F X w q c p z‖ ^ 2

variable {b d q c T : ℕ} {X θ E : ℝ} {F : Form} {w z : Point} {p : ℤ → ℂ}

lemma rad_bound (hb : 1 ≤ b) (hf : F.Reduced b) (z : Point) : rad z ≤ 4 * F.size z := by
  obtain ⟨h₁, h₂⟩ := hf.coords hb z
  have hh : (rad z : ℤ) ≤ 4 * F.size z := by rw [rad_int]; linarith
  exact_mod_cast hh

lemma masked_disc (hb : 1 ≤ b) (hf : F.Reduced b) (hx : 0 ≤ X) (hd : 1 ≤ d) (q c : ℕ) :
    Function.support (masked b F X d q c) ⊆ disc (4 * X) := by
  intro z hz
  have hn := (masked_ne hz).2.1.2.2.2
  apply mem_disc.mpr
  refine (rad_bound hb hf z).trans (Nat.le_floor ?_)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _ hd).trans hn)).trans (Nat.floor_le hx)

lemma slide_bound (hx : 0 ≤ X) (hf : F.Reduced b) (hp : Fits b X (F.size w) q p)
    {k : ℤ} (hk : p k ≠ 0) (hz : masked b F X (F.size w) q c (F.slide w q k z) ≠ 0) :
    (F.size z : ℝ) * F.size w ≤ 4 * X ∧ F.size z * F.size w % q = c % q := by
  obtain ⟨hm, ⟨_, _, _, hn⟩, _⟩ := masked_ne hz
  have hn' : (F.size (F.slide w q k z) : ℝ) * F.size w ≤ X := by
    rw [← Nat.cast_mul]; exact (Nat.cast_le.mpr hn).trans (Nat.floor_le hx)
  have hs : (F.size z : ℝ) ≤ 2 * F.size (F.slide w q k z) + 2 * ((k : ℝ) * q) ^ 2 * b * F.size w := by
    exact_mod_cast hf.slide_ineq w q k z
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (F.size w)),
    hn', hp.2.2 k hk], ((hf.slide_mod w q k z).symm.mul_right (F.size w)).trans hm⟩

lemma averaged_disc (hb : 1 ≤ b) (hf : F.Reduced b) (hx : 0 ≤ X) (hd : 1 ≤ F.size w)
    (hp : Fits b X (F.size w) q p) : Function.support (averaged b F X w q c p) ⊆ disc (16 * X) := by
  intro z hz
  have hex : ∃ k, p k * masked b F X (F.size w) q c (F.slide w q k z) ≠ 0 := by
    by_contra! h
    change (∑' k, p k * masked b F X (F.size w) q c (F.slide w q k z)) ≠ 0 at hz
    exact hz (by simp [h])
  obtain ⟨k, hk⟩ := hex
  obtain ⟨hp', hm⟩ := mul_ne_zero_iff.mp hk
  have hn := (slide_bound hx hf hp hp' hm).1
  have hh : (F.size z : ℝ) ≤ 4 * X := (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hd)).trans hn
  apply mem_disc.mpr
  refine (rad_bound hb hf z).trans (Nat.le_floor ?_)
  push_cast; linarith

lemma shifted_window (hb : 1 ≤ b) (hf : F.Reduced b) (hx : 0 ≤ X) (hd : 1 ≤ F.size w)
    (hp : Fits b X (F.size w) q p) {k : ℤ} (hk : p k ≠ 0)
    (hz : tested b F X w q c (F.slide w q k z) ≠ 0) : z ∈ window F X w q c := by
  obtain ⟨hu, hm⟩ := tested_ne hz
  obtain ⟨hn, hmod⟩ := slide_bound hx hf hp hk hm
  have hd' : (0 : ℝ) < F.size w := Nat.cast_pos.mpr hd
  have hbound {m : ℤ} (h : m ^ 2 ≤ 2 * (F.size z : ℤ)) : m ∈ spanBox (extent X (F.size w)) := by
    apply (mem_spanBox (Real.sqrt_nonneg _)).mpr
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hd').mpr ?_)
    have h' : (m.natAbs : ℝ) ^ 2 ≤ 2 * F.size z := by
      rw [← Int.natAbs_sq] at h
      exact_mod_cast h
    nlinarith only [hn, mul_le_mul_of_nonneg_right h' hd'.le]
  simp only [project, Form.slide_pair] at hu
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hbound (hf.coords hb z).1, hbound (hf.coords hb z).2⟩, hu, hmod⟩

theorem average_window (hb : 1 ≤ b) (hx : 1 ≤ X) (hbx : (b : ℝ) ≤ X ^ (3 / 8 : ℝ))
    (hf : F.Reduced b) (hw : usable b X θ (F.size w)) (hp : Fits b X (F.size w) q p) (c : ℕ) :
    (latticeRow b F w X θ q c : ℂ) = (beta (smallCut X θ) (F.size w) : ℂ) *
      ∑ z ∈ window F X w q c, averaged b F X w q c p z := by
  rw [row_as_test hb hbx hf hw]
  congr 1
  let S := window F X w q c
  let K := hp.1.toFinset
  have hk₀ : ∀ k ∉ K, p k = 0 := fun k hk => not_ne_iff.mp fun h => hk (hp.1.mem_toFinset.mpr h)
  have hsum : ∑ k ∈ K, p k = 1 := (tsum_eq_sum hk₀).symm.trans hp.2.1
  have he (k : ℤ) (hk : k ∈ K) : (∑' z, tested b F X w q c z) =
      ∑ z ∈ S, masked b F X (F.size w) q c (F.slide w q k z) := by
    rw [← (F.slide w q k).tsum_eq (tested b F X w q c), tsum_eq_sum (s := S) (by
      intro z hz
      exact of_not_not fun h => hz (shifted_window hb hf (zero_le_one.trans hx)
        ((Nat.zero_le _).trans_lt hw.2.2.1) hp (hp.1.mem_toFinset.mp hk) h))]
    refine sum_congr rfl fun z hz => ?_
    have ha := (mem_filter.mp hz).2.1
    simp only [tested, project, Form.slide_pair, show axisTest X (F.pair z w).toNat from ha, ite_true]
  calc
    _ = ∑ k ∈ K, p k * (∑' z, tested b F X w q c z) := by rw [← sum_mul, hsum, one_mul]
    _ = ∑ k ∈ K, ∑ z ∈ S, p k * masked b F X (F.size w) q c (F.slide w q k z) := by
      exact sum_congr rfl fun k hk => by rw [he k hk, mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => Eq.symm ?_
      change (∑' k, p k * masked b F X (F.size w) q c (F.slide w q k z)) = _
      exact tsum_eq_sum fun k hk => by rw [hk₀ k hk, zero_mul]

lemma window_energy (hb : 1 ≤ b) (hx : 1 ≤ X) (hf : F.Reduced b) (hd : 1 ≤ F.size w)
    (hp : Fits b X (F.size w) q p) (c : ℕ) :
    ∑ z ∈ window F X w q c, ‖averaged b F X w q c p z‖ ^ 2 ≤ energy b F X w q c p := by
  have hs : Summable fun z => ‖averaged b F X w q c p z‖ ^ 2 := by
    apply summable_of_ne_finset_zero (s := disc (16 * X))
    intro z hz
    have he : averaged b F X w q c p z = 0 := not_ne_iff.mp fun h =>
      hz (averaged_disc hb hf (zero_le_one.trans hx) hd hp h)
    simp [he]
  exact hs.sum_le_tsum _ fun _ _ => sq_nonneg _

theorem class_cauchy (hb : 1 ≤ b) (hx : 1 ≤ X) (hl : 1 ≤ Real.log X)
    (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (hbx : (b : ℝ) ≤ X ^ (3 / 8 : ℝ))
    (hf : F.Reduced b) (hw : usable b X θ (F.size w)) (ht : shell F T w) (c : ℕ → ℕ)
    (P : ℕ → ℤ → ℂ) (hp : ∀ q ∈ unitModuli X θ c, Fits b X (F.size w) q (P q)) :
    (T : ℝ) * classCost b X θ c F w ≤ 1024 * X * Real.log X ^ 4 *
      ∑ q ∈ unitModuli X θ c, energy b F X w q (c q) (P q) := by
  let Q := unitModuli X θ c
  let S := Q.sigma fun q => window F X w q (c q)
  let f := fun i : Σ _ : ℕ, Point => ‖averaged b F X w i.1 (c i.1) (P i.1) i.2‖
  have hx' : 0 < X := by linarith
  have hl' : 0 ≤ Real.log X := by linarith
  have hd : 1 ≤ F.size w := (Nat.zero_le _).trans_lt hw.2.2.1
  have hd' : (0 : ℝ) < F.size w := Nat.cast_pos.mpr hd
  have ht' : (T : ℝ) ≤ F.size w := by
    have hh := ht.1
    rw [← hf.cast_size] at hh
    exact_mod_cast hh
  have hcard : (T : ℝ) * S.card ≤ 1024 * X * Real.log X ^ 2 := by
    rw [show S = Q.sigma (fun q => window F X w q (c q)) from rfl, card_sigma, Nat.cast_sum]
    refine (mul_le_mul ht' (windows_total hx hl hθ hθ' hf hw c) (by positivity) hd'.le).trans_eq ?_
    field_simp
  have hβ : ‖(beta (smallCut X θ) (F.size w) : ℂ)‖ ≤ Real.log X := by
    obtain ⟨h₁, h₂⟩ := beta_bounds (smallCut X θ) (F.size w)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₁]
    apply h₂.trans
    refine Real.log_le_log hd' (hw.2.2.2.le.trans ?_)
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (3 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
  have hrow : classCost b X θ c F w ≤ (Real.log X * ∑ i ∈ S, f i) ^ 2 := by
    refine pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) ?_ 2
    unfold S
    rw [sum_sigma, mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, average_window hb hx hbx hf hw (hp q hq), norm_mul]
    exact mul_le_mul hβ (norm_sum_le _ _) (norm_nonneg _) hl'
  have he : ∑ i ∈ S, f i ^ 2 ≤ ∑ q ∈ Q, energy b F X w q (c q) (P q) := by
    unfold S; rw [sum_sigma]
    exact sum_le_sum fun q hq => window_energy hb hx hf hd (hp q hq) (c q)
  refine (mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg _)).trans ?_
  rw [mul_pow]
  calc
    _ ≤ T * (Real.log X ^ 2 * ((S.card : ℝ) * ∑ i ∈ S, f i ^ 2)) := by
      gcongr; exact sq_sum_le_card_mul_sum_sq
    _ = T * (S.card : ℝ) * Real.log X ^ 2 * (∑ i ∈ S, f i ^ 2) := by ring
    _ ≤ 1024 * X * Real.log X ^ 2 * Real.log X ^ 2 *
        ∑ q ∈ Q, energy b F X w q (c q) (P q) := by gcongr
    _ = _ := by unfold Q; ring

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
