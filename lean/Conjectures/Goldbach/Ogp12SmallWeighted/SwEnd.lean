import Mathlib
import Conjectures.Goldbach.Ogp12DiagonalWeighted.Progressions
import Conjectures.Goldbach.Ogp12DiagonalWeighted.LocalDensity
import Conjectures.Goldbach.Ogp12DiagonalWeighted.Weights

/- The private mesh and mass estimates below are taken from
   Conjectures.Goldbach.Ogp12DiagonalWeighted (DiagonalWeightedBridge).
   The remaining estimates choose their logarithmic budgets uniformly
   over the second coefficient of the form. -/

namespace Ogp12WeightedUniform
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open Finset Filter
noncomputable section

def UniformEndpoint (θ : ℝ) : Prop :=
  ∀ E j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
    ∀ c : ℕ → ℕ, ∑ q ∈ moduli X θ, err 1 b X q (c q) ≤ X / Real.log X ^ j

def UniformPsi : Prop :=
  ∀ E : ℕ, ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
    psi 1 b 1 ≤ Real.log X ^ k

def UniformVarying (θ : ℝ) : Prop :=
  ∀ E j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
    ∀ (c : ℕ → ℕ) (y : ℕ → ℝ), (∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) →
      ∑ q ∈ moduli X θ, err 1 b (y q) q (c q) ≤ X / Real.log X ^ j

def UniformWeighted (θ J C : ℝ) : Prop :=
  ∀ E : ℝ, 0 ≤ E → ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
    ∀ (c : ℕ → ℕ) (y : ℕ → ℝ), (∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) →
      ∑ q ∈ moduli X θ, tau q ^ C * err 1 b (y q) q (c q) ≤
        K * X / Real.log X ^ J / Real.sqrt b

private lemma mainTerm_eq_mul (a b : ℕ) (y : ℝ) (q c : ℕ) :
    mainTerm a b y q c = density a b q c * (Real.pi / (2 * Real.sqrt ((a : ℝ) * b))) * y := by
  unfold mainTerm area
  ring

private lemma mass_mono (a b q c : ℕ) : Monotone (fun y => mass a b y q c) := by
  intro x y hxy
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => weight_nonneg a b z)
  intro z hz
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hfli : (⌊x⌋₊ : ℤ) ≤ (⌊y⌋₊ : ℤ) := Int.ofNat_le.mpr hfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_pairs.mp hz
  exact mem_pairs.mpr ⟨h1, h2.trans hfl, (neg_le_neg hfli).trans h3, h4.trans hfli,
    h5.trans hfl, h6⟩

private lemma mass_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} {q : ℕ}
    (hX : 1 ≤ X) (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X) (c : ℕ) :
    mass a b X q c ≤ 32 * (Real.log X) ^ 2 * X / q := by
  let T := (Icc 1 ⌊X⌋₊).filter fun n => n % q = c % q
  have ht : T.card ≤ ⌊X⌋₊ / q + 1 := by
    rw [← card_range (⌊X⌋₊ / q + 1)]
    refine card_le_card_of_injOn (fun n => n / q) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
    · intro n hn m hm he
      have hr := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
      change n / q = m / q at he
      have h := Nat.div_add_mod n q
      rw [he, hr, Nat.div_add_mod] at h
      exact h.symm
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have ht' : (T.card : ℝ) ≤ X / q + X / q := by
    refine (Nat.cast_le.mpr ht).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (Nat.floor_le (by linarith)) hq'.le)) ((one_le_div hq').mpr hqX)
  have hnorm : ∀ z ∈ pairs a b X q c, normSq a b z ∈ T :=
    fun _ hz => mem_filter.mpr ⟨normSq_mem ha hz, (mem_pairs.mp hz).2.2.2.2.2⟩
  refine (mass_on_norms ha hb hX (filter_subset _ _) hnorm).trans ?_
  refine (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 16 * Real.log X ^ 2)).trans_eq ?_
  ring

private lemma main_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hX : 0 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    0 ≤ mainTerm a b X q c := by
  rw [mainTerm_eq_mul]
  have := density_nonneg ha hb hab hq c
  positivity

private lemma main_mono {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {q : ℕ} (hq : 1 ≤ q) (c : ℕ) : Monotone (fun y => mainTerm a b y q c) := by
  intro x y h
  simp only [mainTerm_eq_mul]
  exact mul_le_mul_of_nonneg_left h
    (mul_nonneg (density_nonneg ha hb hab hq c) (by positivity))

private def totalMass (a b : ℕ) (X : ℝ) (q c : ℕ) : ℝ :=
  mass a b X q c + mainTerm a b X q c

private lemma err_le_total {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X y : ℝ} {q : ℕ} (hq : 1 ≤ q) (c : ℕ) (hy : 0 ≤ y) (hyX : y ≤ X) :
    err a b y q c ≤ totalMass a b X q c := by
  rw [err, totalMass]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mass_nonneg _ _ _ _ _), abs_of_nonneg (main_nonneg ha hb hab hy hq c)]
  exact add_le_add (mass_mono a b q c hyX) (main_mono ha hb hab hq c hyX)

private def majorantConst (a b : ℕ) : ℝ :=
  32 + psi a b 1 * (Real.pi / (2 * Real.sqrt ((a : ℝ) * b)))

private lemma majorantConst_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    0 < majorantConst a b := by
  have := (psi_one ha hb hab).1
  unfold majorantConst
  positivity

private lemma total_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X) {q : ℕ}
    (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X) (c : ℕ) :
    totalMass a b X q c ≤ majorantConst a b * Real.log X ^ 2 * X * (tau q ^ 4 / q) := by
  have ht := one_le_tau hq
  have hψ := (psi_one ha hb hab).1
  have hx : 0 < X := by linarith
  have ht' : 0 < tau q := by linarith
  have hπ := Real.pi_pos
  have hl' : 0 < Real.log X := by linarith
  have hrad : 0 < Real.pi / (2 * Real.sqrt ((a : ℝ) * b)) := by positivity
  rw [totalMass, mainTerm_eq_mul, majorantConst, add_mul, add_mul, add_mul]
  refine add_le_add ((mass_le ha hb hX hq hqX c).trans ?_) ?_
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))
      (by positivity)
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (density_le ha hb hab hq c)
      hrad.le) hx.le).trans ?_
    calc
      _ = psi a b 1 * (Real.pi / (2 * Real.sqrt ((a : ℝ) * b))) * 1 * X * (tau q ^ 4 / q) := by
        ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ hL

private lemma weighted_total {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X)
    (C : ℝ) (k : ℕ) (hk : C + 4 ≤ k) (N : ℕ) (hN : 1 ≤ N) (hNX : (N : ℝ) ≤ X)
    (c : ℕ → ℕ) :
    ∑ q ∈ Icc 1 N, tau q ^ C * totalMass a b X q (c q) ≤
      majorantConst a b * Real.log X ^ 2 * X * (1 + Real.log X) ^ (2 ^ k : ℕ) := by
  have hx : 0 < X := by linarith
  have hc := majorantConst_pos ha hb hab
  have hl : 0 < Real.log X := by linarith
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  calc
    _ ≤ majorantConst a b * Real.log X ^ 2 * X * ∑ q ∈ Icc 1 N, tau q ^ k / q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq, hqN⟩ := mem_Icc.mp hq
      have ht := one_le_tau hq
      have ht' : 0 < tau q := by linarith
      refine (mul_le_mul_of_nonneg_left
        (total_le ha hb hab hX hL hq ((Nat.cast_le.mpr hqN).trans hNX) (c q))
        (by positivity : 0 ≤ tau q ^ C)).trans ?_
      rw [mul_left_comm, ← mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [Real.rpow_add ht', Real.rpow_natCast, Real.rpow_ofNat] using
        Real.rpow_le_rpow_of_exponent_le ht hk
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (harmonic_majorant hN k).trans (pow_le_pow_left₀
        (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN)))
        (by linarith [Real.log_le_log hn hNX]) _)

private lemma modulus_range {X θ : ℝ} (hX : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    1 ≤ ⌊X ^ θ⌋₊ ∧ (⌊X ^ θ⌋₊ : ℝ) ≤ X := by
  have h := Real.one_le_rpow hX hθ
  exact ⟨Nat.le_floor (by simpa using h), (Nat.floor_le (zero_le_one.trans h)).trans
    ((Real.rpow_le_rpow_of_exponent_le hX hθ').trans_eq (Real.rpow_one X))⟩

private lemma zero_err {a b : ℕ} (ha : 0 < a) (q c : ℕ) : err a b 0 q c = 0 := by
  have h : pairs a b 0 q c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    simpa using normSq_mem ha hz
  simp [err, mass, h, mainTerm_eq_mul]

private def meshNode (X : ℝ) (N i : ℕ) : ℝ := (i : ℝ) * X / N

private lemma node_range {X : ℝ} (hx : 0 < X) {N : ℕ} (hn : 1 ≤ N)
    {i : ℕ} (hi : i ∈ range (N + 1)) :
    meshNode X N i = 0 ∨ X / N ≤ meshNode X N i ∧ meshNode X N i ≤ X := by
  rcases i.eq_zero_or_pos with rfl | hi'
  · left; simp [meshNode]
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  right
  constructor
  · exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hx.le (Nat.one_le_cast.mpr hi')) hn'.le
  · rw [meshNode, div_le_iff₀ hn', mul_comm X]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) hx.le

private lemma node_cover {X y : ℝ} (hx : 0 < X) (hy : 0 ≤ y) (hyX : y ≤ X)
    {N : ℕ} (hn : 1 ≤ N) :
    ∃ i ∈ range (N + 1), ∃ j ∈ range (N + 1),
      meshNode X N i ≤ y ∧ y ≤ meshNode X N j ∧ meshNode X N j - meshNode X N i ≤ X / N := by
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  let r := y * N / X
  have hr : 0 ≤ r := by unfold r; positivity
  have hrN : r ≤ N := (div_le_iff₀ hx).mpr (by rw [mul_comm (N : ℝ)]; gcongr)
  have hl := Nat.floor_le hr
  have hu := Nat.le_ceil r
  refine ⟨⌊r⌋₊, mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (hl.trans hrN))),
    ⌈r⌉₊, mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le.mpr hrN)), ?_, ?_, ?_⟩
  · rw [meshNode, div_le_iff₀ hn']
    exact (le_div_iff₀ hx).mp hl
  · rw [meshNode, le_div_iff₀ hn']
    exact (div_le_iff₀ hx).mp hu
  · rw [meshNode, meshNode, ← sub_div, ← sub_mul]
    apply div_le_div_of_nonneg_right _ hn'.le
    apply mul_le_of_le_one_left hx.le
    have hh : ⌈r⌉₊ ≤ ⌊r⌋₊ + 1 := Nat.ceil_le.mpr (by
      push_cast; exact (Nat.lt_floor_add_one r).le)
    have hr' := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast at hr'
    linarith

private lemma mesh_single {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X y : ℝ} (hx : 0 < X) (hy : 0 ≤ y) (hyX : y ≤ X) {N q : ℕ}
    (hn : 1 ≤ N) (hq : 1 ≤ q) (c : ℕ) : err a b y q c ≤
    2 * (∑ i ∈ range (N + 1), err a b (meshNode X N i) q c) + totalMass a b X q c / N := by
  obtain ⟨i, hi, j, hj, hl, hu, hd⟩ := node_cover hx hy hyX hn
  have h (k : ℕ) (hk : k ∈ range (N + 1)) :
      err a b (meshNode X N k) q c ≤ ∑ i ∈ range (N + 1), err a b (meshNode X N i) q c :=
    single_le_sum (f := fun r => err a b (meshNode X N r) q c) (fun _ _ => abs_nonneg _) hk
  have hdiff : mainTerm a b (meshNode X N j) q c - mainTerm a b (meshNode X N i) q c ≤
      totalMass a b X q c / N := by
    simp only [totalMass, mainTerm_eq_mul, ← mul_sub]
    refine (mul_le_mul_of_nonneg_left hd (mul_nonneg (density_nonneg ha hb hab hq c)
      (by positivity : 0 ≤ Real.pi / (2 * Real.sqrt ((a : ℝ) * b))))).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (mass_nonneg _ _ _ _ _)) (by positivity)
  have hsum : 0 ≤ ∑ i ∈ range (N + 1), err a b (meshNode X N i) q c :=
    sum_nonneg fun _ _ => abs_nonneg _
  have hlow := (abs_le.mp (h i hi)).1
  have hhigh := (abs_le.mp (h j hj)).2
  rw [err, abs_le]
  constructor
  · linarith only [hlow, hdiff, hsum, mass_mono a b q c hl, main_mono ha hb hab hq c hu]
  · linarith only [hhigh, hdiff, hsum, mass_mono a b q c hu, main_mono ha hb hab hq c hl]

private lemma mesh_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X θ : ℝ} (hx : 0 < X) {N : ℕ} (hn : 1 ≤ N)
    (c : ℕ → ℕ) (y : ℕ → ℝ) (hy : ∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) :
    ∑ q ∈ moduli X θ, err a b (y q) q (c q) ≤
      2 * (∑ i ∈ range (N + 1), ∑ q ∈ moduli X θ, err a b (meshNode X N i) q (c q)) +
      (∑ q ∈ moduli X θ, totalMass a b X q (c q)) / N := by
  rw [sum_comm (s := range (N + 1)), mul_sum, sum_div, ← sum_add_distrib]
  exact sum_le_sum fun q hq =>
    mesh_single ha hb hab hx (hy q hq).1 (hy q hq).2 hn (mem_Icc.mp hq).1 (c q)

private lemma mesh_algebra {X L N : ℝ} (hx : 0 < X) (hl : 7 ≤ L) (k j m : ℕ)
    (hm : m = k + j + 1) (hn : L ^ m ≤ N) (hn' : N + 1 ≤ 3 * L ^ m) :
    2 * ((N + 1) * (X / L ^ (m + j + 1))) + X * L ^ k / N ≤ X / L ^ j := by
  have hl' : 0 < L := by linarith
  calc
    _ ≤ 2 * ((3 * L ^ m) * (X / L ^ (m + j + 1))) + X * L ^ k / L ^ m := by gcongr
    _ = 7 * X / L ^ (j + 1) := by
      rw [Nat.add_assoc m, pow_add L m, hm, Nat.add_assoc k, pow_add L k]
      field_simp
      ring
    _ ≤ _ := by rw [pow_succ]; field_simp; linarith

private lemma split_weight {w e b T : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e) (hb : e ≤ b) (ht : 0 < T) :
    w * e ≤ T * e + w ^ 2 * b / T := by
  have hb' := he.trans hb
  rcases le_total w T with h | h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h he) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ ht).mpr ?_)
    rw [mul_right_comm, sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h hw) hb he (by positivity)

-- Uniform moments absorb the local density into a fixed extra power of the logarithm.
lemma uniform_moments (hp : UniformPsi) (E : ℕ) (C : ℝ) :
    ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
      ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ X →
      ∀ c : ℕ → ℕ, ∑ q ∈ Icc 1 N, tau q ^ C * totalMass 1 b X q (c q) ≤ X * Real.log X ^ k := by
  obtain ⟨r, hr⟩ := hp E
  let d := ⌈C + 4⌉₊
  let m := 2 ^ d
  refine ⟨1 + r + 2 + m, ?_⟩
  filter_upwards [eventually_ge_atTop 1, log_large 1, log_large (34 * 2 ^ m), hr]
    with X hx hl hlarge hψ
  intro b hb hbX N hN hNX c
  have hx' : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  have hc := majorantConst_pos (by decide : 0 < 1) hb (Nat.coprime_one_left b)
  have hrad : Real.pi / (2 * Real.sqrt (((1 : ℕ) : ℝ) * b)) ≤ 2 := by
    rw [Nat.cast_one, one_mul, div_le_iff₀ (by positivity)]
    have hs : 1 ≤ Real.sqrt (b : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hb)
    linarith [Real.pi_lt_four]
  have hm : majorantConst 1 b ≤ 34 * Real.log X ^ r := by
    unfold majorantConst
    have hu := mul_le_mul (hψ b hb hbX) hrad (by positivity) (pow_pos hl' r).le
    linarith only [hu, one_le_pow₀ hl (n := r)]
  have ht : majorantConst 1 b * 2 ^ m ≤ Real.log X * Real.log X ^ r := by
    calc
      _ ≤ 34 * Real.log X ^ r * 2 ^ m := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = 34 * 2 ^ m * Real.log X ^ r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlarge (by positivity)
  refine (weighted_total (by decide : 0 < 1) hb (Nat.coprime_one_left b)
    hx hl C d (Nat.le_ceil _) N hN hNX c).trans ?_
  calc
    _ ≤ majorantConst 1 b * Real.log X ^ 2 * X * (2 * Real.log X) ^ m := by gcongr; linarith
    _ = X * (majorantConst 1 b * 2 ^ m) * Real.log X ^ 2 * Real.log X ^ m := by rw [mul_pow]; ring
    _ ≤ X * (Real.log X * Real.log X ^ r) * Real.log X ^ 2 * Real.log X ^ m := by gcongr
    _ = _ := by rw [pow_add, pow_add, pow_add, pow_one]; ring

lemma uniform_total_moment (hp : UniformPsi) (E : ℕ) :
    ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
      ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ X →
      ∀ c : ℕ → ℕ, ∑ q ∈ Icc 1 N, totalMass 1 b X q (c q) ≤ X * Real.log X ^ k := by
  simpa only [Real.rpow_zero, one_mul] using uniform_moments hp E 0

/-- At a positive mesh node we use the endpoint with both exponents increased by one. -/
theorem uniform_endpoint_transfer {θ η ξ : ℝ} (hη : 0 < η) (hξ : 0 ≤ ξ) (hθ : θ ≤ η * ξ)
    (h : UniformEndpoint ξ) (E j : ℕ) : ∀ᶠ X : ℝ in atTop,
      ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
      ∀ Y : ℝ, X ^ η ≤ Y → Y ≤ X →
      ∀ c : ℕ → ℕ, ∑ q ∈ moduli X θ, err 1 b Y q (c q) ≤ X / Real.log X ^ j := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp (h (E + 1) (j + 1))
  filter_upwards [eventually_gt_atTop 1, log_large 1, log_large ((η ^ (j + 1))⁻¹),
    log_large ((η ^ (E + 1))⁻¹),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop T)] with X hx hl hl' hlE hT
  intro b hb hbX Y hy hyX c
  have hx' : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hxy : X ^ θ ≤ Y ^ ξ := by
    refine (Real.rpow_le_rpow_of_exponent_le hx.le hθ).trans ?_
    rw [Real.rpow_mul hx'.le]
    exact Real.rpow_le_rpow (by positivity) hy hξ
  have hs : moduli X θ ⊆ moduli Y ξ := Icc_subset_Icc le_rfl (Nat.floor_mono hxy)
  have hlog : η * Real.log X ≤ Real.log Y := by
    rw [← Real.log_rpow hx']
    exact Real.log_le_log (by positivity) hy
  have hp (j : ℕ) (hl' : (η ^ (j + 1))⁻¹ ≤ Real.log X) :
      Real.log X ^ j ≤ Real.log Y ^ (j + 1) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlog (j + 1))
    rw [mul_pow, pow_succ (Real.log X), mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) ((inv_le_iff_one_le_mul₀' (by positivity)).mp hl')
  have hpow := hp j hl'
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (ht Y (hT.trans hy) b hb (hbX.trans (hp E hlE)) c).trans ?_
  exact (div_le_div_of_nonneg_right hyX ((pow_pos hl0 j).le.trans hpow)).trans
    (div_le_div_of_nonneg_left hx'.le (pow_pos hl0 _) hpow)

theorem uniform_varying_of_endpoint (hp : UniformPsi)
    {θ η ξ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hη : 0 < η)
    (hη' : η < 1) (hξ : 0 ≤ ξ) (hle : θ ≤ η * ξ) (h : UniformEndpoint ξ) :
    UniformVarying θ := by
  intro E j
  obtain ⟨k, hk⟩ := uniform_total_moment hp E
  let m := k + j + 1
  filter_upwards [eventually_gt_atTop 1, log_large 7, hk, power_saving hη' 3 m 0,
    uniform_endpoint_transfer hη hξ hle h E (m + j + 1)] with X hx hl htot hpow he
  intro b hb hbX c y hy
  have ha : 0 < (1 : ℕ) := by decide
  have hab := Nat.coprime_one_left b
  let N := ⌊Real.log X ^ m⌋₊ + 1
  have hx' : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  have hn : 1 ≤ N := Nat.succ_pos _
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : Real.log X ^ m ≤ (N : ℝ) := by
    unfold N; push_cast; exact (Nat.lt_floor_add_one _).le
  have hn2 : (N : ℝ) + 1 ≤ 3 * Real.log X ^ m := by
    unfold N; push_cast
    linarith [Nat.floor_le (pow_pos hl' m).le, one_le_pow₀ (show 1 ≤ Real.log X by linarith) (n := m)]
  have hr : X ^ η ≤ X / N := by
    rw [pow_zero, div_one] at hpow
    rw [le_div_iff₀ hn', mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) ≤ 3 * Real.log X ^ m)
      (by positivity)) hpow
  obtain ⟨hq, hqx⟩ := modulus_range hx.le hθ hθ'
  have ht := htot b hb hbX _ hq hqx c
  refine (mesh_sum ha hb hab hx' hn c y hy).trans
    (le_trans ?_ (mesh_algebra hx' hl k j m rfl hn1 hn2))
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (div_le_div_of_nonneg_right ht hn'.le)
  refine le_trans (b := ∑ _i ∈ range (N + 1), X / Real.log X ^ (m + j + 1)) ?_
    (le_of_eq (by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]))
  refine sum_le_sum fun i hi => ?_
  rcases node_range hx' hn hi with hz | ⟨hlow, hupp⟩
  · simp only [hz, zero_err ha, sum_const_zero]; positivity
  · exact he b hb hbX _ (hr.trans hlow) hupp c

theorem uniform_weighted_of_varying (hp : UniformPsi)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (h : UniformVarying θ)
    (J C : ℝ) : UniformWeighted θ J C := by
  intro E _
  let e := ⌈E⌉₊
  let j := ⌈J⌉₊ + e
  obtain ⟨k, hk⟩ := uniform_moments hp e (C + C)
  let m := k + j
  have hev : ∀ᶠ X : ℝ in atTop,
      ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → ∀ (c : ℕ → ℕ) (y : ℕ → ℝ),
      (∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) →
      ∑ q ∈ moduli X θ, tau q ^ C * err 1 b (y q) q (c q) ≤ 2 * X / Real.log X ^ J / Real.sqrt b := by
    filter_upwards [eventually_gt_atTop 1, log_large 1, hk, h e (m + j)] with X hx hl ht he
    intro b hb hbX c y hy
    have ha : 0 < (1 : ℕ) := by decide
    have hab := Nat.coprime_one_left b
    have hbe : (b : ℝ) ≤ Real.log X ^ e := by
      refine hbX.trans ?_
      simpa only [Real.rpow_natCast, e] using Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil E)
    obtain ⟨hq, hqX⟩ := modulus_range hx.le hθ hθ'
    have htotal := ht b hb hbe _ hq hqX c
    have hlog : 0 < Real.log X := by linarith
    have hx' : 0 < X := by linarith
    calc
      _ ≤ Real.log X ^ m * (∑ q ∈ moduli X θ, err 1 b (y q) q (c q)) +
          (∑ q ∈ moduli X θ, tau q ^ (C + C) * totalMass 1 b X q (c q)) / Real.log X ^ m := by
        rw [mul_sum, sum_div, ← sum_add_distrib]
        refine sum_le_sum fun q hq => ?_
        have hq' := (mem_Icc.mp hq).1
        have hτ := lt_of_lt_of_le zero_lt_one (one_le_tau hq')
        rw [Real.rpow_add hτ, ← sq]
        exact split_weight (by positivity) (abs_nonneg _)
          (err_le_total ha hb hab hq' _ (hy q hq).1 (hy q hq).2) (by positivity)
      _ ≤ Real.log X ^ m * (X / Real.log X ^ (m + j)) + X * Real.log X ^ k / Real.log X ^ m := by
        exact add_le_add (mul_le_mul_of_nonneg_left (he b hb hbe c y hy) (by positivity))
          (div_le_div_of_nonneg_right htotal (by positivity))
      _ = 2 * X / Real.log X ^ j := by
        rw [pow_add (Real.log X) m j, pow_add (Real.log X) k j]
        field_simp
        ring
      _ ≤ _ := by
        have hle : Real.log X ^ J ≤ Real.log X ^ ⌈J⌉₊ := by
          simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil J)
        have hsb : Real.sqrt (b : ℝ) ≤ Real.log X ^ e :=
          (Real.sqrt_le_self_iff.mpr (Or.inr (Nat.one_le_cast.mpr hb))).trans hbe
        rw [← div_mul_eq_div_div]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [show j = ⌈J⌉₊ + e from rfl, pow_add]
        exact mul_le_mul hle hsb (Real.sqrt_nonneg _) (by positivity)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  exact ⟨2, X₀, by norm_num, hX₀⟩

theorem finish (hp : UniformPsi)
    (he : ∀ θ : ℝ, 0 ≤ θ → θ < 1/8 → UniformEndpoint θ) : (by
  classical
  exact
    ∀ θ J C : ℝ, 0 < J → 0 ≤ C → 0 ≤ θ → θ < 1/8 → ∀ E : ℝ, 0 ≤ E → ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
    let a : ℕ := 1
    let F := fun u v : ℕ => a*u^2 + b*v^2
    let r := fun p : ℕ => ((Finset.range p).filter (fun v => F 1 v % p = 0)).card
    let Ψ := fun q : ℕ => Filter.limUnder Filter.atTop (fun N : ℕ =>
      ∏ p ∈ (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q), (1 - (r p : ℝ)/p)/(1-1/(p : ℝ)))
    let H := fun q c : ℕ => if Nat.Coprime c q then
      Ψ q / (Nat.totient q : ℝ)^2 * (((Finset.range q ×ˢ Finset.range q).filter (fun z => Nat.Coprime z.1 q ∧ F z.1 z.2 % q = c % q)).card : ℝ) else 0
    let M := fun y : ℝ => Real.pi*y/(2*Real.sqrt ((a : ℝ)*b))
    let pairs := fun (y : ℝ) (q c : ℕ) => (Finset.Icc 1 ⌊y⌋₊ ×ˢ Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter
      (fun z => F z.1 z.2.natAbs ≤ ⌊y⌋₊ ∧ F z.1 z.2.natAbs % q = c % q)
    let P := fun (y : ℝ) (q c : ℕ) => ∑ z ∈ pairs y q c, ArithmeticFunction.vonMangoldt z.1 * ArithmeticFunction.vonMangoldt (F z.1 z.2.natAbs)
    let Q := Finset.Icc 1 ⌊X^θ⌋₊
    ∀ c : ℕ → ℕ,
    ∀ y : ℕ → ℝ, (∀ q ∈ Q, 0 ≤ y q ∧ y q ≤ X) →
    (∑ q ∈ Q, (q.divisors.card : ℝ)^C * |P (y q) q (c q) - H q (c q)*M (y q)|) ≤ K * X / (Real.log X ^ J) / Real.sqrt b) := by
  intro θ J C _ _ hθ hθ'
  let ξ := (θ + 1 / 8) / 2
  have hξ : 0 < ξ := by unfold ξ; linarith
  have hξ' : ξ < 1 / 8 := by unfold ξ; linarith
  have hη : 0 < 8 * ξ := by positivity
  have hle : θ ≤ 8 * ξ * ξ := by unfold ξ; nlinarith [sq_nonneg (8 * θ - 1)]
  exact uniform_weighted_of_varying hp hθ (by linarith)
    (uniform_varying_of_endpoint hp hθ (by linarith) hη (by linarith) hξ.le hle
      (he ξ hξ.le hξ')) J C

end
end Ogp12WeightedUniform
