import Mathlib

open Filter Finset
open scoped Topology

namespace BilateralAnchor
noncomputable section

def H (N : ℕ) := ⌊Real.rpow (N : ℝ) (1 / 10 : ℝ)⌋₊

def w (p : ℕ) : ℝ := if p.Prime then Real.log (p : ℝ) else 0

def rows (N : ℕ) := Icc (N / 3) (2 * N / 3)

def mass (h x : ℕ) : ℝ :=
  ∑ v ∈ Ioc h (2 * h), w v * w (x - 6 * v) * w (x + 6 * v)

lemma w_nonneg (p : ℕ) : 0 ≤ w p := by
  unfold w
  split
  next h => exact Real.log_nonneg (by exact_mod_cast h.one_le)
  next => exact le_rfl

def total (N : ℕ) : ℝ :=
  ∑ u ∈ rows N, w u * mass (H N) (N - u)

lemma total_eq (N : ℕ) :
    total N = ∑ u ∈ Icc (N / 3) (2 * N / 3),
      ∑ v ∈ Ioc (H N) (2 * H N), w u * w v * w (N - u - 6 * v) * w (N - u + 6 * v) := by
  simp only [total, rows, mass, mul_sum, mul_assoc]

private def bandTheta {m : ℕ} [NeZero m] (a : ZMod m) (x : ℕ) : ℝ :=
  ∑ p ∈ (Ioc 0 x).filter (fun p : ℕ => (p : ZMod m) = a), w p

private lemma bandTheta_bounds {m : ℕ} [NeZero m] (a : ZMod m) (ha : IsUnit a) :
    ∀ᶠ x : ℕ in atTop, (24 : ℝ) / 25 * x ≤ (Nat.totient m : ℝ) * bandTheta a x ∧
      (Nat.totient m : ℝ) * bandTheta a x ≤ (26 : ℝ) / 25 * x := by
  have hac : a.val.Coprime m := (ZMod.isUnit_iff_coprime _ _).mp
    (by rw [ZMod.natCast_zmod_val]; exact ha)
  have hφ : (0 : ℝ) < Nat.totient m := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hsum (x : ℕ) : bandTheta a x =
      ∑ p ∈ Ioc 0 x with p.Prime ∧ p ≡ a.val [MOD m], Real.log (p : ℝ) := by
    simp only [bandTheta, sum_filter, w, ← ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_zmod_val]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> by_cases he : (p : ZMod m) = a <;> simp [hp, he]
  have hlim : Tendsto (fun x : ℕ => (Nat.totient m : ℝ) * bandTheta a x / (x : ℝ))
      atTop (𝓝 1) := by
    have h := ((Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hac).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Nat.totient m : ℝ)
    simpa only [Function.comp_def, Nat.floor_natCast, hsum, ← mul_div_assoc,
      mul_inv_cancel₀ hφ.ne'] using h
  filter_upwards [hlim.eventually_const_lt (show (24 : ℝ) / 25 < 1 by norm_num),
    hlim.eventually_lt_const (show (1 : ℝ) < 26 / 25 by norm_num),
    eventually_gt_atTop 0] with x hlo hhi hx
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  exact ⟨((lt_div_iff₀ hx').mp hlo).le, ((div_lt_iff₀ hx').mp hhi).le⟩

private lemma bandTheta_split {m : ℕ} [NeZero m] (a : ZMod m) (x y : ℕ) (hxy : x ≤ y) :
    bandTheta a x + (∑ p ∈ (Ioc x y).filter (fun p : ℕ => (p : ZMod m) = a), w p) =
      bandTheta a y := by
  simp only [bandTheta, sum_filter]
  exact sum_Ioc_consecutive _ (Nat.zero_le x) hxy

/-- Both prime-weight lower bounds hold at once in every reduced class
for a fixed modulus. The threshold may depend on the modulus. -/
theorem bands_lower (m : ℕ) [NeZero m] :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ a : ZMod m, IsUnit a →
      ((N : ℝ) / (4 * (Nat.totient m : ℝ)) ≤
        ∑ u ∈ (rows N).filter (fun u : ℕ => (u : ZMod m) = a), w u) ∧
      ((H N : ℝ) / (2 * (Nat.totient m : ℝ)) ≤
        ∑ v ∈ (Finset.Ioc (H N) (2 * H N)).filter (fun v : ℕ => (v : ZMod m) = a), w v) := by
  have hφ : (0 : ℝ) < Nat.totient m := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have ht : Tendsto H atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
      (show (0 : ℝ) < 1 / 10 by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply Filter.eventually_all.mpr
  intro a
  by_cases ha : IsUnit a
  · obtain ⟨M, hM⟩ := eventually_atTop.mp (bandTheta_bounds a ha)
    filter_upwards [eventually_ge_atTop (3 * M + 36), ht.eventually_ge_atTop M] with N hN hH
    intro _
    constructor
    · have hlo := (hM (N / 3) (by omega)).2
      have hhi := (hM (2 * N / 3) (by omega)).1
      rw [← bandTheta_split a (N / 3) (2 * N / 3) (by omega), mul_add] at hhi
      have h1 : 3 * ((N / 3 : ℕ) : ℝ) ≤ N := by
        exact_mod_cast (show 3 * (N / 3) ≤ N by omega)
      have h2 : 2 * (N : ℝ) ≤ 3 * ((2 * N / 3 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (show 2 * N ≤ 3 * (2 * N / 3) + 2 by omega)
      have h3 : (36 : ℝ) ≤ N := by exact_mod_cast (show 36 ≤ N by omega)
      refine le_trans (b := ∑ u ∈ (Ioc (N / 3) (2 * N / 3)).filter
        (fun u : ℕ => (u : ZMod m) = a), w u) ?_ ?_
      · rw [div_le_iff₀ (by positivity)]
        linarith only [hlo, hhi, h1, h2, h3]
      · apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hm, he⟩ := mem_filter.mp hp
          obtain ⟨hl, hu⟩ := mem_Ioc.mp hm
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.le, hu⟩, he⟩
        · intro p _ _
          unfold w
          split
          next hp => exact Real.log_nonneg (by exact_mod_cast hp.one_le)
          next => exact le_rfl
    · have hlo := (hM (H N) hH).2
      have hhi := (hM (2 * H N) (by omega)).1
      rw [← bandTheta_split a (H N) (2 * H N) (by omega), mul_add,
        Nat.cast_mul, Nat.cast_ofNat] at hhi
      rw [div_le_iff₀ (by positivity)]
      linarith only [hlo, hhi, Nat.cast_nonneg (α := ℝ) (H N)]
  · exact Eventually.of_forall fun _ h => (ha h).elim

def onBand (h L : ℕ) [NeZero L] (f : ℕ → ℝ) (z : ZMod L) : ℝ :=
  if h < z.val ∧ z.val ≤ 2 * h then f z.val else 0

def tri {L : ℕ} [NeZero L] (f a b c : ZMod L → ℝ) : ℝ :=
  ∑ x : ZMod L, ∑ v : ZMod L, f v * a x * b (x - 6 * v) * c (x + 6 * v)

def stepSum (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ u ∈ rows N, ∑ v ∈ Finset.Ioc (H N) (2 * H N),
    f v * w u * w (N - u - 6 * v) * w (N - u + 6 * v)

private lemma band_mem {h L : ℕ} [NeZero L] {f : ℕ → ℝ} {z : ZMod L}
    (hz : onBand h L f z ≠ 0) : z.val ∈ Ioc h (2 * h) := by
  apply mem_Ioc.mpr
  by_contra hn
  exact hz (ite_eq_right hn)

/-- The differences are covered by the image of the integers from 1-h to h.
This bound remains valid when the modulus is smaller than the band. -/
theorem band_support (h L : ℕ) [NeZero L] :
    ∃ D : Finset (ZMod L), D.card ≤ 2 * h ∧ ∀ (f : ℕ → ℝ) (x y : ZMod L),
      onBand h L f x ≠ 0 → onBand h L f y ≠ 0 → y - x ∈ D := by
  refine ⟨(Icc 1 (2 * h)).image (fun n : ℕ => (n : ZMod L) - h), ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [Nat.card_Icc]
    omega
  · intro f x y hx hy
    obtain ⟨hx1, hx2⟩ := mem_Ioc.mp (band_mem hx)
    obtain ⟨hy1, hy2⟩ := mem_Ioc.mp (band_mem hy)
    refine mem_image.mpr ⟨y.val + h - x.val, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.cast_sub (show x.val ≤ y.val + h by omega), Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    abel

theorem eventually_height :
    ∀ᶠ N : ℕ in atTop, 36 * H N + 6 ≤ N ∧ 2 ≤ N ∧ 1 ≤ H N := by
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 72, eventually_ge_atTop 12] with N hN hn
  change (72 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) at hN
  have hpos : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hfloor : (H N : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 10 : ℝ))
  have hlarge : (72 : ℝ) * H N ≤ N := by
    calc
      _ ≤ (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) :=
        mul_le_mul hN hfloor (by positivity) (by positivity)
      _ = N := by
        rw [← Real.rpow_add (by linarith : 0 < (N : ℝ)),
          show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one]
  have hl : 72 * H N ≤ N := by exact_mod_cast hlarge
  refine ⟨by omega, by omega, Nat.le_floor ?_⟩
  rw [Nat.cast_one]
  exact Real.one_le_rpow hpos (by norm_num)

section
variable {L : ℕ} [NeZero L]

def derivStep (f : ZMod L → ℝ) (d x : ZMod L) : ℝ := f x * f (x + d)

def covers (D : Finset (ZMod L)) (f : ZMod L → ℝ) : Prop :=
  ∀ x y, f x ≠ 0 → f y ≠ 0 → y - x ∈ D

/-- Unnormalized eighth power of the cyclic Gowers norm. -/
def cube8 (f : ZMod L → ℝ) : ℝ :=
  ∑ h : ZMod L, ∑ k : ZMod L, (∑ x : ZMod L, derivStep (derivStep f h) k x) ^ 2

private def duo (f a b : ZMod L → ℝ) : ℝ :=
  ∑ x : ZMod L, ∑ v : ZMod L, f v * a x * b (x + 12 * v)

omit [NeZero L] in
private lemma covers_deriv {f : ZMod L → ℝ} {D : Finset (ZMod L)}
    (hf : covers D f) (h : ZMod L) : covers D (derivStep f h) := by
  intro x y hx hy
  exact hf x y (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy)

omit [NeZero L] in
private lemma deriv_le {a : ZMod L → ℝ} {B : ℝ} (ha : ∀ x, |a x| ≤ B)
    (d x : ZMod L) : |derivStep a d x| ≤ B ^ 2 := by
  rw [derivStep, abs_mul, sq]
  exact mul_le_mul (ha x) (ha _) (abs_nonneg _) ((abs_nonneg _).trans (ha x))

private lemma first_cs {f a : ZMod L → ℝ} {D : Finset (ZMod L)} {B : ℝ}
    (hf : covers D f) (ha : ∀ x, |a x| ≤ B) (g : ZMod L → ZMod L → ℝ) :
    (∑ x, ∑ v, f v * a x * g x v) ^ 2 ≤
    ((L : ℝ) * B ^ 2) * ∑ h ∈ D, ∑ x, ∑ v, derivStep f h v * g x v * g x (v+h) := by
  have hrow (x : ZMod L) :
      (∑ v, f v * g x v)^2 = ∑ h ∈ D, ∑ v, derivStep f h v * g x v * g x (v+h) := by
    symm
    calc
      _ = ∑ h : ZMod L, ∑ v, derivStep f h v * g x v * g x (v+h) := by
        apply sum_subset (subset_univ D)
        intro h _ hn
        apply sum_eq_zero
        intro v _
        by_cases hv : f v = 0
        · simp [derivStep, hv]
        have hvh : f (v+h) = 0 := by
          by_contra hne
          exact hn (by simpa using hf v (v+h) hv hne)
        simp [derivStep, hvh]
      _ = _ := by
        rw [sum_comm, sq, sum_mul]
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft v)
          (fun z => f v * g x v * (f z * g x z))]
        refine sum_congr rfl fun h _ => ?_
        simp only [Equiv.coe_addLeft, derivStep]
        ring
  have hb : ∑ x, a x ^ 2 ≤ (L : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _x : ZMod L, B ^ 2 := sum_le_sum fun x _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha x) 2
      _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  calc
    _ = (∑ x, a x * (∑ v, f v * g x v)) ^ 2 := by
      simp only [mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ (∑ x, a x ^ 2) * ∑ x, (∑ v, f v * g x v)^2 :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ((L : ℝ) * B ^ 2) * ∑ x, (∑ v, f v * g x v)^2 :=
      mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by simp_rw [hrow]; rw [sum_comm]

private lemma sum_pow4 {ι : Type*} (s : Finset ι) (F : ι → ℝ) :
    (∑ i ∈ s, F i)^4 ≤ (s.card : ℝ)^3 * ∑ i ∈ s, F i ^ 4 := by
  have h (g : ι → ℝ) : (∑ i ∈ s, g i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g
  calc
    _ = ((∑ i ∈ s, F i)^2)^2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, (F i)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) (h F) 2
    _ = (s.card : ℝ)^2 * (∑ i ∈ s, (F i)^2)^2 := mul_pow _ _ _
    _ ≤ (s.card : ℝ)^2 * ((s.card : ℝ) * ∑ i ∈ s, ((F i)^2)^2) :=
      mul_le_mul_of_nonneg_left (h (fun i => (F i)^2)) (sq_nonneg _)
    _ = _ := by simp only [← pow_mul]; ring

private lemma duo_bound {f a b : ZMod L → ℝ} {D : Finset (ZMod L)} {B : ℝ}
    (hf : covers D f) (ha : ∀ x, |a x| ≤ B) (hb : ∀ x, |b x| ≤ B) :
    (duo f a b)^4 ≤ (L : ℝ)^4 * B^8 * D.card * ∑ k, (∑ v, derivStep f k v)^2 := by
  let C := fun k => ∑ x, derivStep b (12*k) x
  let R := fun k => ∑ v, derivStep f k v
  have hC (k) : |C k| ≤ (L : ℝ) * B^2 := by
    calc
      _ ≤ ∑ x, |derivStep b (12*k) x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : ZMod L, B^2 := sum_le_sum fun _ _ => deriv_le hb _ _
      _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hd : (duo f a b)^2 ≤ (L : ℝ) * B^2 * (∑ k ∈ D, C k * R k) := by
    refine (first_cs hf ha (fun x v => b (x+12*v))).trans_eq ?_
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm, show R k = ∑ v, derivStep f k v from rfl, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    dsimp only [C]
    rw [sum_mul, ← Equiv.sum_comp (Equiv.addRight (12 * v))
      (fun x => derivStep b (12 * k) x * derivStep f k v)]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, derivStep]
    ring_nf
  have hc2 : (∑ k ∈ D, C k ^ 2) ≤ D.card * ((L : ℝ) * B^2)^2 := by
    calc
      _ ≤ ∑ _k ∈ D, ((L : ℝ) * B^2)^2 := sum_le_sum fun k _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC k) 2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  calc
    _ = ((duo f a b)^2)^2 := by ring
    _ ≤ ((L : ℝ) * B^2 * (∑ k ∈ D, C k * R k))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) hd 2
    _ = ((L : ℝ) * B^2)^2 * (∑ k ∈ D, C k * R k)^2 := mul_pow _ _ _
    _ ≤ ((L : ℝ) * B^2)^2 * ((D.card * ((L : ℝ) * B^2)^2) * ∑ k, R k ^ 2) := by
      refine mul_le_mul_of_nonneg_left ((sum_mul_sq_le_sq_mul_sq D C R).trans ?_) (sq_nonneg _)
      exact mul_le_mul hc2 (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by dsimp only [R]; ring


/-- Two short differencing variables retain the length of the step interval. -/
theorem tri_bound {f a b c : ZMod L → ℝ} {D : Finset (ZMod L)} {B : ℝ}
    (hf : covers D f) (ha : ∀ x, |a x| ≤ B) (hb : ∀ x, |b x| ≤ B) (hc : ∀ x, |c x| ≤ B) :
    (tri f a b c)^8 ≤ (L : ℝ)^8 * B^24 * (D.card : ℝ)^4 * cube8 f := by
  let F := fun h => duo (derivStep f h) (derivStep b (-(6*h))) (derivStep c (6*h))
  let G := fun h => ∑ k, (∑ v, derivStep (derivStep f h) k v)^2
  let A := (L : ℝ)^4 * (B^2)^8 * D.card
  have h₁ : (tri f a b c)^2 ≤ (L : ℝ) * B^2 * ∑ h ∈ D, F h := by
    have cs := first_cs hf ha (fun x v => b (x - 6*v) * c (x + 6*v))
    unfold tri
    simp only [← mul_assoc] at cs
    refine cs.trans_eq ?_
    congr 1
    refine sum_congr rfl fun h _ => ?_
    dsimp only [F, duo]
    rw [sum_comm, sum_comm (s := univ) (t := univ)
      (f := fun x v => derivStep f h v * derivStep b (-(6*h)) x * derivStep c (6*h) (x+12*v))]
    refine sum_congr rfl fun v _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (-(6*v)))
      (fun x => derivStep f h v * derivStep b (-(6*h)) x * derivStep c (6*h) (x+12*v))]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, derivStep]
    ring_nf
  have h₂ : ∑ h ∈ D, F h ^ 4 ≤ A * cube8 f := by
    calc
      _ ≤ ∑ h ∈ D, A * G h := sum_le_sum fun h _ =>
        duo_bound (covers_deriv hf h) (deriv_le hb _) (deriv_le hc _)
      _ = A * ∑ h ∈ D, G h := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by unfold A; positivity)
  calc
    _ = ((tri f a b c)^2)^4 := by ring
    _ ≤ ((L : ℝ) * B^2 * ∑ h ∈ D, F h)^4 := pow_le_pow_left₀ (sq_nonneg _) h₁ 4
    _ = ((L : ℝ) * B^2)^4 * (∑ h ∈ D, F h)^4 := mul_pow _ _ _
    _ ≤ ((L : ℝ) * B^2)^4 * (D.card ^ 3 * (A * cube8 f)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_pow4 D F).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by dsimp only [A]; ring

end

theorem stepSum_w (N : ℕ) : stepSum N w = total N := by
  rw [total_eq]
  unfold stepSum rows
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def boxSum (N : ℕ) (f a b c : ℕ → ℝ) : ℝ :=
  ∑ u ∈ rows N, ∑ v ∈ Ioc (H N) (2 * H N),
    f v * a u * b (N - u - 6 * v) * c (N - u + 6 * v)

def center (N L t : ℕ) [NeZero L] (a : ℕ → ℝ) (z : ZMod L) : ℝ :=
  if 12 * H N ≤ z.val ∧ z.val < 13 * H N ∧
      t * H N + z.val - 12 * H N ≤ N ∧
      N - (t * H N + z.val - 12 * H N) ∈ rows N then
    a (N - (t * H N + z.val - 12 * H N))
  else 0

def wing (N L t : ℕ) [NeZero L] (b : ℕ → ℝ) (z : ZMod L) : ℝ :=
  b (min N (t * H N + z.val - 12 * H N))

/-- The extra space on both sides of a block keeps the translated residues
inside one set of integer representatives. -/
private lemma box_row (N L t : ℕ) [NeZero L] (hL : 2 * H N < L)
    (hn : 36 * H N + 6 ≤ N) (f a b c : ℕ → ℝ) (u : ℕ) (hu : u ∈ rows N)
    (z : ZMod L) (hl : 12 * H N ≤ z.val) (hr : z.val + 12 * H N < L)
    (A : ZMod L → ℝ) (hc : A z = a u)
    (hx : t * H N + z.val - 12 * H N = N - u) :
    (∑ v ∈ Ioc (H N) (2 * H N), f v * a u * b (N - u - 6 * v) * c (N - u + 6 * v)) =
      ∑ v : ZMod L, onBand (H N) L f v * A z *
        wing N L t b (z - 6 * v) * wing N L t c (z + 6 * v) := by
  classical
  let V := Ioc (H N) (2 * H N)
  let T := V.image (fun v : ℕ => (v : ZMod L))
  have vi : Set.InjOn (fun v : ℕ => (v : ZMod L)) (V : Set ℕ) := by
    intro v hv v' hv' he
    have h1 := (mem_Ioc.mp hv).2
    have h2 := (mem_Ioc.mp hv').2
    have hvv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (show v < L by omega),
      ZMod.val_natCast_of_lt (show v' < L by omega)] at hvv
    exact hvv
  rw [← sum_subset (subset_univ T) (by
    intro v _ hv
    have h0 : onBand (H N) L f v = 0 := by
      apply ite_eq_right
      intro h
      exact hv (mem_image.mpr ⟨v.val, mem_Ioc.mpr h, ZMod.natCast_zmod_val v⟩)
    rw [h0, zero_mul, zero_mul, zero_mul])]
  unfold T
  rw [sum_image vi]
  obtain ⟨hu1, hu2⟩ := mem_Icc.mp hu
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hv1, hv2⟩ := mem_Ioc.mp hv
  have hm : z - 6 * (v : ZMod L) = ((z.val - 6 * v : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  have hp : z + 6 * (v : ZMod L) = ((z.val + 6 * v : ℕ) : ZMod L) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [hc, hm, hp]
  unfold wing onBand
  rw [ZMod.val_natCast_of_lt (show v < L by omega), ite_eq_left ⟨hv1, hv2⟩,
    ZMod.val_natCast_of_lt (show z.val - 6 * v < L by omega),
    ZMod.val_natCast_of_lt (show z.val + 6 * v < L by omega),
    show min N (t * H N + (z.val - 6 * v) - 12 * H N) = N - u - 6 * v by omega,
    show min N (t * H N + (z.val + 6 * v) - 12 * H N) = N - u + 6 * v by omega]

/-- Partition the reflected coordinate by quotient and remainder. The final
block may be incomplete and the definition of the center enforces its cutoff. -/
theorem boxSum_eq (N L : ℕ) [NeZero L] (hL : 25 * H N < L)
    (hn : 36 * H N + 6 ≤ N) (hh : 1 ≤ H N) (f a b c : ℕ → ℝ) :
    boxSum N f a b c = ∑ t ∈ range (N / H N + 1),
      tri (onBand (H N) L f) (center N L t a) (wing N L t b) (wing N L t c) := by
  classical
  let block (u : ℕ) := (N - u) / H N
  let code (u : ℕ) : ZMod L := ((12 * H N + (N - u) % H N : ℕ) : ZMod L)
  have hmap : (rows N : Set ℕ).MapsTo block (range (N / H N + 1)) := by
    intro u _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le N u)))
  have hval (u : ℕ) : (code u).val = 12 * H N + (N - u) % H N := by
    have hr := Nat.mod_lt (N - u) hh
    exact ZMod.val_natCast_of_lt (by omega)
  unfold boxSum
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun t _ => ?_
  let U := (rows N).filter (fun u => block u = t)
  have decode (u : ℕ) (hu : u ∈ U) : t * H N + (code u).val - 12 * H N = N - u := by
    have hb : (N - u) / H N = t := (mem_filter.mp hu).2
    have hd := Nat.div_add_mod (N - u) (H N)
    rw [hb, Nat.mul_comm (H N) t] at hd
    rw [hval]
    omega
  have hinj : Set.InjOn code (U : Set ℕ) := by
    intro u hu v hv huv
    have h1 := (mem_Icc.mp (mem_filter.mp hu).1).2
    have h2 := (mem_Icc.mp (mem_filter.mp hv).1).2
    have dx := decode u hu
    rw [huv, decode v hv] at dx
    omega
  have hz (z : ZMod L) (hz : z ∉ U.image code) : center N L t a z = 0 := by
    unfold center
    apply ite_eq_right
    rintro ⟨hl, hr, hmax, hrow⟩
    let x := t * H N + z.val - 12 * H N
    have hx : N - (N - x) = x := Nat.sub_sub_self hmax
    have he : x = H N * t + (z.val - 12 * H N) := by
      unfold x
      rw [Nat.mul_comm (H N) t]
      omega
    have hrem : z.val - 12 * H N < H N := by omega
    apply hz
    refine mem_image.mpr ⟨N - x, mem_filter.mpr ⟨hrow, ?_⟩, ?_⟩
    · unfold block
      rw [hx, he, Nat.mul_add_div hh, Nat.div_eq_of_lt hrem, add_zero]
    · unfold code
      rw [hx, he, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem, Nat.add_sub_of_le hl,
        ZMod.natCast_zmod_val]
  unfold tri
  rw [← sum_subset (subset_univ (U.image code)) (by
    intro z _ hnot
    apply sum_eq_zero
    intro v _
    rw [hz z hnot, mul_zero, zero_mul, zero_mul]), sum_image hinj]
  refine sum_congr rfl fun u hu => ?_
  have hr := Nat.mod_lt (N - u) hh
  have hl : 12 * H N ≤ (code u).val := by rw [hval]; omega
  have hu' := (mem_filter.mp hu).1
  have hrow := (mem_Icc.mp hu').2
  refine box_row N L t (by omega) hn f a b c u hu' (code u) hl (by rw [hval]; omega)
    (center N L t a) ?_ (decode u hu)
  unfold center
  rw [decode u hu, show N - (N - u) = u by omega,
    ite_eq_left ⟨hl, by rw [hval]; omega, Nat.sub_le _ _, hu'⟩]

/-- One larger cyclic group suffices when only the step function is being tested. -/
private theorem box_embed (N : ℕ) (h : 36 * H N + 6 ≤ N) (f a b c : ℕ → ℝ) (B : ℝ)
    (ha : ∀ x ≤ N, |a x| ≤ B) (hb : ∀ x ≤ N, |b x| ≤ B) (hc : ∀ x ≤ N, |c x| ≤ B) :
    ∃ A B₁ C : ZMod (N + 1) → ℝ, (∀ z, |A z| ≤ B) ∧ (∀ z, |B₁ z| ≤ B) ∧
      (∀ z, |C z| ≤ B) ∧ boxSum N f a b c = tri (onBand (H N) (N + 1) f) A B₁ C := by
  classical
  let g (u : ℕ) : ZMod (N + 1) := ((N - u : ℕ) : ZMod (N + 1))
  let S := (rows N).image g
  let A (z : ZMod (N + 1)) := if z ∈ S then a (N - z.val) else 0
  refine ⟨A, wing N (N + 1) 12 b, wing N (N + 1) 12 c, ?_,
    fun _ => hb _ (min_le_left _ _), fun _ => hc _ (min_le_left _ _), ?_⟩
  · intro z
    unfold A
    split
    next => exact ha _ (Nat.sub_le _ _)
    next => exact (abs_zero (α := ℝ)).le.trans ((abs_nonneg _).trans (ha 0 (Nat.zero_le _)))
  · have gv (u : ℕ) : (g u).val = N - u := ZMod.val_natCast_of_lt (by omega)
    have gi : Set.InjOn g (rows N : Set ℕ) := by
      intro u hu u' hu' he
      have h1 := (mem_Icc.mp hu).2
      have h2 := (mem_Icc.mp hu').2
      have hv := congrArg ZMod.val he
      rw [gv, gv] at hv
      omega
    unfold tri
    rw [← sum_subset (subset_univ S) (by
      intro z _ hz
      refine sum_eq_zero fun _ _ => ?_
      simp only [A, ite_eq_right hz, mul_zero, zero_mul])]
    unfold S
    rw [sum_image gi]
    unfold boxSum
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.mp hu
    have hA : A (g u) = a u := by
      have hs : g u ∈ S := mem_image_of_mem g hu
      unfold A
      rw [ite_eq_left hs, gv, show N - (N - u) = u by omega]
    exact box_row N (N + 1) 12 (by omega) h f a b c u hu (g u)
      (by rw [gv]; omega) (by rw [gv]; omega) A hA (by rw [gv]; omega)

theorem boxSum_step (N : ℕ) (h : 36 * H N + 6 ≤ N) (f a b c : ℕ → ℝ) (B : ℝ)
    (ha : ∀ x ≤ N, |a x| ≤ B) (hb : ∀ x ≤ N, |b x| ≤ B) (hc : ∀ x ≤ N, |c x| ≤ B) :
    |boxSum N f a b c| ^ 8 ≤ 4096 * (N : ℝ) ^ 8 * (H N : ℝ) ^ 4 * B ^ 24 *
      cube8 (onBand (H N) (N + 1) f) := by
  obtain ⟨A, B₁, C, hA, hB, hC, he⟩ := box_embed N h f a b c B ha hb hc
  obtain ⟨D, hD, hd⟩ := band_support (H N) (N + 1)
  have hL : ((N + 1 : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast (show N + 1 ≤ 2 * N by omega)
  have hD' : (D.card : ℝ) ≤ 2 * H N := by exact_mod_cast hD
  have hq : 0 ≤ B ^ 24 * cube8 (onBand (H N) (N + 1) f) :=
    mul_nonneg (Even.pow_nonneg (by decide : Even 24) _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [he, (by decide : Even 8).pow_abs]
  calc
    _ ≤ _ := tri_bound (f := onBand (H N) (N + 1) f) (D := D) (hd f) hA hB hC
    _ = ((N + 1 : ℕ) : ℝ) ^ 8 * (D.card : ℝ) ^ 4 *
        (B ^ 24 * cube8 (onBand (H N) (N + 1) f)) := by ring
    _ ≤ (2 * (N : ℝ)) ^ 8 * (2 * (H N : ℝ)) ^ 4 *
        (B ^ 24 * cube8 (onBand (H N) (N + 1) f)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hL _)
        (pow_le_pow_left₀ (by positivity) hD' _) (by positivity) (by positivity)) hq
    _ = _ := by ring

end
end BilateralAnchor
