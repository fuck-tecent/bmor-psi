import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SourceComparison

noncomputable section
open Finset KcNpc
open scoped Classical

namespace KcNpcShift

private theorem phi_div_primorial (n : ℕ) :
    (Nat.totient (arith_P n) : ℝ) / (arith_P n : ℝ) =
      ∏ p ∈ (range (n + 1)).filter Nat.Prime, (1 - (1 : ℝ) / p) := by
  induction n with
  | zero =>
    rw [show arith_P 0 = 1 by rfl]
    have hempty : (range (0 + 1)).filter Nat.Prime = ∅ := by decide
    rw [hempty, Finset.prod_empty]
    norm_num
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hp : Nat.Prime (n + 1)
    · have hnmem : n + 1 ∉ (range (n + 1)).filter Nat.Prime :=
        fun h => Finset.notMem_range_self (Finset.mem_filter.mp h).1
      rw [if_pos hp, Finset.prod_insert hnmem, arith_P_succ_prime n hp,
        Nat.totient_mul (arith_P_coprime n hp), Nat.totient_prime hp,
        Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm, ih]
      have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
      have hsub : (((n+1)-1 : ℕ) : ℝ) = ((n+1 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub, sub_div, div_self hn.ne']
    · rw [if_neg hp, arith_P_succ_not n hp, ih]

theorem shift_kap_eq (z : ℝ) : kap z = (Erdos12Proof.primeEulerProduct z)⁻¹ := by
  have hs : (range (Nat.floor z + 1)).filter Nat.Prime =
      (Ioc 0 (Nat.floor z)).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Ioc]
    exact ⟨fun ⟨h,hp⟩ => ⟨⟨hp.pos, by omega⟩,hp⟩, fun ⟨h,hp⟩ => ⟨by omega,hp⟩⟩
  unfold kap Erdos12Proof.primeEulerProduct
  rw [arith_Vz_eq, ← hs, ← phi_div_primorial, inv_div]

theorem shift_kap_pow {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℝ, 2 ≤ z → kap z ≤ D * z ^ c := by
  obtain ⟨C,hC,h⟩ := Erdos12Proof.inverse_primeEulerProduct_bound
  refine ⟨C / c, by positivity, ?_⟩
  intro z hz
  rw [shift_kap_eq]
  calc
    _ ≤ C * Real.log z := h z hz
    _ ≤ C * (z ^ c / c) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by linarith : 0 ≤ z) hc) hC.le
    _ = _ := by ring

namespace Endpoints

def Windows (M h P : ℝ) : Prop :=
  ∀ n ∈ NSet M h, ∀ a b : ℕ, 1 ≤ a → b ≤ Nat.floor h →
    (∑ t ∈ Icc a b, pw (n - t)) ≤ P * (((b + 1 - a : ℕ) : ℝ) + Real.sqrt h) ∧
    (∑ t ∈ Icc a b, pw (n + t)) ≤ P * (((b + 1 - a : ℕ) : ℝ) + Real.sqrt h)

def Prefix (z : ℝ) (m p b : ℕ) : ℝ := |devM z 1 b m| + |devP z 1 b p|

theorem cover {M h z u D P C : ℝ} {m p K : ℕ}
    (hu : 1 ≤ u) (hh : 10000 ≤ h) (hD : 0 < D) (hP : 0 < P)
    (hC : 64 * (D * P) ≤ C) (hk : kap z ≤ D * u)
    (hsize : u ^ 7 * (1 + Real.sqrt h) ≤ h)
    (hK : u ^ 9 ≤ (K : ℝ)) (hwin : Windows M h P)
    (hm : m ∈ NSet M h) (hp : p ∈ NSet M h)
    (hpref : ∀ j ≤ K, Prefix z m p (j * Nat.floor h / K) ≤ C * h / u / 8) :
    ∀ a b : ℕ, 1 ≤ a → b ≤ Nat.floor h →
      |devM z a b m| ≤ C * h / u ∧ |devP z a b p| ≤ C * h / u := by
  let H := Nat.floor h
  have hu0 : 0 < u := by linarith
  have hh0 : 0 < h := by linarith
  have hK1 : 1 ≤ K := by
    have hreal : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
    exact_mod_cast hreal
  have hk0 : 0 ≤ kap z := by unfold kap; positivity
  have hpieces (j : ℕ) (hj : j < K) :
      (∑ t ∈ Ioc (j * H / K) ((j+1) * H / K),
        (if Nat.Coprime t (Vz z) then kap z else 0) * pw (m - t)) ≤ C * h / u / 16 ∧
      (∑ t ∈ Ioc (j * H / K) ((j+1) * H / K),
        (if Nat.Coprime t (Vz z) then kap z else 0) * pw (p + t)) ≤ C * h / u / 16 := by
    have hend : (j+1) * H / K ≤ H := Nat.div_le_of_le_mul (Nat.mul_le_mul_right H hj)
    have w1 := (hwin m hm (j * H / K + 1) ((j+1)*H/K) (Nat.le_add_left 1 _) hend).1
    have w2 := (hwin p hp (j * H / K + 1) ((j+1)*H/K) (Nat.le_add_left 1 _) hend).2
    have hd := count_diff j H K h u hK1 (Nat.floor_le hh0.le) hu0 hK
    have hu6 : u ≤ 2 * u ^ 6 := by
      have ht := pow_le_pow_right₀ hu (show 1 ≤ (6 : ℕ) by norm_num)
      rw [pow_one] at ht
      linarith
    have hnum := count_num1 (D * P) C u h (Real.sqrt h) (by positivity) hC hu
      hh0 (Real.sqrt_nonneg h) hsize
    have bound : ∀ X : ℝ,
        X ≤ P * ((((j+1)*H/K+1 - (j*H/K+1) : ℕ) : ℝ) + Real.sqrt h) →
        kap z * X ≤ C * h / u / 16 := by
      intro X hX
      have hx : X ≤ P * (h / u ^ 9 + 1 + Real.sqrt h) :=
        hX.trans (mul_le_mul_of_nonneg_left (by linarith) hP.le)
      calc
        _ ≤ kap z * (P * (h / u ^ 9 + 1 + Real.sqrt h)) :=
          mul_le_mul_of_nonneg_left hx hk0
        _ ≤ (D * (2 * u ^ 6)) * (P * (h / u ^ 9 + 1 + Real.sqrt h)) :=
          mul_le_mul_of_nonneg_right (hk.trans (mul_le_mul_of_nonneg_left hu6 hD.le))
            (by positivity)
        _ = 2 * u ^ 6 * (D * P * (h / u ^ 9 + 1 + Real.sqrt h)) := by ring
        _ ≤ _ := hnum
    exact ⟨(count_piece z (fun t => m - t) _ _ hk0).trans (bound _ w1),
      (count_piece z (fun t => p + t) _ _ hk0).trans (bound _ w2)⟩
  have hB (g : ℕ → ℕ) (t : ℕ) :
      0 ≤ (if Nat.Coprime t (Vz z) then kap z else 0) * pw (g t) := by
    apply mul_nonneg _ (count_pw_nonneg _)
    split_ifs
    · exact hk0
    · exact le_rfl
  intro a b ha hb
  have gM := grid_cover H K (fun t => pw t * pw (m - t))
    (fun t => (if Nat.Coprime t (Vz z) then kap z else 0) * pw (m - t)) (C * h / u) hK1
    (fun t => mul_nonneg (count_pw_nonneg _) (count_pw_nonneg _))
    (hB (fun t => m - t))
    (fun j hj => by
      rw [← count_devM_eq]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hpref j hj))
    (fun j hj => (hpieces j hj).1) a b ha hb
  have gP := grid_cover H K (fun t => pw t * pw (p + t))
    (fun t => (if Nat.Coprime t (Vz z) then kap z else 0) * pw (p + t)) (C * h / u) hK1
    (fun t => mul_nonneg (count_pw_nonneg _) (count_pw_nonneg _))
    (hB (fun t => p + t))
    (fun j hj => by
      rw [← count_devP_eq]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hpref j hj))
    (fun j hj => (hpieces j hj).2) a b ha hb
  rw [← count_devM_eq] at gM
  rw [← count_devP_eq] at gP
  exact ⟨gM, gP⟩


/-- A bad shift is charged just once, even if several grid points witness it. -/
theorem charge {E S : Finset ℕ} {F : ℕ → ℕ → ℝ} {K : ℕ} {T B : ℝ}
    (hES : E ⊆ S) (hF : ∀ r j, 0 ≤ F r j)
    (hpay : ∀ r ∈ E, ∃ j ≤ K, T ≤ F r j)
    (hcap : ∀ j ≤ K, ∑ r ∈ S, F r j ≤ B) :
    (E.card : ℝ) * T ≤ ((K : ℝ) + 1) * B := by
  calc
    _ = ∑ _r ∈ E, T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ E, ∑ j ∈ range (K+1), F r j := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨j,hj,hj'⟩ := hpay r hr
      exact hj'.trans (Finset.single_le_sum (f := F r)
        (fun i _ => hF r i) (mem_range.mpr (by omega : j < K + 1)))
    _ = ∑ j ∈ range (K+1), ∑ r ∈ E, F r j := Finset.sum_comm
    _ ≤ ∑ _j ∈ range (K+1), B := by
      apply Finset.sum_le_sum
      intro j hj
      exact (Finset.sum_le_sum_of_subset_of_nonneg hES (fun r _ _ => hF r j)).trans
        (hcap j (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]

theorem charge_arith {K : ℕ} {u h L A C b : ℝ}
    (hu : 1 ≤ u) (hh : 0 < h) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hC : 1 ≤ C) (hCA : 24 * A ≤ C) (hK : (K : ℝ) < u ^ 9 + 1)
    (hpay : b * (C * h / u / 8) ≤ ((K : ℝ) + 1) * (A * h * L / u ^ 12)) :
    b ≤ C * L / u := by
  have hu0 : 0 < u := by linarith
  have hC0 : 0 < C := by linarith
  have hu9 : 1 ≤ u ^ 9 := one_le_pow₀ hu
  have hb : (K : ℝ) + 1 ≤ 3 * u ^ 9 := by linarith
  have hf : 24 * A ≤ C * C * u :=
    hCA.trans ((le_mul_of_one_le_right hC0.le hC).trans
      (le_mul_of_one_le_right (by positivity) hu))
  apply le_of_not_gt
  intro hbad
  apply (not_le.mpr (mul_lt_mul_of_pos_right hbad (show 0 < C * h / u / 8 by positivity)))
  calc
    _ ≤ _ := hpay
    _ ≤ 3 * u ^ 9 * (A * h * L / u ^ 12) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = 24 * A * (h * L / (8 * u ^ 3)) := by field_simp; ring
    _ ≤ C * C * u * (h * L / (8 * u ^ 3)) :=
      mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by field_simp

def BadAt (z : ℝ) (H : ℕ) (m p : ℕ) (T : ℝ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ b ≤ H ∧ (T < |devM z a b m| ∨ T < |devP z a b p|)

theorem count_bad {M h z u D P A C L : ℝ} (S : Finset ℕ) (m p : ℕ → ℕ)
    (hu : 1 ≤ u) (hh : 10000 ≤ h) (hD : 0 < D) (hP : 0 < P)
    (hC : 64 * (D * P) ≤ C) (hk : kap z ≤ D * u)
    (hsize : u ^ 7 * (1 + Real.sqrt h) ≤ h)
    (hwin : Windows M h P)
    (hm : ∀ r ∈ S, m r ∈ NSet M h) (hp : ∀ r ∈ S, p r ∈ NSet M h)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hC1 : 1 ≤ C) (hCA : 24 * A ≤ C)
    (hpref : ∀ b ≤ Nat.floor h, ∑ r ∈ S, Prefix z (m r) (p r) b ≤ A * h * L / u ^ 12) :
    ((S.filter fun r => BadAt z (Nat.floor h) (m r) (p r) (C * h / u)).card : ℝ)
      ≤ C * L / u := by
  let K := Nat.ceil (u ^ 9)
  have hu0 : 0 < u := by linarith
  have hK : u ^ 9 ≤ (K : ℝ) := Nat.le_ceil _
  have hK' : (K : ℝ) < u ^ 9 + 1 := Nat.ceil_lt_add_one (by positivity)
  apply charge_arith hu (by linarith : 0 < h) hL hA hC1 hCA hK'
  apply charge (S := S) (F := fun r j => Prefix z (m r) (p r) (j * Nat.floor h / K))
    (filter_subset _ _) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  · intro r hr
    obtain ⟨hrS,a,b,ha,hb,hbad⟩ := Finset.mem_filter.mp hr
    by_contra hnone
    have hg : ∀ j ≤ K, Prefix z (m r) (p r) (j * Nat.floor h / K) ≤ C * h / u / 8 :=
      fun j hj => le_of_not_gt (fun hg => hnone ⟨j,hj,hg.le⟩)
    have hgood := cover hu hh hD hP hC hk hsize hK hwin (hm r hrS) (hp r hrS) hg a b ha hb
    exact hbad.elim (not_lt.mpr hgood.1) (not_lt.mpr hgood.2)
  · intro j hj
    exact hpref _ (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hj))


def scale (d : ℕ) (h : ℝ) : ℝ :=
  ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ))

def primes (y : ℝ) : Finset ℕ :=
  (Icc 1 (Nat.floor (2 * y))).filter (fun r : ℕ =>
    y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * y ∧ Nat.Prime r)

def minus (M d r : ℕ) : ℕ := ((M : ℤ) - 2 * (r : ℤ) ^ d).toNat
def plus (M d r : ℕ) : ℕ := ((M : ℤ) + 2 * (r : ℤ) ^ d).toNat

theorem shift_size {d : ℕ} {h : ℝ} (hd : 2 ≤ d) (hh : 0 < h)
    {r : ℕ} (hr : r ∈ primes (scale d h)) : 2 * (r : ℝ)^d ≤ h / 4 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he : scale d h ^ d = (2 : ℝ) ^ (-(d : ℝ) - 3) * h := by
    unfold scale
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div, inv_mul_cancel₀ hd'.ne', Real.rpow_one]
  have hc : (2 : ℝ) ^ d * (2 : ℝ) ^ (-(d : ℝ) - 3) = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (d : ℝ) + (-(d : ℝ) - 3) = -((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  have hr' : (r : ℝ) ≤ 2 * scale d h := (Finset.mem_filter.mp hr).2.2.1
  calc
    _ ≤ 2 * (2 * scale d h) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr' d) (by norm_num)
    _ = _ := by rw [mul_pow, he, ← mul_assoc ((2 : ℝ)^d), hc]; ring

theorem shift_mem {M d r : ℕ} {h : ℝ} (hd : 2 ≤ d) (hh : 0 < h)
    (hhM : h ≤ (M : ℝ) / 10) (hr : r ∈ primes (scale d h)) :
    minus M d r ∈ NSet (M : ℝ) h ∧ plus M d r ∈ NSet (M : ℝ) h := by
  have hs := shift_size hd hh hr
  have h0 : 0 ≤ 2 * (r : ℝ)^d := by positivity
  have win (n : ℤ) (hl : (M : ℝ) - h ≤ (n : ℝ)) (hr' : (n : ℝ) ≤ (M : ℝ) + h) :
      n.toNat ∈ NSet (M : ℝ) h := by
    have hn : 0 ≤ n := by exact_mod_cast (by linarith : 0 ≤ (n : ℝ))
    have hn' : (n.toNat : ℝ) = (n : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    apply Finset.mem_Icc.mpr
    exact ⟨Nat.ceil_le.mpr (by rw [hn']; exact hl), Nat.le_floor (by rw [hn']; exact hr')⟩
  constructor
  · unfold minus
    apply win <;> push_cast <;> linarith
  · unfold plus
    apply win <;> push_cast <;> linarith

/-- The only analytic input: the sum over the prime shifts, for a single initial segment. -/
def PrefixEstimate (d : ℕ) (ε : ℝ) : Prop :=
  ∃ ν A M₀ : ℝ, 0 < ν ∧ ν ≤ 1 ∧ 0 < A ∧
    ∀ (M : ℕ) (h z : ℝ), M₀ ≤ (M : ℝ) → Even M → (M : ℝ) ^ ε ≤ h →
      h ≤ (M : ℝ) / 10 → 2 ≤ z → (Vz z : ℝ) ≤ Real.log h →
      ∀ b ≤ Nat.floor h,
        (∑ r ∈ primes (scale d h), Prefix z (minus M d r) (plus M d r) b) ≤
          A * h * (scale d h / Real.log (scale d h)) * z ^ (-ν)

theorem from_prefix {d : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (hyp : PrefixEstimate d ε) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
    ∀ (M : ℕ) (h z : ℝ), C ≤ (M : ℝ) → Even M → (M : ℝ) ^ ε ≤ h →
      h ≤ (M : ℝ) / 10 → 2 ≤ z → (Vz z : ℝ) ≤ Real.log h →
      (((primes (scale d h)).filter fun r =>
        BadAt z (Nat.floor h) (minus M d r) (plus M d r) (C * h * z ^ (-c))).card : ℝ) ≤
        C * (scale d h / Real.log (scale d h)) * z ^ (-c) := by
  obtain ⟨ν, A, M₀, hν, hν1, hA, hpref⟩ := hyp
  let c := ν / 12
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨D, hD, hkap⟩ := shift_kap_pow hc
  obtain ⟨P, h₀, hP, hh₀, hwin⟩ := short_window ε hε
  let H₀ := max h₀ 10000
  have hH₀ : 0 < H₀ := hh₀.trans_le (le_max_left _ _)
  let C := max (max 1 M₀) (max (H₀ ^ (1 / ε)) (max (64 * (D * P)) (24 * A)))
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨c, C, hc, hC1, ?_⟩
  intro M h z hM hEven hMh hhM hz hV
  have hM₀ : M₀ ≤ (M : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hscale : H₀ ^ (1 / ε) ≤ (M : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hH : H₀ ≤ h := by
    have ht := Real.rpow_le_rpow (by positivity) hscale hε.le
    rw [← Real.rpow_mul hH₀.le, one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one] at ht
    exact ht.trans hMh
  have hh : 10000 ≤ h := (le_max_right _ _).trans hH
  have hh0 : 0 < h := by linarith
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hcost : max (64 * (D * P)) (24 * A) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  let u := z ^ c
  have hu : 1 ≤ u := Real.one_le_rpow hz1 hc.le
  have hu7 : u ^ 7 ≤ z := by
    unfold u
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]
    have hl : c * ((7 : ℕ) : ℝ) ≤ 1 := by unfold c; push_cast; linarith
    exact (Real.rpow_le_rpow_of_exponent_le hz1 hl).trans_eq (Real.rpow_one z)
  have hsize : u ^ 7 * (1 + Real.sqrt h) ≤ h := by
    apply le_trans _ (count_log_aux h hh)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hv := z_le_V z hz
    linarith
  have h12 : u ^ 12 = z ^ ν := by
    unfold u c
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]
    rw [show ν / 12 * ((12 : ℕ) : ℝ) = ν by push_cast; ring]
  have hp := hpref M h z hM₀ hEven hMh hhM hz hV
  have hL : 0 ≤ scale d h / Real.log (scale d h) := by
    have hsum := hp 0 (Nat.zero_le _)
    have hnn : 0 ≤ ∑ r ∈ primes (scale d h), Prefix z (minus M d r) (plus M d r) 0 :=
      Finset.sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    by_contra hb
    have ht := mul_neg_of_pos_of_neg (show 0 < A * h by positivity) (lt_of_not_ge hb)
    exact (not_lt.mpr (hnn.trans hsum))
      (mul_neg_of_neg_of_pos ht (by positivity))
  have hminus := fun r hr => (shift_mem (M := M) (d := d) (r := r) hd hh0 hhM hr).1
  have hplus := fun r hr => (shift_mem (M := M) (d := d) (r := r) hd hh0 hhM hr).2
  have hpiece : Windows (M : ℝ) h P :=
    hwin M h ((le_max_left _ _).trans hH) hMh hhM
  have hgrid : ∀ b ≤ Nat.floor h,
      (∑ r ∈ primes (scale d h), Prefix z (minus M d r) (plus M d r) b) ≤
        A * h * (scale d h / Real.log (scale d h)) / u ^ 12 := by
    intro b hb
    rw [h12, div_eq_mul_inv _ (z ^ ν), ← Real.rpow_neg hz0.le]
    exact hp b hb
  have hcBound := count_bad (primes (scale d h)) (minus M d) (plus M d) hu hh hD hP
    ((le_max_left _ _).trans hcost) (hkap z hz) hsize hpiece hminus hplus hL hA.le hC1
    ((le_max_right _ _).trans hcost) hgrid
  simpa only [u, Real.rpow_neg hz0.le, div_eq_mul_inv] using hcBound


/-- Eliminate the remaining real endpoints and all four endpoint conventions. -/
theorem all_intervals
    (input : ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → PrefixEstimate d ε) :
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ (c C : ℝ), 0 < c ∧ 1 ≤ C ∧ ∀ (M : ℕ) (h z : ℝ), C ≤ (M : ℝ) → Even M → (M : ℝ) ^ ε ≤ h → h ≤ (M : ℝ) / 10 → 2 ≤ z → let V := (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => Nat.Prime p), p); (V : ℝ) ≤ Real.log h → let Y := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ)); let prs := (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r); ((prs.filter (fun r : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); let TS' := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t V))); (let n : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat - t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n.toNat - t)))| > C * h * z ^ (-c)) ∨ (let n : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat + t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n.toNat + t)))| > C * h * z ^ (-c))))).card : ℝ) ≤ C * (Y / Real.log Y) * z ^ (-c) := by
  intro w d hd ε hε hε2
  obtain ⟨c, C, hc, hC, hb⟩ := from_prefix hd hε (input d hd ε hε hε2)
  refine ⟨c, C, hc, hC, ?_⟩
  intro M h z hM hEven hMh hhM hz V hV Y prs
  have hcount := hb M h z hM hEven hMh hhM hz hV
  refine le_trans ?_ hcount
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hrS, lo, hi, lc, rc, _, _, _, hbad⟩ := Finset.mem_filter.mp hr
  obtain ⟨a, b, ha, hb', he⟩ := dev_interval z lo hi lc rc (Nat.floor h)
  refine Finset.mem_filter.mpr ⟨hrS, a, b, ha, hb', ?_⟩
  rcases hbad with hminus | hplus
  · left
    rw [← (he (minus M d r)).1]
    exact hminus
  · right
    rw [← (he (plus M d r)).2]
    exact hplus

end Endpoints
end KcNpcShift
end
